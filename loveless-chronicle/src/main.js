// 起動: 読みこみ、画質を決める、毎フレームの順番
import { Game } from './game/game.js';
import { Director } from './story/director.js';
import { EXTRA } from './story/steps.js';
import { UI } from './ui/ui.js';
import { AudioMan } from './audio/audio.js';
import { lib } from './anim/person.js';
import * as ST from './game/state.js';
import * as R from './game/rules.js';
import { warm } from './gfx/warm.js';
import { decode, encode } from './data/guests.js';
import { Opening, shape, rocks } from './story/opening.js';
import { TOONS } from './data/cast.js';
// 栞のリンク(#s=…)でひらいたとき。住所の欄からすぐ消し、中身を確かめてから棚に置く
let gift = null; { const s = /^#s=(.+)$/.exec(location.hash)?.[1]; if (s) { history.replaceState(null, '', location.pathname + location.search); const q = decode(s); gift = q.bad ? { bad: q.bad } : { name: q.name, had: !ST.putShelf(encode(q)) }; } }
const BASE = new URL('../assets/', import.meta.url).href, $ = s => document.querySelector(s), Q = new URLSearchParams(location.search), DEBUG = Q.has('debug'), OPENING = 'opening' in document.documentElement.dataset;          // OPENING: 始まりの5分だけを試す頁(opening.html)
const boot = $('#boot'), say = t => { const e = boot.querySelector('.bt'); if (e) e.textContent = t; };
const steps = ['紙をひろげる', '墨をする', '人を描く', '丘を描く', '町を描く', '森を描く', '頁をひらく']; let stepN = 0; const step = () => { stepN++; say(steps[Math.min(steps.length - 1, stepN)]); boot.querySelectorAll('.pe').forEach((p, i) => { p.classList.toggle('on', stepN / steps.length * 4 > i + .4); }); const b = boot.querySelector('.bb_ i'); if (b) b.style.width = Math.round(stepN / steps.length * 100) + '%'; return new Promise(r => setTimeout(r, 0)); };
function fail(t, e) { console.error(e || t); boot.classList.remove('out'); boot.hidden = false; boot.innerHTML = `<p class="bt">${t}</p><p><a href="./">もう一度ひらく</a> ・ <a href="../browser-rpg/index.html">原作(ブラウザRPG)で遊ぶ</a></p>`; }
// 描く力をはかって、はじめの画質を決める
function pickQuality(set) {
  if (Q.get('q')) return Q.get('q'); if (set !== 'auto') return set; const touch = matchMedia('(pointer: coarse)').matches, mem = navigator.deviceMemory || 4, cores = navigator.hardwareConcurrency || 4; let gpu = ''; try { const c = document.createElement('canvas').getContext('webgl2'), x = c.getExtension('WEBGL_debug_renderer_info'); gpu = x ? c.getParameter(x.UNMASKED_RENDERER_WEBGL) : ''; c.getExtension('WEBGL_lose_context')?.loseContext(); } catch { }
  if (/swiftshader|llvmpipe|software|basic render/i.test(gpu)) return 'low'; if (touch) return /Apple (A1[5-9]|M\d)|Adreno \(TM\) (7[3-9]|8)|Immortalis|Mali-G7[1-9]/i.test(gpu) || (/Apple/.test(gpu) && cores >= 6) ? 'medium' : 'low'; if (/RTX|RX [67]\d{3}|Radeon Pro|Apple M[2-9]|Arc/i.test(gpu) && cores >= 8) return 'high'; if (/Intel.*(HD|UHD)|Mali|Adreno/i.test(gpu) || mem < 4) return 'low'; return 'medium';
}
// 重いときは細かさを下げ、余裕が戻れば上げる
class Pace {
  constructor(eng) { this.e = eng; this.base = eng.q.scale; this.k = 1; this.a = []; this.hold = 3; }
  tick(dt, busy) { if (busy || dt > .2) { this.a.length = 0; return; } this.a.push(dt); if (this.a.length < 50) return; const s = this.a.sort((x, y) => x - y), m = s[25]; this.a = []; if (--this.hold > 0) return; let k = this.k; if (m > 1 / 34) k = Math.max(.5, k * .84); else if (m > 1 / 50) k = Math.max(.6, k * .92); else if (m < 1 / 57 && k < 1 && !this.bad) k = Math.min(1, k * 1.07); if (k < this.k && this.up) { this.bad = 1; } this.up = k > this.k; if (Math.abs(k - this.k) > .02) { this.k = k; this.e.pipe.setScale(this.base * k); this.hold = 2; } }
}
async function main() {
  const probe = document.createElement('canvas').getContext?.('webgl2'); if (!probe) return fail('このブラウザでは、WebGL2 が使えないため動きません。'); const rich = probe.getExtension('EXT_color_buffer_float') || probe.getExtension('EXT_color_buffer_half_float'); probe.getExtension('WEBGL_lose_context')?.loseContext(); if (!rich) return fail('この端末の描画のしくみでは、動きません。'); if (typeof DecompressionStream === 'undefined') return fail('このブラウザは古いため、動きません。新しいもの(Safari なら 16.4 以降)でひらいてください。'); const set = ST.settings(), cv = $('#cv'), audio = new AudioMan(BASE + 'audio/', { max: matchMedia('(pointer: coarse)').matches ? 2 : 3 }); for (const k of ['bgm', 'se', 'amb']) audio.v[k] = set[k];
  if (OPENING) TOONS.on = 1; await step(); const g = new Game(cv, { quality: pickQuality(set.quality), audio }); g.auto = true; const [w, h] = [innerWidth, innerHeight]; g.eng.resize(w, h, devicePixelRatio || 1); const kit = warm(g.eng); await step(); await Promise.all([lib.init(BASE + 'models/'), audio.load().catch(e => console.warn('audio', e)), Promise.race([document.fonts?.load?.('700 20px "LC Mincho"', '年代記').catch(() => 0), new Promise(r => setTimeout(r, 4000))])]); await step(); await g.world.load(BASE, step, OPENING ? shape : undefined); if (OPENING) rocks(g.eng.flora, (x, z) => g.world.floor(x, z));
  const ui = new UI($('#ui'), g, audio); ui.onResize = (w, h) => g.eng.resize(w, h, devicePixelRatio || 1); const D = new Director(g, ui); g.menuTick = dt => ui.idle(dt); ui.title = null; const pace = new Pace(g.eng); let last = performance.now(), errs = 0, dead = false, live = true;
  ui.onQuality = q => { g.eng.setQuality(pickQuality(q)); Object.assign(pace, { base: g.eng.q.scale, k: 1, a: [], hold: 3, bad: 0, up: 0 }); };
  // 写真: 描いたその場で写しとる(描いた絵は次のコマまで残らない)
  const snap = () => { ui.snapNext = 0; const t = new Date(), z = v => String(v).padStart(2, '0'), name = `loveless-chronicle-${t.getFullYear()}${z(t.getMonth() + 1)}${z(t.getDate())}-${z(t.getHours())}${z(t.getMinutes())}${z(t.getSeconds())}.png`; cv.toBlob(async b => { if (!b) { ui.toast('写真を残せませんでした'); return; } const f = new File([b], name, { type: 'image/png' }); if (ui.mode === 'touch' && navigator.canShare?.({ files: [f] })) { try { await navigator.share({ files: [f] }); return; } catch (e) { if (e.name === 'AbortError') return; } } const u = URL.createObjectURL(b), a = document.createElement('a'); a.href = u; a.download = name; document.body.append(a); a.click(); a.remove(); setTimeout(() => URL.revokeObjectURL(u), 4000); }, 'image/png'); ui.snapped(); };
  cv.addEventListener('webglcontextlost', e => { e.preventDefault(); dead = true; if (g.state && ui.running) D.save(); fail('描画が、とぎれてしまいました。記録は残っています。'); });
  const guard = f => { try { f(); } catch (e) { if (errs++ < 12) console.error(e); if (DEBUG && errs < 3) window.__err = String(e.stack || e); } }; const frame = now => { if (dead) return; if (live) requestAnimationFrame(frame); const dt = Math.min((now - last) / 1000, .25); last = now; if (document.hidden) return; guard(() => g.tick(dt)); guard(() => ui.frame(dt)); guard(() => g.draw(dt)); if (ui.snapNext) guard(snap); if (live) pace.tick(dt, D.moving || !ui.running || g.paused); };
  if (DEBUG) window.__LC = { g, ui, D, ST, R, EXTRA, audio, frame, set live(v) { if (v && !live) { live = true; last = performance.now(); requestAnimationFrame(frame); } else live = v; }, get live() { return live; }, step(n = 1, dt = 1 / 30, draw) { for (let i = 0; i < n; i++) { guard(() => g.tick(dt)); guard(() => ui.frame(dt)); } if (draw) { guard(() => g.draw(dt)); if (ui.snapNext) guard(snap); } } };
  await Promise.race([Promise.all([kit, warm(g.eng, 1)]), new Promise(r => setTimeout(r, 20000))]);   // 描く仕掛けがそろうのを待つ
  await step(); ui.fade(1, 0, 'paper'); const O = OPENING ? new Opening(ui) : null; if (O) { window.__O = DEBUG ? O : undefined; O.run = O.start().catch(e => fail('途中で止まってしまいました。もう一度ひらいてください。', e)); } else await ui.title_(); requestAnimationFrame(t => { last = t; frame(t); }); await step(); await Promise.race([OPENING ? 0 : g.world.sites?.ready?.('lilac'), new Promise(r => setTimeout(r, 6000))]).catch(() => 0);   // 丘の細かい形がそろってから、幕をあける
  ui.fade(0, 1.4, 'paper'); boot.classList.add('out'); setTimeout(() => { boot.hidden = true; }, 1000); window.__ready = 1; if (gift) setTimeout(() => ui.notice(gift.bad ? '栞のリンクが読めなかった(' + gift.bad + ')' : `${gift.name}の栞${gift.had ? 'は、もう持っている' : 'を受けとった'}。お城の闘技場で戦える`), 1500);
}
main().catch(e => fail('読みこみに失敗しました。通信のよい場所で、もう一度ひらいてください。', e));
