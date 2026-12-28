// 本当に歩けるかを確かめる。場面や拾い物のあと、動作が終わらずに立ちつくす不具合を見つけるため(実際に起きた: 花を摘むと歩けなくなった)
export const canWalk = async (g, step, dir = [[0, -1], [1, 0], [-1, 0], [0, 1]]) => {
  const h = g.hero, I = g.input, was = [I.mode, I.ctx, g.auto, h.think], home = [h.pos.x, h.pos.y, h.pos.z, h.yaw]; let far = 0; g.auto = false; I.mode = 'pad'; delete h.think;
  for (const d of dir) { const x = h.pos.x, z = h.pos.z; I.stick = d; for (let i = 0; i < 24; i++) await step(); I.stick = [0, 0]; far = Math.max(far, Math.hypot(h.pos.x - x, h.pos.z - z)); if (far > .8) break; }
  const why = far > .8 ? '' : `歩けない(${far.toFixed(2)}m) 動作=${h.move?.act || 'なし'} 体=${h.body?.a?.c?.name || '?'} 操作=${I.ctx}${h.dead ? ' 倒れている' : ''}${g.paused ? ' 停止中' : ''}`; I.mode = was[0]; g.auto = was[2]; if (was[3]) h.think = was[3]; h.place(home[0], home[2], home[3], home[1]); return why;
};
