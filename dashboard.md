# OnePagers Dashboard

1ページで完結するツール & ゲームを管理するリポジトリ。

公開サイト: https://bottlenome.github.io/onepagers/

## ディレクトリ構成

```
onepagers/
├── index.html              # 公開用ダッシュボード (HTML)
├── dashboard.md            # 全体のプロジェクト管理 (このファイル)
├── docs/
│   └── tasks/              # リポジトリ全体のタスク
├── <project>/
│   ├── index.html          # 1ページ完結のツール/ゲーム
│   ├── dashboard.md        # プロジェクト個別の管理用
│   └── docs/
│       └── tasks/*.md      # プロジェクト個別のタスク
└── .gitignore
```

## プロジェクト一覧

| プロジェクト | 種別 | 状態 | 説明 |
|-------------|------|------|------|
| [counter](counter/index.html) | tool | done | シンプルなカウンター |
| [虹色リバーシ](rainbow-reversi/index.html) | game | done | 虹色グラデーションの駒で最大4人対戦できるリバーシ |
| [Loveless Chronicle](browser-rpg/index.html) | game | wip | 転職・スキル・自動戦闘が楽しめるRPGブラウザゲーム |
| [櫻井政博のゲームデザイン方法論](sakurai-methodology/index.html) | doc | done | YouTube「桜井政博のゲーム作るには」全256話の設計原則まとめ |
| [宇宙際タイヒミューラー理論](teichmuller/index.html) | doc | done | 望月新一のIUT理論とABC予想を非数学者向けに解説。10タブ構成（概要/なぜ/構造/例え/数値例/応用/歴史/論争/用語集/資料） |
| [IUT理論の間違い検証](verify-teichmuller-errors/index.html) | doc | wip | IUT III 系3.12の論理的ギャップを数学的証明とシミュレーションで検証 |
| [IUT の Lean 形式検証マップ](iut-lean-verification/index.html) | doc | done | 原論文PDFを一次資料に IUT 全体の土台（柱A〜E）を Lean 4 で積み上げ、結論の要=系3.12 をめぐる論争を機械判定（総合証明率: ページ重み ~28% / 主張平均 ~36%）。系3.12 はスコープ全体ではなくABC予想に届く決定的不等式＝係争点。定理3.11 の出力仕様を原文から形式化し系3.12 の証明本体を公理ゼロで機械化。「仕様充足→系3.12→Szpiro→ABC型帰結」の全経路接続済み。構成の4基盤——基本群（M9）・遠アーベル復元アルゴリズム（M10、選択公理不使用）・cyclotomic rigidity（M11）・Frobenioid 次数層（M12）——も骨格形式化済み。残る未形式化は構成の実体（sorry なし） |
| [DDD実践入門](learn-ddd/index.html) | doc | done | ドメイン駆動設計の核心をインタラクティブに学べる実践入門 |
| [LLMアーキテクチャ比較 2026](llm-architecture/index.html) | doc | wip | 2026年4月時点の主要LLM 18モデルを視覚比較。Attention/MoE/1M長文脈/RLHFを図解 |
| [Open Chatbot](open-chatbot/index.html) | tool | wip | オープンウェイトLLMをWebLLM(WebGPU)でブラウザ内実行するチャットボット。APIキー不要・モデル選択UI付き |
| [Bonsai Chat](bonsai-chat/index.html) | tool | wip | 三値(1.58bit)/1bit LLM の Bonsai ファミリー7種(0.5B〜8B, DL 0.27〜2.3GB)を自作WebGPUカーネルで低ビットのままブラウザ実行。MLX量子化・Qwen3(QK-norm/YaRN)・チャットUI対応、重みパック〜トークナイザまで全自前 |
| [Nバック・トレーニング](nback-training/index.html) | game | done | ワーキングメモリを鍛える適応型Nバック訓練。位置/音/デュアル/計算の4モード、鬼トレ風音声コーチ・成長グラフ付き |
| [LOVELESS CHRONICLE(3D版)](loveless-chronicle/index.html) | game | done | 世界の年代記から消えた一字を取り戻す3DアクションRPG。Loveless Chronicle を1から作り直し、物語を結末まで補完。画面の切り替わらない戦闘・オート・転職・6つの町と4つの迷宮。PC/スマホ/ゲームパッド対応(複数ファイル構成) |
| [WINDVALE](windvale/index.html) | game | done | オープンワールド2Dアクション。スタミナ管理で崖登り・水泳・滑空、武器耐久、料理、祠と塔、昼夜・天候、魔王城のボス戦。PC/スマホ両対応 |

## 新規プロジェクト追加手順

1. `<project名>/index.html` を作成（1ファイルで完結させる）
2. `<project名>/dashboard.md` を作成（プロジェクト概要・タスク管理）
3. `<project名>/docs/tasks/` を作成（詳細タスク用）
4. ルートの `index.html` のグリッドにカードを追加
5. このファイルのプロジェクト一覧テーブルに行を追加

## アクセス解析

- Cloudflare Web Analytics（無料・手動設置）で一覧と12作品を比較。Open Chatbot / Bonsai Chat は対象外。
- IUT 詳細レポートは直接閲覧のみ集計し、マップ内の埋め込み表示は除外。
- [アクセス解析について](privacy.html) / [運用・検証](docs/tasks/web-analytics.md)
