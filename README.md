# aeneas-ste-trial

STE（SciGym の評価指標）を Lean で定義し、Rust で書いた STE の実装がその定義と一致することを、Aeneas で証明できるかの試し。

## 構成

| 置き場 | 中身 |
|---|---|
| `rust/` | STE の実装（crate `ste`） |
| `lean/SteSpec.lean` | 正本: STE の定義 |
| `lean/Generated/` | Aeneas が `rust/` から出した Lean（手で直さない） |
| `lean/Ste2Proof.lean` | 定理: `Generated` の STE の関数は、正本と一致する |
| `.github/workflows/prove.yml` | Charon → Aeneas → `Generated` が commit と同じか確かめる → `lake build` |

## 版

- Aeneas と Charon: ビルド済みの `nightly-2026.12.24-e70d34e`（`prove.yml` の `AENEAS_RELEASE` と `lean/lakefile.toml` の `rev` で固定）
- Lean: v4.36.0（Aeneas の Lean のライブラリと同じ）
