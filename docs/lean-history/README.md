# Lean 形式化の作業記録

Lean ソースがリポジトリルート（`DG.lean`、`DG/`）へ移る前に、旧 `lean/` ディレクトリで作成された記録です。

- `stage1-README.md`: 第一段階の実装記録（旧 `lean/README.md`）
- `*-STATUS.md`: 各モジュール群の追加時の検証記録
- `scripts/`: 旧ビルドスクリプト

`scripts/` 以下は兄弟ディレクトリ `paper-rapid-mixing/lean/.lake/packages` のビルド済み依存と旧 `lean/` 配置を前提としており、この場所では動作しません。記録として残しています。現在のビルド手順はルートの README.md を、統合検査は `scripts/audit.sh` を参照してください。
