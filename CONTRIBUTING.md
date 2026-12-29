# 参与开发

## 提交规则

请先说明争点、适用期间和会改变结论的事实。查阅[规则维护说明](references/library.md)，按下列顺序准备修改。

1. 查找已有模块和适用版本，记录发布机关、条号、官方链接、施行日期及关键例外。
2. 在 [rules/pit](rules/pit) 或 [rules/individual](rules/individual) 添加同名的 `.lean` 和 `.json` 文件。修改已登记规则时保留旧版，使用新版本号，并说明适用期如何衔接。
3. 在法源说明中注明输入单位、字段来源、外部认定事项与适用边界。为命题补充中文释义和条文对应关系。
4. 使用合成数据添加正例、反例与边界测试。跨期或有例外时，构造一组仅改变一个事实的[场景](tests/scenarios)，让复核者能看出不同结论的原因。

## 本地检查

请在独立目录建库，避免开发中的规则进入日常办案库。完整测试需要 [PDF 运行环境](docs/operations.md#生成-pdf)。

```sh
(
  mkdir -p build/review
  export LEAN_LAW_DB="$PWD/build/review/local.sqlite3"
  python3 tools/build_db.py &&
  python3 tests/scenarios.py
)
python3 -m unittest discover -s tests -v
git diff --cached --check
```

## 提交前复核

在合并请求中写明改动的场景、依据和复查命令。修复缺陷时附上能触发问题的最小合成输入。请勿提交真实案卷、个人身份信息、数据库、生成的报告、日志、密钥或本机路径。引入第三方代码时标明来源、固定版本、许可及修改范围。
