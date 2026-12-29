"""生成可离线互查的办案索引与 Lean 定理库，输出到 build/catalog。"""

if __package__:
    from . import tax_index, theorem_catalog
else:
    import tax_index
    import theorem_catalog


def check_links(topics, modules):
    """网页通过模块、版本、法源序号互查，顺序必须与登记资料一致。"""
    expected = {(t['module'], t['version']): t['law'] for t in topics}
    actual = {
        (m['module_id'], m['version']): [
            [r['article'], r['url']] for r in m['module_laws']
        ]
        for m in modules
    }
    if expected != actual or any(
        r['law_no'] != i for m in modules for i, r in enumerate(m['module_laws'], 1)
    ):
        raise ValueError('办案索引与定理库的模块或法源编号不一致，请检查规则库并重建定理索引。')


def main():
    try:
        mods, status = theorem_catalog.assemble()
        info = tax_index.assemble()
    except tax_index.ll.Stop as exc:
        raise SystemExit(exc.data['detail'])
    topics, taxes = info
    check_links(topics, mods)
    theorem_catalog.write_page(mods, status)
    tax_index.write_page(info)
    print(f"已生成 build/catalog/Lean定理库.html（{status['theorems']} 条声明）")
    print(f"已生成 build/catalog/自然人涉税办案索引.html（{len(topics)} 个专题，{len(taxes)} 个税种）")


if __name__ == '__main__':
    main()
