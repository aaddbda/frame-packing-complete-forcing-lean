# 两个梯形族的首创性核查

检索截点为 2026 年 12 月 26 日。本次核查把图构造、最优化定理、有限最小阶和证明实现分开。可供引用的结论是，在本次能检索的文献中，未发现对下列两个明确参数族给出同一组完全强迫与框架打包公式的在先结果。不能据此认定全球首创。尤其不宜宣称首次构造这两类图，或首次证明一般图上的严格不等式。

## 逐项判断

| 对象 | 可识别的数学特征 | 审校时建议的定位 |
|---|---|---|
| T(p,q,r)，各参数至少 2 | 三条奇数列梯形，两个极点。正方形面在对偶中诱导三条互不相交的路，点数为 2p、2q、2r。其余六个面的长度各为对应路长加 4，此处路长按点数计。 | 构造能从立方体经标准扩张得到。候选贡献为面覆盖、整数打包、分数最优和完全强迫之间的精确间隔，以及与 F、Af、Cl、Fr 的关系。 |
| D(p,q)，两参数至少 3 | 偶数列梯形互换端和行。正方形面诱导两条路，点数为 2p−1 和 2q−1。另有四个长面。 | 构造同样来自标准扩张。候选贡献为面覆盖少 1 而打包等号成立，并有 F=Cl、Af=Fr+1 及 cf=F+Af。 |
| 两族的具体小图 | D(3,3) 有 24 个顶点和 226 个完美匹配。T(2,2,2) 有 32 个顶点和 876 个完美匹配。 | 两图属于已有生成器的枚举范围。最小阶指本次给定图类及具体不等式，不能由计算年代推断文献优先权。 |
| Lean 证书 | 对无界参数直接构造最优解，并对任意候选给出反向界。 | 作为可复核证据。没有对全部证明库做穷尽检索，不主张形式化首发。 |

## 可能重合的来源

1. [Bekos、Kaufmann、Pfister，GD 2025，第 2 节](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.GD.2025.6) 介绍 Barnette 图的标准 C₄ 扩张。按该操作，D 从 D(1,1) 出发，每次在一个方形内同时细分一对平行边两次，加入两个横档。T 从 T(0,0,0) 出发，在第 i+1 条梯形的上长面内对 Pᵢ、Cᵢ 做同样操作。两个种子都是立方体。这样逐次增加任一参数。该论文的目标是哈密顿性，不能用来主张这里的强迫数公式已经出现。页面与 [DataCite 元数据](https://api.datacite.org/dois/10.4230/lipics.gd.2025.6) 对应论文参考文献第一条，Michael A. 按发布者原文保留。
2. [He 和 Zhang 的原文](https://doi.org/10.1016/j.dam.2024.07.001) 及 [Xu 和 Yan 的预印本第二版](https://doi.org/10.5281/zenodo.25041472) 限定面长为 4 和 6。后者在第 5.5 节给出达到下界的面框架打包。本稿两族均有至少四个长度不小于 8 的面。在此处，T 的打包严格小于完全强迫数，D 必须加入非面框架才可达到完全强迫数。两者都没有推翻原猜想。
3. [Lü、Deng、Wu，第 26 页](https://arxiv.org/abs/2612.13418v1) 询问哪些子类的完全强迫数等于边不交框架打包数。T 和 D 分别提供否定和肯定的无穷子类。这一段提出的是分类问题，本文只给出两个子类。其 [OpenAlex 引用记录](https://api.openalex.org/works?filter=cites:W7249394384) 在快照时只列出 Xu 和 Yan 的工作。引用索引存在时滞。
4. [Complete forcing numbers of graphs](https://doi.org/10.26493/1855-3974.2706.3c8) 中的柱面网格需要单独排查。笛卡尔积 Pₘ □ Cₙ 在 m 大于 2 时有四度顶点，m=2 时为棱柱，至多有两个非方形面，与两族的面表不符。一般界和其他图类可从[综述](https://doi.org/10.1016/j.dam.2025.06.022)与[一般界论文](https://doi.org/10.1016/j.dam.2025.10.030)继续交叉查找。
5. [Fractional forcing number of graphs](https://arxiv.org/abs/2011.03087) 将强迫函数推广到分数完美匹配。本文分数化的是所有可交错圈框架的覆盖和打包。[TUC₄C₈ 纳米管和纳米环](https://arxiv.org/abs/2611.37028) 的题目涉及最大强迫数，不能凭相同面长判定等价。此类候选以题录和可读摘要为主，未通读所有全文。

## 检索范围与复核办法

[机器可读的查询和题录快照](SEARCH_RESULTS.json) 收录查询 URL、题名、年份与可得标识符。结果之间有重复，包含一些无关命中。查阅时先查看 oa2、follow、ldwc，再看 cf 和 cross。带时间上限的检索用于书目筛选，引用链为检索当日快照。

| 入口 | 条件 | 当次记录 |
|---|---|---|
| OpenAlex | “complete forcing number” 或 “complete forcing sets” 分别检索 | 27 和 23 条 |
| OpenAlex | “complete forcing” 与 “perfect matching” | 41 条 |
| OpenAlex | “edge-disjoint frames” 与 “conformal” | 2 条，均已对照 |
| OpenAlex | “complete forcing” 分别与 Barnette、cubic bipartite、ladder graphs、polyhedral graphs 组合 | 1、0、0、0 条。唯一命中讨论外平面图 |
| OpenAlex | He–Zhang 与 Lü–Deng–Wu 的引用链 | 5 和 1 条 |
| Crossref | 标题相关度排序前 180 条，首标题筛选 complete forcing 或连字符变体 | 15 条 |
| arXiv API | 全字段短语 complete forcing | 31 条，含跨学科噪声 |
| 补充网页检索 | 交错圈、框架、立方体扩张、Barnette、八边形、Fries、四八格、对偶四面体和八面体细分、梯图及中文组合 | 未定位相同参数与定理的在先文本 |
| Google Scholar 与 Semantic Scholar | 本轮直接检索 | 分别为 HTTP 403 和 429，未绕过限制。前轮对原论文引用的核查见[状态报告](OPEN_STATUS_AUDIT.md) |

未覆盖全部付费全文、学位论文、非英语异名及尚未索引的文稿。未取得 MathSciNet 或 zbMATH 全库检索结果。未找到同一组公式仍不能排除某个单项公式已有证明，或新公式是更一般定理的直接推论。编辑和审校者可重点核对这两种情形。

## 审校建议

建议使用以下英文措辞。

> We determine the complete forcing and frame packing numbers of two ladder families obtained by standard expansions. One has a half-integral fractional optimum strictly between the integral optima. In the other, equality with packing holds, but facial frames alone do not suffice.

这段措辞仅陈述可由稿件验证的结果。若有潜在重合图族，请先比对对偶中正方形路的点数、长面邻接方式及两个极点，再比较其强迫对象究竟是单个匹配、全局区分集、完全强迫集，还是所有框架的分数覆盖。
