# Checking the seven branch-cycle records

The calculation uses the [loop data](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/blob/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75/verification/hurwitz_branch_cycle_summary.json) at commit `3f6ab4be53dd4320d90d1ec62932bdcd8d588f75` and the [normalization explained in the paper](https://github.com/research-reflexivity/frontier-math-m23-cover-investigation/blob/3f6ab4be53dd4320d90d1ec62932bdcd8d588f75/paper/main.tex#L967-L1036). The source names its degree-one model “degree_one”. The checks compare the output of that work with Janik’s formalized Nielsen triples. They do not rerun analytic continuation.

## Reproducing the comparison

Run the following from the repository root. Python 3 uses only its standard library. Give a local copy of the original JSON as the optional argument for an offline check.

```sh
python3 scripts/geometric/check_branch_cycles.py
python3 scripts/geometric/check_branch_cycles.py /path/to/hurwitz_branch_cycle_summary.json
```

The file has 14,219 bytes, Git blob ID `6ffe67153c02e087fced9a1811b2739ef6a8c0c7` and SHA-256 `d79af9bde0257a652ac10ae29188a683f89b7dfce54fcd4b72e9b14e85df71b6`. The checker verifies the digest, the IDs, the component and embedding order, all 21 one-based image lists and their 42 packed forward and inverse codes. The code for the list of images $p_1,\ldots,p_{23}$ is $\sum_{a=1}^{23}(p_a-1)32^{a-1}$. The Lean lemmas `oneLoop_images`, `zeroLoop_images` and `infLoop_images` expose the lists, and the kernel checks each inverse pair. Python is an external transcription check and is not used by Lean.

| Source class ID | Lean index | Source sextic embedding | Janik row |
|---|---|---|---|
| 1 | 0 | 3 | 2 |
| 2 | 1 | 6 | 6 |
| 3 | 2 | 5 | 4 |
| 4 | 3 | 2 | 3 |
| 5 | 4 | 4 | 5 |
| 6 | 5 | degree one | 1 |
| 7 | 6 | 1 | 0 |

## Orientation and relabelling

Let $x,u,v$ be the permutations about $1,0,\infty$, respectively, in Lean’s right-to-left composition convention. The source specifies counterclockwise finite loops and a clockwise infinity loop. `raw_product` verifies $xuv=1$. In the JSON Nielsen convention $y=u$ on the sextic and $y=u^{-1}$ on the independently normalized degree-one model, whose two order-23 endpoints occur in reverse order. The ordered triple is $(x,y,(xy)^{-1})$. On the sextic the third entry is $v$. The additional check `degree_one_braid` swaps the last two raw entries by the braid $Q_2$, giving $(x,uvu^{-1},u)$, and independently recovers row 1.

Simultaneous relabelling of the 23 sheets by $h\in S_{23}$ sends each ordered triple to Janik’s $(g_1,b_j,c_j)$ entry by entry. The permutation $h$ is a change of sheet labels. It need not belong to the fixed copy of $M_{23}$. The theorem `independent` proves that any other relabelling into this copy gives the same **inner** class. The change between labellings sends a generating triple of $M_{23}$ into $M_{23}$. By finiteness it normalizes $M_{23}$, so `Mathieu.normalizer_M23` puts it in $M_{23}$ itself.

The theorem `M23Audit.Branch.bijection` proves that the seven records give all seven inner classes, once each. `M23Audit.Branch.degree_one` gives $(\mathrm{records}\ 5).\mathrm{val}=\mathrm{cls}(\mathrm{THJ})$ by Janik’s inner conjugacy theorem. The external input for the geometric interpretation is that the stated models give the recorded loops. The source embedding indices do not specify a 23-adic place. They cannot be equated to the local residue labels without a separate identification.
