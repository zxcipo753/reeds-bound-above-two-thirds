# Reed's bound above two thirds of the order

Qian Peng (corresponding author, qianpeng@student.unimelb.edu.au) and Peiwei Wu. [Qian Peng's ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu's ORCID](https://orcid.org/0009-0008-3096-1669)

For a nonempty finite simple graph $G$ of order $n$, put $K=\lceil(\Delta+\omega+1)/2\rceil$, where $\Delta$ is its maximum degree and $\omega$ its clique number. The paper proves $\chi(G)\le K$ whenever $\Delta\ge 2n/3+100n^{5/6}$, with $n_*=1$. For each fixed $\xi>0$, this includes $\Delta\ge(2/3+\xi)n$ for $n\ge\max\{1,\lceil(100/\xi)^6\rceil\}$. Disconnected graphs and arbitrary minimum degree are allowed. [Manuscript](paper/main.pdf) · [LaTeX source](paper/main.tex)

- At every order, $7K\ge3n+4\omega-3$ suffices. The separate condition $\Delta\ge7n/8$ also suffices, using Rabern's bound in the high-clique range.
- For some absolute $\beta>0$, all sufficiently large graphs with $\alpha(G)\le3$ and $\omega(G)\le\beta n$ satisfy the exact bound. This uses the Ramsey–Turán theorem for $K_4$.
- For each $0<c<1$ and $\varepsilon>0$, the Knierim–Su clique-factor theorem gives $\beta(c,\varepsilon)>0$ such that $\Delta\ge cn$ and $\omega\le\beta(c,\varepsilon)n$ imply $\chi\le\Delta/2+\varepsilon n$ at sufficiently large orders.
- Vertex-critical cycle expansions exhibit linear gaps between $\chi$ and $\chi_f$. The paper also gives an additive rounding bound for substitutions and a coloring bound across sparse cuts.

The endpoint $\Delta=2n/3$, unrestricted independence number three, and exact coloring for sublinear clique number at every fixed positive degree density remain open outside the proved cases.

## Reproduction

Run from the repository root with Tectonic and Python 3.8 or later.

~~~sh
tectonic paper/main.tex
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -B scripts/verify_reed_linear_degree.py
~~~

The verifier uses the Python standard library and writes deterministic JSON. It checks both arithmetic branches, all graphs up to isomorphism through seven vertices, all triangle-free graphs through eight vertices, and larger explicit constructions. The general theorems have analytic proofs. [Verifier](scripts/verify_reed_linear_degree.py) · [Results](verification/summary.json)

The manuscript is licensed under CC BY 4.0. The standalone verifier and its output are licensed under MIT. [License terms](LICENSE) · [Citation metadata](CITATION.cff)
