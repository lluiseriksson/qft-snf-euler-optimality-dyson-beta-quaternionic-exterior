# Smith Normal Form Arithmetic of Exterior Quantum Fourier Transforms, Asymptotic 1/(2e) Design Optimality, Universal Dyson Beta-Trichotomy, and Quaternionic Flat-Minor Ceilings

**Author:** Lluis Eriksson (2026) · **License:** MIT

## Main Results
1. **All-$k$ Smith Normal Form (SNF) QFT Law (Theorem 2.1 & Corollary 2.3):** For every $k, m \ge 1$,
   $$\|\Lambda^k(F_m/\sqrt{m})\|_4^4 = \frac{1}{(k!)^2 m^k} \sum_{\sigma_1,\dots,\sigma_4 \in S_k} \operatorname{sgn}(\sigma_1\sigma_2\sigma_3\sigma_4) \prod_{j=1}^k \gcd(m, d_j(P_{\sigma_1}+P_{\sigma_2}-P_{\sigma_3}-P_{\sigma_4})).$$
   For $k = 3$, the exact $1{,}296$-quadruple SNF histogram yields the exact decoupled prime-$2$/prime-$3$ formula for all $m \ge 3$, with a first parity drop at $m = 12 \to 13$ ($\frac{19}{12} \to \frac{266}{169}$), a unique prime-$3$ resurgence at $m = 14 \to 15$ ($+\frac{4}{3675}$), and permanent parity drops $\|\Lambda^3(F_{2t+1}/\sqrt{2t+1})\|_4^4 < \|\Lambda^3(F_{2t}/\sqrt{2t})\|_4^4$ for every even $m = 2t \ge 16$.
2. **Euler Generating Function & Asymptotic $\frac{1}{2e}$ Design Optimality (Theorem 3.1 & Corollary 3.2):**
   $$L_k^{\mathrm{QFT}} = \lim_{m\to\infty} \|\Lambda^k(F_m/\sqrt{m})\|_4^4 = [x^k]\frac{e^{-x}}{(1-x)^2} = \sum_{j=0}^k \frac{(-1)^j(k-j+1)}{j!} = \frac{k+2}{e} + \frac{(-1)^k(k+2)}{(k+3)!}\!\left(1 + O\!\left(\frac{1}{k}\right)\right),$$
   proving $\lim_{k\to\infty}(L_k^{\mathrm{QFT}} - C_k^{\mathbb{C}}/k!) = \frac{1}{2e}$ and $L_k^{\mathrm{QFT}}/(C_k^{\mathbb{C}}/k!) \to 1$ relative to the universal complex projective $2$-design benchmark $C_k^{\mathbb{C}}/k!$.
3. **Universal Dyson $\beta$-Trichotomy & Quaternionic Grassmannians $\mathrm{Gr}(k, \mathbb{H}^m)$ (Theorem 4.1 & Corollary 4.2):**
   Symplectic $\mathrm{SL}(k, \mathbb{H})$ John--Barthe whitening via Pfaffian Cauchy--Binet, one-line all-$\beta$ monotonicity $(1 + \frac{2/\beta}{k(k+1+2/\beta)})^k > 1$, universal real-tensor quadratic stability $\frac{\beta k + 2}{2k^2(\beta(k-1)+2)}$, asymptotic trichotomy $\Theta(k^2)/\Theta(k)/\Theta(\sqrt{k})$, exact $S^4 = \mathbb{H}P^1$ saturation ($5$-simplex $m=6 \to \frac{1}{15}$; cross-polytope $m=10 \to \frac{3}{125}$), universal division-algebra Naimark parity obstruction at $m = \beta + 3$ ($m = 7$ on $S^4$), and unconditional flat-minor obstruction $\mathcal{D}_2^{\mathbb{H}}(Q) = \sum_{|I|=|J|=2}|\det_{\mathbb{H}}(Q_{I,J})|^4 \ge \frac{36}{35} > 1$ for all $Q \in \mathrm{Sp}(7)$.
4. **Non-PPT Spectral Stability Beyond the PPT Cone on $\mathrm{Herm}^+(\mathrm{Sym}^2(\mathbb{C}^3))$ (Theorem 5.1):**
   Exact global partial-transpose floor $M^{T_2} \succeq -3 I_9$ (attained by $M_{\mathrm{Bell}} = 9\ketbra{\Omega}{\Omega}$), rank-$5$ Bell-orthogonal boundary exact value $\frac{1701}{25} = 68.04$, and unconditional non-PPT extension of $\Phi_{\mathbb{C}}(M) \ge \frac{243}{4}$ across $M^{T_2} \succeq -\frac{1}{8} I_9$ via $\frac{343}{112} > \frac{324}{112}$.

## 5-Layer Verification Architecture
- **Layer 1:** `verify_qft_snf_dyson_quaternionic.py` (16 AST-pure zero-float / zero-`ast.Div` exact-$\mathbb{Q}$ & exact-$\mathbb{Z}$ checks, `MANIFEST.json`).
- **Layer 2:** `lean/QftSnfDysonQuaternionic.lean` (36 standalone zero-import constructive Lean 4.36.0 theorems, `-DwarningAsError=true`, `0 sorryAx`, `0 Classical.choice`).
- **Layer 3:** `tests/test_adversarial.py` (adversarial `pytest` covering $\Lambda^3/\Lambda^4$ QFT, quaternionic $\mathrm{Sp}(m)$ & $S^4$ frames, Dyson $\beta$-stability, non-PPT symmetric states, every Table/Figure datum, and Lean integrity).
- **Layer 4:** `scripts/generate_figures.py` (3 dual-panel 300-DPI STIX figures).
- **Layer 5:** `paper/main.tex` & `paper/references.bib` (4-pass `pdflatex + bibtex`, `OVERFULL=0 WARNS=0`).
