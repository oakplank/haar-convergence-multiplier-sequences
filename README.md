# The Borel complexity of Haar convergence for integer multipliers

Jacob Branch, with OpenAI Codex · Research preprint · 2 December 2026

[Read the paper (PDF)](paper.pdf) · [Editable LaTeX source](paper.tex) · [Lean supplement](proof/Question56.lean)

At base two, compare the multiplier sequences **1, 3, 7, 15, 31, …** and **1, 4, 9, 18, 35, …**. Start with a probability distribution on the circle that gives no mass to any single point and stays the same under doubling. Apply each of the first $N$ multipliers to this distribution, wrapping around the circle, then average the $N$ results. For the first sequence this average approaches the uniform distribution exactly when the input was uniform. For the second it approaches the uniform distribution for every such input. One can switch between the two sequences at selected indices. Theorem B says exactly how often the first sequence can be used for convergence to hold for a typical input.

## The two theorems

Fix an integer $p\ge2$. Let $X_p$ be the space of **all** probability measures on the circle invariant under $x\mapsto px\bmod 1$, with the weak topology. Write $D_t\mu$ for the law of $tx\bmod 1$ when $x$ has law $\mu$, and $m$ for uniform (Haar) probability. For a strictly increasing sequence of integers $c=(c_n)_{n\ge0}$, set

$$
A_N^c\mu=\frac1N\sum_{n=0}^{N-1}D_{c_n}\mu .
$$

Write $G_p(c)$ for the **nonatomic** inputs in $X_p$ with $A_N^c\mu\to m$ weakly. Write $Y_p$ for the sequences $c$ such that $G_p(c)$ is **residual in the full space $X_p$**. Residual means that the set contains an intersection of countably many dense open sets. Badea and Grivaux ask about this property for prescribed sequences. The averages use every term through $N-1$. [Badea–Grivaux, Question 5.6, pp. 28–29](https://arxiv.org/pdf/2303.01089v3#page=28)

**Theorem A.** In the space of increasing integer sequences, where a neighborhood fixes a finite prefix, $Y_p$ is dense, meager and $\boldsymbol{\Pi}^0_3$-complete. Dense means every finite prefix has a successful extension. Meager means that $Y_p$ is a countable union of sets whose closures have empty interior. The rank gives a separate statement about logical complexity. Membership is a countable intersection of countable unions of closed conditions. Every set of this form in Baire space can be tested by a continuous reduction to membership in $Y_p$. [Written proof, §2](paper.pdf#page=2)

**Theorem B.** At index $n$, use $p^{n+1}-1$ if $n\in S$ and $p^{n+1}+n-1$ otherwise. This produces an increasing sequence for every $S$. If the fraction of marked indices among the first $N$ terms tends to zero, every nonatomic input in $X_p$ converges to Haar. If that fraction has positive upper limit, $G_p(c)$ is nowhere dense in $X_p$. Thus the restricted parameter set is also $\boldsymbol{\Pi}^0_3$-complete. For example, marking the squares gives convergence for every nonatomic input. Marking the even indices gives a nowhere dense set of successful inputs. [Written proof, §3](paper.pdf#page=3)

## How the proofs work

**A bound for every later average.** Fix a metric for weak convergence. For each nonempty basic open set $B$ of input laws and each accuracy $1/j$, look for a smaller nonempty open set $V\subseteq B$ and an integer $M$. Every input in $V$ and every $N\ge M$ must give an average within $1/j$ of Haar. For a successful sequence the closed tail bounds, as $M$ varies, cover a residual set in $B$. Baire's theorem gives one with interior. In the other direction, the union of the witnessing neighborhoods is open dense for each $j$. Intersect these unions and the dense set of nonatomic laws, which is itself a countable intersection of open sets. For fixed $V,j,N$, the test depends on just the first $N$ multipliers. This gives the upper bound on complexity. [Badea–Grivaux, Fact 2.8](https://arxiv.org/pdf/2303.01089v3#page=13)

**An encoding of density zero.** Set $L_n=p^{(n+1)^2}$. Use $L_n$ at marked indices and $(n+1)L_n$ elsewhere. The large gaps ensure strict increase. On an invariant input these two choices act as the identity and as multiplication by $n+1$. Consecutive multipliers average every nonatomic law to Haar by the geometric-sum formula at each nonzero Fourier frequency. Changing a fraction that tends to zero preserves the limit.

If the marked fraction has upper limit $s>0$, every averaged law contains that prefix's marked fraction of the original law $\mu$. A Haar limit would give $m\ge s\mu$. Then $\mu$ has a density with respect to $m$, so its Fourier coefficients tend to zero at large frequencies. Invariance gives $\widehat\mu(a)=\widehat\mu(p^ka)$ for every $k$, hence all nonconstant Fourier coefficients vanish and $\mu=m$. The singleton consisting of Haar is nowhere dense. This proves that the encoding succeeds exactly for density-zero sets. Ki and Linton proved the completeness of that set. [Ki–Linton, *Fundamenta Mathematicae* 144 (1994)](https://doi.org/10.4064/fm-144-2-163-179)

**Why success is dense and meager.** Any prefix can be followed by consecutive positive integers to get convergence. It can also be followed by so many powers of $p$ that the original prefix has weight less than $1/j$. Those powers reproduce the input. For each $j\ge2$, having such a prefix of length at least $j$, dominated by powers of $p$, is open dense. On the intersection over $j$, a subsequence of averages returns to the input for every invariant law. Only Haar can converge to Haar there.

**Why the near-power family works.** Lesigne's Theorem 4 gives the convergence for $p^{n+1}+n-1$. In each nonatomic ergodic component, only countably many points can have a phase frequency resonant with an eigenvalue. Lesigne's theorem holds at every generic point for each permitted phase, so the phase can depend on the starting point. The paper gives the deduction for every nonconstant integer polynomial drift. Changing a density-zero set of terms preserves the limit. [Lesigne, Theorem 4, p. 517](https://doi.org/10.1017/S014338570000571X)

For the other direction, take $0<d$ below the upper limit of the marked fractions. Every open set of inputs contains a periodic orbit law with finite support $F$. Choose an open neighborhood $U$ of $F$ so small that the differences of pairs of points in $U$ lie in a closed set $C$ of Haar mass less than $d/2$. A smaller open set of inputs gives $U$ mass greater than $7/8$. By invariance, both $x$ and $p^{n+1}x$ lie there with probability greater than $3/4$. At marked indices their difference is the output. Infinitely many averages therefore give $C$ mass greater than $3d/4$. This contradicts the closed-set bound for a Haar limit throughout that smaller open set. [Badea–Grivaux, Theorem 2.3](https://arxiv.org/pdf/2303.01089v3#page=9)

## Earlier work and the open case

Huang's Theorem 4.1(1), followed by ergodic decomposition, already gives the minus-one conclusion. At frequency $a$, the limiting coefficient is the mean of $|\widehat\eta(a)|^2$ over the ergodic components $\eta$ of the input. The proof places the square inside the component average. [Huang, Theorem 4.1(1)](https://arxiv.org/pdf/1606.06078v2#page=6)

The description of all subsequential limits for a typical multiplier sequence follows from the generic subsequence theorem of Goldstern, Schmeling and Winkler by labeling the integers with a finite alphabet. Section 4 gives this application with one residual set of sequences for every $p$ and every invariant input. [Goldstern–Schmeling–Winkler, authors' account, §1.1](https://arxiv.org/pdf/math/0407295#page=2) · [Application, §4](paper.pdf#page=4)

**The fixed sequence $1,3,9,27,\ldots$ at base two remains open.** Theorem A classifies the set of sequences as a whole. Its neighborhood condition still requires a bound for every sufficiently large $N$ at a fixed sequence. Historical priority for Theorems A and B is unverified. [Badea–Grivaux, discussion after Question 5.6](https://arxiv.org/pdf/2303.01089v3#page=29)

## Reproduce the Lean check

Theorems A and B have written proofs in the paper. Lean verifies the following auxiliary results for the single sequence $c_n=p^{n+1}-1$.

| Source | What Lean checks |
| --- | --- |
| [DilationAverage.lean](proof/DilationAverage.lean) | A moment bound gives a nonempty open set of invariant inputs on which Haar convergence fails. |
| [DilationCorrelation.lean](proof/DilationCorrelation.lean) | For $p\ge2$, an invariant input has Haar-convergent averages along this sequence exactly when the input is Haar. |
| [Question56.lean](proof/Question56.lean) | The good nonatomic inputs for this sequence fail residuality in the full space. This refutes the universal positive assertion over strictly increasing integer sequences for each $p\ge2$. |

Install Git and [Elan](https://github.com/leanprover/elan). From a fresh clone, run these commands. The cache command fetches compiled dependencies for the imports used in the three sources.

```sh
cd proof
lake exe cache get Mathlib.Tactic Mathlib.Analysis.Fourier.AddCircle Mathlib.Analysis.InnerProductSpace.MeanErgodic Mathlib.MeasureTheory.Measure.ProbabilityMeasure Mathlib.MeasureTheory.Function.L2Space Mathlib.MeasureTheory.Measure.Haar.Unique Mathlib.MeasureTheory.Measure.Prokhorov Mathlib.Topology.Baire.LocallyCompactRegular
lake --old --no-cache --wfail build
lake env lean -DwarningAsError=true CheckKernel.lean
```

The last command gives the three module names directly to Lean's kernel replay routine, `replayFromImports`. It rechecks each module's declarations against its compiled imports. [Replay driver](proof/CheckKernel.lean)

The toolchain is Lean 4.33.1. The manifest pins mathlib to `0df444a360eaa60ab8c11dca51a86af692955474` and fixes all nine dependency revisions. The six printed declarations use `propext`, `Classical.choice` and `Quot.sound`. [Toolchain](proof/lean-toolchain) · [Dependency lock](proof/lake-manifest.json) · [Source checksums](proof/SHA256SUMS) · [Build and kernel output](verification.txt)

To rebuild the paper, run `tectonic paper.tex` from the repository root. Jacob Branch directed the project. OpenAI Codex developed and checked the arguments, prepared the manuscript and wrote the Lean supplement. This GitHub preprint has not undergone journal peer review.
