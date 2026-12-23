# Prime denominators of ratios of consecutive products

[Paper](paper.pdf) · [Lean 4](formal) · [Arithmetic tests](checks/carries.py) · [Public verification](https://github.com/Javilop/erdos-686-block-ratios/actions/workflows/check.yml) · [Erdős #686](https://www.erdosproblems.com/686)

**Javi Lopez · 23 December 2026 · Denominator bounds**

**Prior work.** [ZeHua Lu, Theorem 1 (22 December 2026)](https://zenodo.org/records/25519038) gives a negative answer to the original question. See [Lu's Lean statements](https://github.com/ZEHUALU22/mathematics-research/blob/e26e46022572b1e6081d1c3fcb0303a93d725470/number-theory/erdos-686/Erdos686/BlockATG/src/BlockATG/Erdos686.lean#L35-L45). I learned of that preprint after posting this note. This repository concerns denominators in a restricted parameter range and makes no claim to have resolved #686.

Let $P_k(u)=(u+1)\cdots(u+k)$, with $k\ge 2$, $n\ge 0$ and $m\ge n+k$ integers. The original question asks whether every integer $N\ge 2$ is a ratio $R=P_k(m)/P_k(n)$. This work restricts possible representations.

## Main result

For fixed $C,\delta>0$ and sufficiently large $k$, suppose $n\ge k^\delta$ and $m\le k^C$. Put $X=\min(n,k)$. The reduced denominator has at least $cX/\log X$ distinct prime divisors between $cX$ and $X/c$ that occur with exponent exactly one, with $c>0$ depending only on $C,\delta$.

The small-start case $k^\delta\le n=o(k)$ requires a different scale. Primes of size comparable to $n$ can occur many times on both sides. The proof arranges one extra carry below at the first power and none at the higher powers, treating rational dependencies between the two residues explicitly.

One consequence holds for **every** sufficiently large integer $M$ for each fixed $\epsilon>0$.

$$
M^\epsilon\le s\le M-2\quad\Longrightarrow\quad
\binom{M+s}{s}\nmid\binom{2M}{M}.
$$

At $s=M-1$ the quotient is 2. Compare [Pomerance, Theorem 2](https://math.colgate.edu/~integers/aa47/aa47.pdf), on simultaneous divisibility for small shifts on a set of density one.

## Guide to verification

| Claim | Location | Evidence |
| --- | --- | --- |
| Cancellation for mixed reciprocal phases of polynomial height | §2, Lemma 1 | Written proof by derivative bounds and Vaughan's identity |
| Larger heights for a linear phase | §2, Lemma 2 | Written deduction from [Suzuki, Lemma 7](https://arxiv.org/pdf/1811.02556v2#page=14) |
| Theorem 2 and Theorem 1 when the lower start is comparable to the length or larger | §3 | Written proof, with an additional square exclusion for Theorem 1 |
| Theorem 1 for small starts | §4 | Written limit law and phase selection. Lean checks the two choices in Lemma 3 and the first-level carry inequality |
| From carries to a prime in the reduced denominator | §§3–4 | Lean and direct arithmetic. The exact exponent in Theorem 1 also uses the written exclusion of higher lower carries |
| Exclusion of small linear relations at arbitrary height and central shifts | §5 | Written proof, with finite integer tests |
| Size when the ratio is integral | §6 | Written proof. The height restriction in Corollary 2 is essential to the argument |
| Explicit family using a least common multiple | Proposition 2 | Lean proves divisibility and existence of an integer ratio at least 2. The asymptotic formula is proved in the paper |

The main asymptotic results are **written proofs**. Neither the finite tests nor the Lean files by themselves establish those results. See [the precise formal statements](formal/Audit.lean).

## Reproduce

Use Python 3.10 or later for the arithmetic checks. The PDF check requires Poppler and either Tectonic or pdfLaTeX with the packages listed in the [workflow](.github/workflows/check.yml).

```sh
sha256sum --check SHA256SUMS
python3 -B checks/carries.py
bash checks/build.sh
```

On macOS the first command can be replaced by `shasum -a 256 -c SHA256SUMS`. There are 21,025 ratio comparisons, 362,419 valuation checks, 5,049 central identities, 9,252 rational phase tests, 3,620 checks of unmatched factors and three arithmetic negative controls. The integer family is tested for shifts 1 through 6.

For Lean 4.36.0, use the toolchain and Mathlib revision in `formal/`. From the repository root with Lean and Lake available, run

```sh
cd formal
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' *.lean | sort -u)
lake build
bash ci/check.sh
```

The check requires 11 axiom reports, each contained in the standard set `propext`, `Classical.choice`, `Quot.sound`. It rejects 11 deliberately altered statements using the original proof terms and replays the formal package including imports with `leanchecker --fresh`. A rejection tests that statement's connection to its proof, without deciding whether some other argument could prove the altered statement.

Javi Lopez used OpenAI Codex extensively for research, proof development, formalization, verification, programming and writing. A separate investigation using Claude of the case $N=4$ motivated this work. Prior results and their scope are cited in the [article](paper.pdf).

Code is under [MIT](LICENSE). The manuscript, explanatory notes and applicable data are under [CC BY 4.0](LICENSE-DATA).
