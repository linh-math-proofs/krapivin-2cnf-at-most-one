# A 2n+4n- n-51 lower bound for 2-CNF encodings of

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/krapivin-2cnf-at-most-one>
- **Source problem:** arXiv:2603.28954
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.24845262>
- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-05-000094](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000094&version=1)
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
\title[2-CNF encodings of AtMostOne]{A $2n+4\sqrt{n}-\ln n-51$ lower bound for\\ 2-CNF encodings of $\amo$}

\author{Linh V. H. Le}
\address{Independent Researcher, USA}
\email{vhlinhle@gmail.com}
\urladdr{https://orcid.org/0009-0009-4743-5806}

\subjclass[2020]{68R07, 03B05, 05D99}

## Abstract

Krapivin, Przybocki, and Subercaseaux (2026) conjectured that every $2$-CNF encoding of $\amo(x_1,\dots,x_n)$, with any number of auxiliary variables, has at least $2n+4\sqrt n-o(\sqrt n)$ clauses, so that Chen's product encoding is essentially optimal among $2$-CNF encodings. We confirm this by proving that every $2$-CNF encoding of $\amo(x_1,\dots,x_n)$ ($n\ge 1$) has at least $2n+4\sqrt n-\ln n-51$ clauses. The proof deletes, in one induction step, all inputs that force the auxiliary literal forced by the fewest inputs, and uses closure of the models of a $2$-CNF under coordinatewise majority to show that this number of inputs is at most $\sqrt n$. In addition to the self-contained proof below, the combinatorial recursion and the asymptotic bound $2n+4\sqrt n-o(\sqrt n)$ are machine-checked in Lean~4 using only standard axioms.

## Introduction

The at-most-one constraint $\amo(x_1,\dots,x_n)$, which requires at most one of $n$ Boolean input variables to be true, is a standard building block in SAT encodings of combinatorial, scheduling, and constraint-satisfaction problems. Without auxiliary variables, encoding $\amo(x_1,\dots,x_n)$ in CNF requires $\binom{n}{2}$ binary clauses, whereas introducing auxiliary variables reduces the size dramatically: Chen's $2$-CNF product encoding \cite{Chen} uses only $2n+4\sqrt n+O(n^{1/4})$ clauses. On the lower-bound side, Ku\v{c}era, Savick\'{y}, and Vorel \cite{KSV} proved that every $2$-CNF encoding of $\amo(x_1,\dots,x_n)$ has at least $2n+2\sqrt n-3$ clauses for $n\ge 9$ (and exact minimum $3n-6$ for $3\le n\le 8$). Recently, Krapivin, Przybocki, and Subercaseaux \cite{KPS} constructed $3$-CNF encodings of size $2n+2\sqrt{2n}+O(n^{1/3})$ and conjectured that among $2$-CNF encodings Chen's construction is asymptotically tight, i.e., every $2$-CNF encoding of $\amo(x_1,\dots,x_n)$ has at least $2n+4\sqrt n-o(\sqrt n)$ clauses.

We adopt the framework of \cite{KPS}. A *literal* is a variable $v$ or its negation $\ol v$, and $\ol l$ denotes the complement of $l$. A *clause* is a finite set of literals containing no complementary pair $\{v,\ol v\}$; a *CNF formula* $\varphi$ is a finite set of clauses, and its size $|\varphi|$ is its number of clauses. A formula $\varphi$ is a *$2$-CNF* if every clause has at most two literals. (Excluding tautological clauses does not affect minimum encoding size, since deleting any clause containing a complementary pair leaves the set of satisfying assignments unchanged.) A CNF formula $\varphi$ over variables $X\sqcup Y$, $X=\{x_1,\dots,x_n\}$, *encodes* $\amo(x_1,\dots,x_n)$ if for every assignment $\tau$ of $X$,
\[
\text{at most one } x_i \text{ is true under } \tau \iff \varphi|_\tau \text{ is satisfiable}.
\]
The variables in $Y$ are *auxiliary*. Since $\amo$ is satisfiable, no encoding contains the empty clause. It is convenient to let the set of inputs be an arbitrary finite set $S$ of variables, so that deleting inputs stays within the setting: $\varphi$ *encodes $\amo$ on $S$* if the same equivalence holds for all assignments $\tau$ of $S$, all other variables being auxiliary. Let $c(k)$ be the minimum size of a $2$-CNF encoding of $\amo$ on a set of $k$ inputs.

**Theorem.** 
For every integer $n\ge 1$, every $2$-CNF encoding of $\amo(x_1,\dots,x_n)$ (with any number of auxiliary variables) has at least
\[
2n+4\sqrt n-\ln n-51
\]
clauses. In particular, for every $\varepsilon>0$ there is $N$ such that for all $n\ge N$ every such encoding has at least $2n+(4-\varepsilon)\sqrt n$ clauses; combined with Chen's upper bound \cite{Chen},
\[\lim_{n\to\infty}\,\frac{c(n)-2n}{\sqrt n}\ =\ 4.\]

\medskip\noindent**Proof overview.** Fix a minimum-size $2$-CNF encoding $\varphi$ on $k$ inputs. For an auxiliary literal $a$, let $I(a)$ be the set of inputs that *force* $a$, i.e.\ such that $a$ is true in every model of $\varphi$ whose only true input is that one.

- *Reduction $R(a)$* (Lemma~(lem:R)). Delete all inputs in $I(a)$, delete every clause containing $\ol a$ or $\ol{x_i}$ for $i\in I(a)$, and erase $a$ from the remaining clauses. This yields an encoding on $k-|I(a)|$ inputs. Each deleted input lies in two clauses, and at least two further clauses contain $\ol a$ (by Davis--Putnam elimination, Lemma~(lem:neg)), so $c(k)\ge c(k-w)+2w+2$ with $w=|I(a)|$.

- *Key lemma* (Lemma~(lem:key)). In the regular case (each input lies in two clauses, each with an auxiliary literal), the least-forced auxiliary literal $a$ satisfies $w^2\le k$. This uses only the closure of $2$-CNF model sets under coordinatewise majority.

- *Induction* (Section~(sec:induction)). With $P(k)=4\sqrt k-\ln k$, the gain $2w+2$ dominates the drop in $2k+P(k)$ whenever $w\le\sqrt k$ and $k\ge 18$. When the instance is not regular, three cases give a gain of $3$ clauses for $1$ input or $5$ clauses for $2$ inputs.

## Majority closure and positive input literals

Let $\maj(\alpha_1,\alpha_2,\alpha_3)$ be the assignment in which each variable takes the value common to at least two of $\alpha_1,\alpha_2,\alpha_3$; a literal is true under $\maj(\alpha_1,\alpha_2,\alpha_3)$ iff it is true under at least two of the $\alpha_t$. The following closure property of $2$-CNF formulas is classical (see Crama and Hammer \cite[Theorem~11.5]{CH}, where it is stated dually for quadratic DNF, and Creignou, Khanna, and Sudan \cite{CKS}); we include its two-line proof for completeness.

**Lemma.** 
Let $C$ be a clause with at most two literals. If $C$ is satisfied under $\alpha_1,\alpha_2,\alpha_3$, then it is satisfied under $\maj(\alpha_1,\alpha_2,\alpha_3)$. In particular, the model set of any $2$-CNF is closed under $\maj$.

**Proof.** 
Each $\alpha_t$ satisfies a literal of $C$, and $C$ has at most two literals, so some literal of $C$ is true under at least two of the three assignments.

Throughout, $\varphi$ is a $2$-CNF encoding of $\amo$ on $S$. For $i\in S$ let $M_i$ be the set of models of $\varphi$ whose only true input is $x_i$; it is non-empty, and no model has two true inputs. For an auxiliary literal $a$ and $i\in S$ put
\begin{align*}
I(a)&=\{i\in S:\ a\text{ is true in every }\beta\in M_i\},\\
N_a&=\{C\in\varphi:\ \ol a\in C\},\qquad Q_i=\{C\in\varphi:\ \ol{x_i}\in C\}.
\end{align*}

For minimum-size $2$-CNF encodings of $\amo$, the absence of positive input literals already follows from the implication-chain analysis of Ku\v{c}era, Savick\'{y}, and Vorel \cite[Lemma~6.4]{KSV}; the short majority-closure argument below applies directly to any $2$-CNF encoding.

**Lemma.** 
If $|S|\ge 2$, the set $\varphi^-$ of clauses of $\varphi$ containing no positive input literal encodes $\amo$ on $S$.

**Proof.** 
Every assignment with at most one true input extends to a model of $\varphi\supseteq\varphi^-$. Conversely, let $\alpha\models\varphi^-$ have true inputs $x_i,x_j$, $i\ne j$. Let $\alpha'$ be $\alpha$ with all other inputs set to false; $\alpha'\models\varphi^-$ since inputs occur only negatively in $\varphi^-$. Take $\beta_i\in M_i$, $\beta_j\in M_j$, and $\mu=\maj(\alpha',\beta_i,\beta_j)$. On the inputs, $\mu$ has exactly $x_i$ and $x_j$ true. Clauses of $\varphi^-$ hold in $\mu$ by Lemma~(lem:maj). Let $C\in\varphi\setminus\varphi^-$ contain $x_k$. If $k\in\{i,j\}$, then $x_k$ is true in $\mu$. Otherwise $x_k$ is false in $\beta_i$ and $\beta_j$, which satisfy $C$; as $|C|\le 2$, we have $C=\{x_k,\lambda\}$ with $\lambda$ true in both, hence in $\mu$. Thus $\mu\models\varphi$ has two true inputs, a contradiction.

**Corollary.** 
Let $\varphi$ be a minimum-size $2$-CNF encoding of $\amo$ on $S$, $|S|\ge 2$. Then no clause of $\varphi$ contains a positive input literal. Consequently, setting any subset of inputs of a model to false gives a model.

## The reduction \texorpdfstring{$R(a)$
{R(a)} and auxiliary occurrences}

**Lemma.** 
Let $\varphi$ be a $2$-CNF encoding of $\amo$ on $S$ with no positive input literal, and let $a$ be an auxiliary literal with $I(a)\ne S$. Let
\begin{align*}
D&=\{C\in\varphi:\ \ol a\in C\ \text{ or }\ \ol{x_i}\in C\text{ for some }i\in I(a)\},\\
\varphi_a&=\{C\setminus\{a\}:\ C\in\varphi\setminus D\}.
\end{align*}
Then $\varphi_a$ is a $2$-CNF encoding of $\amo$ on $S'=S\setminus I(a)$ with $|\varphi_a|\le|\varphi|-|D|$. Moreover, $N_a\cap Q_t=\emptyset$ for every $t\in I(a)$.

**Proof.** 
The size bound is immediate, and removing a literal from a clause introduces no complementary pair. Neither the variable of $a$ nor $x_i$ ($i\in I(a)$) occurs in $\varphi_a$.

*At most one true input.* Let $\tau'$ on $S'$ have at most one true input; pick $j\in S'$ with $\tau'(x_j)=1$ if there is one, else any $j\in S'$. Since $j\notin I(a)$, some $\alpha\in M_j$ makes $a$ false; if $\tau'=0$, set $x_j$ to false (still a model, as inputs occur only negatively). Now $\alpha$ extends $\tau'$ and falsifies $a$, so every clause of $\varphi\setminus D$ is satisfied by a literal other than $a$, i.e.\ $\alpha\models\varphi_a$.

*Two true inputs.* Let $\alpha'\models\varphi_a$ make two inputs of $S'$ true. Set $x_i:=0$ for $i\in I(a)$ and give the variable of $a$ the value falsifying $a$; this does not affect $\varphi_a$. The resulting $\alpha$ satisfies each clause of $D$ (it contains $\ol a$ or some $\ol{x_i}$, $i\in I(a)$) and each $C\in\varphi\setminus D$ (through $C\setminus\{a\}$). So $\alpha\models\varphi$ has two true inputs, a contradiction.

*Disjointness.* If $C\in N_a\cap Q_t$ with $t\in I(a)$, then $C=\{\ol a,\ol{x_t}\}$, so any $\alpha\in M_t$ makes $x_t$ true and hence $a$ false, contradicting $t\in I(a)$.

**Lemma.** 
Let $\varphi$ be a minimum-size $2$-CNF encoding of $\amo$ on $S$, and let $a$ be an auxiliary literal occurring in $\varphi$. Then $|N_a|\ge 2$. In particular, $|N_a|\ge 2$ whenever $I(a)\ne\emptyset$.

**Proof.** 
Let $y$ be the variable of $a$, and partition $\varphi$ into $\varphi_a=\{C\in\varphi:\ a\in C\}$, $N_a=\{C\in\varphi:\ \ol a\in C\}$, and $\varphi_0=\varphi\setminus(\varphi_a\cup N_a)$; since clauses contain no complementary pair, $\varphi_a$ and $N_a$ are disjoint. Eliminating $y$ by Davis--Putnam resolution \cite{DP} replaces $\varphi_a\cup N_a$ with the set $\mathrm{Res}_y(\varphi)$ of all non-tautological resolvents $(C\setminus\{a\})\cup(C'\setminus\{\ol a\})$ over $C\in\varphi_a$ and $C'\in N_a$, producing $\varphi^\circ=\varphi_0\cup\mathrm{Res}_y(\varphi)$. Every resolvent of two clauses of size at most $2$ has at most $2$ literals, so $\varphi^\circ$ is a $2$-CNF not containing $y$.

An assignment $\alpha$ to the remaining variables satisfies $\varphi^\circ$ iff it extends to a model of $\varphi$: every model of $\varphi$ satisfies every resolvent of clauses of $\varphi$; conversely, if neither extension of $\alpha\models\varphi^\circ$ to $y$ satisfied $\varphi$, there would be $C\in\varphi_a$ with $C\setminus\{a\}$ false under $\alpha$ and $C'\in N_a$ with $C'\setminus\{\ol a\}$ false under $\alpha$, making $(C\setminus\{a\})\cup(C'\setminus\{\ol a\})$ false under $\alpha$, hence non-tautological and falsified in $\mathrm{Res}_y(\varphi)$, a contradiction. Because $y$ is auxiliary, $\varphi^\circ$ encodes $\amo$ on $S$.

Suppose $|N_a|\le 1$. Since $a$ occurs in $\varphi$, we have $|\varphi_a|\ge 1$. If $|N_a|=0$ then $\mathrm{Res}_y(\varphi)=\emptyset$ and $|\varphi^\circ|=|\varphi|-|\varphi_a|\le|\varphi|-1$; if $|N_a|=1$ then $|\mathrm{Res}_y(\varphi)|\le|\varphi_a|$ and $|\varphi^\circ|\le|\varphi_0|+|\varphi_a|=|\varphi|-1$. Either case contradicts the minimality of $\varphi$, so $|N_a|\ge 2$.

Finally, if $a$ occurs in no clause of $\varphi$, making $a$ false in any model of $\varphi$ preserves satisfaction (only $\ol a$ can appear), so $I(a)=\emptyset$.

## Inputs outside regular form

Call $\varphi$ (with no positive input literal) *regular* if for each input $x_i$, $Q_i$ consists of exactly two clauses $\{\ol{x_i},p_i\}$ and $\{\ol{x_i},q_i\}$, with $p_i\ne q_i$ auxiliary literals. Then $\psi=\varphi\setminus\bigcup_i Q_i$ contains no input literal, and $|\varphi|=2k+|\psi|$.

**Lemma.** 
Let $\varphi$ be a minimum-size $2$-CNF encoding of $\amo$ on $S$, $k=|S|\ge 4$. Then (A) $c(k)\ge c(k-1)+3$, or (B) $c(k)\ge c(k-2)+5$, or (R) $\varphi$ is regular.

**Proof.** 
By Corollary~(cor:min), $x_i$ occurs only negatively, only in $Q_i$. We use:

$(\ast)$ *if $l\ne i$ and $\alpha\in M_l$, some $C\in Q_i$ has $C\setminus\{\ol{x_i*\}$ false under $\alpha$.} Otherwise set $x_i:=1$ in $\alpha$: clauses outside $Q_i$ are unaffected and those in $Q_i$ stay satisfied, giving a model with two true inputs.

By $(\ast)$, $Q_i\ne\emptyset$; also $\{\ol{x_i}\}\notin\varphi$ as $M_i\ne\emptyset$.

*Some $|Q_i|\ge 3$.* Then $\varphi\setminus Q_i$ encodes $\amo$ on $S\setminus\{i\}$ (for $x_i$ false it is equivalent to $\varphi$), so (A) holds.

*Some $Q_i=\{\{\ol{x_i*,\lambda\}\}$.} If $\lambda=\ol{x_j}$, take $l\notin\{i,j\}$ and $\alpha\in M_l$: $\lambda$ is true, contradicting $(\ast)$. So $\lambda=a$ is auxiliary and by $(\ast)$ false under every $\alpha\in M_l$, $l\ne i$; hence $I(a)=\{i\}$. Lemma~(lem:R) gives $D\supseteq Q_i\cup N_a$ (disjoint union) with $|N_a|\ge 2$ (Lemma~(lem:neg)), so $c(k-1)\le c(k)-3$: (A).

*All $|Q_i|=2$ and some $C=\{\ol{x_i*,\ol{x_j}\}\in\varphi$.} Write $Q_i=\{C,\{\ol{x_i},\lambda\}\}$. If $\lambda=\ol{x_t}$, take $l\notin\{i,j,t\}$ ($k\ge 4$) and $\alpha\in M_l$: both $\ol{x_j}$ and $\ol{x_t}$ are true, contradicting $(\ast)$. So $\lambda=a$ is auxiliary. For $l\notin\{i,j\}$ and $\alpha\in M_l$, $\ol{x_j}$ is true, so $(\ast)$ forces $a$ false; thus $i\in I(a)\subseteq\{i,j\}$. If $I(a)=\{i\}$, then $|D|\ge|Q_i|+|N_a|\ge 4$ and (A) holds. If $I(a)=\{i,j\}$, then $Q_i\cap Q_j=\{C\}$ so $|Q_i\cup Q_j|=3$, and by Lemma~(lem:R) ($N_a$ disjoint from both) $|D|\ge 3+2=5$: (B).

*Otherwise* all $|Q_i|=2$ and no clause contains two input literals; each $Q_i$ consists of $\{\ol{x_i},p_i\},\{\ol{x_i},q_i\}$ with distinct auxiliary literals $p_i\ne q_i$, so $\varphi$ is regular.

## The key lemma

We now prove the key lemma of the paper. In a regular $2$-CNF encoding on $k$ inputs, every input $x_i$ forces its two auxiliary literals $p_i$ and $q_i$, so some auxiliary literals have non-empty forcing sets. The lemma shows that a least-forced auxiliary literal $a$---one minimizing $|I(a)|$ over all auxiliary literals with $I(a)\ne\emptyset$---is forced by at most $\sqrt k$ inputs, ensuring that the reduction $R(a)$ deletes at most $\sqrt k$ inputs while saving $2|I(a)|+2$ clauses. In the extremal case of Chen's grid encoding, $a$ is a row literal, $I(a)$ is that row, and the sets $I(q_j)$ ($j\in I(a)$) are the pairwise disjoint columns yielding $w^2\le k$.

**Lemma.** 
Let $\varphi$ be a regular $2$-CNF encoding of $\amo$ on $S$, $k=|S|\ge 1$, and
$w=\min\{|I(a)|:\ a \text{ an auxiliary literal with } I(a)\ne\emptyset\}$. Then $w^2\le k$.

**Proof.** 
The set over which the minimum is taken is non-empty, since $i\in I(p_i)$. Call an assignment a *model of a list of auxiliary literals* if it satisfies $\psi$ and these literals. By regularity, an assignment with true inputs exactly $x_j$ satisfies $\varphi$ iff it is a model of $p_j,q_j$, and one with true inputs exactly $x_j,x_l$ satisfies $\varphi$ iff it is a model of $p_j,q_j,p_l,q_l$. Hence $I(b)=\{j:\text{ every model of }p_j,q_j\text{ makes }b\text{ true}\}$, and $\psi$ is a $2$-CNF, so Lemma~(lem:maj) applies to models of lists.

Fix $a$ with $I:=I(a)$, $|I|=w$.

*Claim A.* For each $j\in I$ one of $p_j,q_j$, say $p_j$ (after renaming), is such that every model of $p_j$ makes $a$ true. Otherwise there are models $\beta_1$ of $p_j$ and $\beta_2$ of $q_j$ both falsifying $a$; let $\beta_3$ be a model of $p_j,q_j$. Then $\mu=\maj(\beta_1,\beta_2,\beta_3)\models\psi$, $p_j$ is true in $\beta_1,\beta_3$, $q_j$ in $\beta_2,\beta_3$, and $a$ is false in $\beta_1,\beta_2$. So $\mu$ is a model of $p_j,q_j$ falsifying $a$, contradicting $j\in I(a)$.

*Consequence: $I(p_j)=I$ for all $j\in I$.* We have $j\in I(p_j)$. If $l\in I(p_j)$, every model of $p_l,q_l$ satisfies $p_j$, hence $a$ (Claim~A), so $l\in I$. Thus $\emptyset\ne I(p_j)\subseteq I$, and $|I(p_j)|\ge w=|I|$ by minimality of $w$.

*Claim B.* For $j\ne l$ in $I$ there is no model of $q_j,q_l$. Suppose $\beta_1$ is one; let $\beta_2$ be a model of $p_j,q_j$ and $\beta_3$ a model of $p_l,q_l$. As $l\in I=I(p_j)$, $\beta_3$ satisfies $p_j$; as $j\in I=I(p_l)$, $\beta_2$ satisfies $p_l$. Let $\mu=\maj(\beta_1,\beta_2,\beta_3)\models\psi$. Then $p_j$ is true in $\beta_2,\beta_3$; $q_j$ in $\beta_1,\beta_2$; $p_l$ in $\beta_2,\beta_3$; $q_l$ in $\beta_1,\beta_3$. So $\mu$ is a model of $p_j,q_j,p_l,q_l$; with true inputs $x_j,x_l$ it satisfies $\varphi$, a contradiction.

*Claim C.* The sets $I(q_j)$, $j\in I$, are pairwise disjoint and non-empty ($j\in I(q_j)$), hence each has at least $w$ elements: if $t\in I(q_j)\cap I(q_l)$ with $j\ne l$, a model of $p_t,q_t$ would be a model of $q_j,q_l$, contradicting Claim~B.

Therefore $k\ge\sum_{j\in I}|I(q_j)|\ge w\cdot w$.

## The recursion and the induction

**Proposition.** 
For every $k\ge 4$ at least one of the following holds: (A) $c(k)\ge c(k-1)+3$; (B) $c(k)\ge c(k-2)+5$; (C) there is an integer $w\ge 1$ with $w^2\le k$ and $c(k)\ge c(k-w)+2w+2$.

**Proof.** 
Let $\varphi$ be a minimum encoding on $k$ inputs. By Lemma~(lem:regular) we have (A), (B), or $\varphi$ is regular. In the regular case take $a$ and $w=|I(a)|\ge 1$ as in Lemma~(lem:key); $w^2\le k$ gives $w<k$, so $I(a)\ne S$. In Lemma~(lem:R), $D$ contains $N_a$ and the sets $Q_t$, $t\in I(a)$. The $Q_t$ are pairwise disjoint (each clause of $Q_t$ contains exactly one input literal) with two elements each, $N_a$ is disjoint from them, and $|N_a|\ge 2$ by Lemma~(lem:neg). So $|D|\ge 2w+2$ and $c(k-w)\le c(k)-2w-2$.

**Lemma.** 
Let $P(x)=4\sqrt x-\ln x$ for $x\ge 1$, and let $k\ge 18$ be an integer. Then (a) $P(k)-P(k-1)\le 1$; (b) $P(k)-P(k-2)\le 1$; (c) $P(k)-P(k-w)\le 2$ for every integer $w\ge 1$ with $w^2\le k$.

**Proof.** 
For (a) and (b), take $j\in\{1,2\}$. Since $\ln k-\ln(k-j)>0$ and $k\ge 18$,
\[
P(k)-P(k-j)\ <\ 4(\sqrt k-\sqrt{k-j})\ =\ \frac{4j}{\sqrt k+\sqrt{k-j}}\ \le\ \frac{4j}{\sqrt{18}+\sqrt{16}}\ <\ \frac{4j}{8}\ \le\ 1.
\]
For (c), set $u=w/\sqrt k$ and $t=w/k$. Since $1\le w\le\sqrt k$ and $k\ge 18$, we have $0<u\le 1$ and $0<t\le 1/\sqrt{18}<1/4$. Note that $1-t/2-t^2/2>0$ and
\[
\Bigl(1-\frac{t}{2}-\frac{t^2}{2}\Bigr)^2\ =\ (1-t)-\frac{t^2}{4}(3-2t-t^2)\ <\ 1-t,
\]
because $3-2t-t^2>3-\frac{1}{2}-\frac{1}{16}>0$; thus $\sqrt{1-t}\ge 1-t/2-t^2/2$. Also $e^{-t}\ge 1-t>0$, so $\ln(k/(k-w))=-\ln(1-t)\ge t$. Consequently,
\[
P(k)-P(k-w)\ =\ \frac{4u}{1+\sqrt{1-t}}+\ln(1-t)\ \le\ \frac{4u}{2-t/2-t^2/2}-t.
\]
Since $2-t/2-t^2/2>0$ and $u\le 1$, it suffices to check $4\le(2+t)(2-t/2-t^2/2)$. Expanding gives
\[
(2+t)\Bigl(2-\frac{t}{2}-\frac{t^2}{2}\Bigr)\ =\ 4+t\Bigl(1-\frac{3}{2}t-\frac{1}{2}t^2\Bigr)\ >\ 4,
\]
as $\frac{3}{2}t+\frac{1}{2}t^2<\frac{3}{8}+\frac{1}{32}<1$. Hence $P(k)-P(k-w)\le 2$.

**Proof (Proof of Theorem~(thm:main)).** 
We prove $c(k)\ge 2k+P(k)-51$ for all $k\ge 1$ by strong induction on $k$, where $P(x)=4\sqrt x-\ln x$. For $1\le k\le 17$, we have $\ln k\ge 0$ and $4\sqrt k\le 4\sqrt{17}<17$ (since $16\cdot 17=272<289=17^2$), so
\[
2k+4\sqrt k-\ln k-51\ <\ 34+17-51\ =\ 0\ \le\ c(k).
\]
Now let $k\ge 18$. By Proposition~(prop:rec), one of (A), (B), or (C) holds, with $k-1,k-2,k-w\in[1,k)$ (in (C), $w\le\sqrt k\le k-1$ as $k\ge 18$). Applying the induction hypothesis and Lemma~(lem:num):
\begin{align*}
\text{(A)}\quad c(k)&\ge 2(k-1)+P(k-1)-51+3\ \ge\ 2k+P(k)-51,\\
\text{(B)}\quad c(k)&\ge 2(k-2)+P(k-2)-51+5\ \ge\ 2k+P(k)-51,\\
\text{(C)}\quad c(k)&\ge 2(k-w)+P(k-w)-51+2w+2\ \ge\ 2k+P(k)-51.
\end{align*}
This establishes $c(n)\ge 2n+4\sqrt n-\ln n-51$ for all $n\ge 1$.

For the asymptotic statement, given $\varepsilon>0$, note that $\ln x<x$ for all $x>0$ (from $e^y\ge 1+y$), so $\ln n=4\ln(n^{1/4})<4n^{1/4}$. Hence $\ln n+51<\varepsilon\sqrt n$ whenever $n\ge\max\bigl((8/\varepsilon)^4,(102/\varepsilon)^2\bigr)$, yielding $c(n)\ge 2n+(4-\varepsilon)\sqrt n$. Combining this with Chen's upper bound \cite{Chen} gives $\lim_{n\to\infty}(c(n)-2n)/\sqrt n=4$.

\begin{remark*}
Width two enters the proof only through closure under majority (Lemma~(lem:maj)), in Lemma~(lem:pos) and in Claims~A and~B of Lemma~(lem:key). This restriction is necessary for the constant $4$: Krapivin, Przybocki, and Subercaseaux \cite[Theorem~1]{KPS} construct $3$-CNF encodings of $\amo(x_1,\dots,x_n)$ with $2n+2\sqrt{2n}+O(n^{1/3})$ clauses, and since $2\sqrt 2<4$, no minimum-size CNF encoding of $\amo(x_1,\dots,x_n)$ is a $2$-CNF for sufficiently large $n$. Because model sets of $3$-CNF formulas are not closed under majority, the technique of this note does not extend directly to $3$-CNF or general CNF encodings; however, a separate argument combining a critical-clause count with the regular-form induction of \cite[Appendix~B]{KPS} establishes the matching general-CNF lower bound $2n+2\sqrt{2n}-32$ for encodings of arbitrary clause width (treated in a companion note).
\end{remark*}

## Verification and Acknowledgments

The author thanks Petr Ku\v{c}era (Charles University) and Petr Savick\'{y} (Institute of Computer Science, Czech Academy of Sciences) for helpful comments and references that improved the exposition and strengthened the main statement.

The large language models Google Gemini 4 (Carbon, Neon) and Anthropic Claude (Fable 5.2, Opus 5.5), computational search scripts, and the Lean 4 proof assistant were used in developing, formally verifying, and preparing this note. The combinatorial recursion (Proposition~(prop:rec)) and the asymptotic bound $2n+(4-\varepsilon)\sqrt n$ of Theorem~(thm:main) (for every $\varepsilon>0$ and all sufficiently large $n$, with any number of auxiliary variables) are machine-checked in Lean~4 using only standard axioms; the sharper analytic induction with error term $-\ln n-51$ is proved in full in Section~(sec:induction) and checked numerically. The formalization and verification scripts are available upon request. The formalization is independently verified and registered in the Palomar Registry (`PALOMAR-2026-12-05-000094`, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000094&version=1>).

## References

- **[Chen]** J.-C.~Chen, *A new SAT encoding of the at-most-one constraint*, Proc.\ 9th Int.\ Workshop on Constraint Modelling and Reformulation (ModRef), 2010.

- **[CH]** Y.~Crama and P.~L.~Hammer, *Boolean Functions: Theory, Algorithms, and Applications*, Encyclopedia of Mathematics and Its Applications, Cambridge University Press, 2011.

- **[CKS]** N.~Creignou, S.~Khanna, and M.~Sudan, *Complexity Classifications of Boolean Constraint Satisfaction Problems*, SIAM Monographs on Discrete Mathematics and Applications, Vol.~7, SIAM, Philadelphia, 2001.

- **[DP]** M.~Davis and H.~Putnam, *A computing procedure for quantification theory*, J.\ ACM **7** (1960), no.~3, 201--215.

- **[KPS]** A.~Krapivin, B.~Przybocki, and B.~Subercaseaux, *Near-optimal encodings of cardinality constraints*, 29th Int.\ Conf.\ on Theory and Applications of Satisfiability Testing (SAT 2026), LIPIcs **377**, Paper 23; arXiv:2603.28954v2.

- **[KSV]** P.~Ku\v{c}era, P.~Savick\'{y}, and V.~Vorel, *A lower bound on CNF encodings of the at-most-one constraint*, Theoret.\ Comput.\ Sci.\ **762** (2019), 51--73.
