# Faces of central sections of simplicial polytopes

Take a centrally symmetric polytope all of whose proper faces are simplices, and cut it with a subspace of dimension d through its centre.

> **Theorem.** The section has at least as many faces of each dimension as the d-dimensional cross-polytope: at least 2^j C(d, j) faces of dimension j − 1, for j = 1, ..., d.

So it has at least 3^d nonempty faces, with equality only for cross-polytopes. This is Kalai's conjectured bound for these sections. By polarity it also holds for the linear images of centrally symmetric simple polytopes. The section may pass through vertices and contain whole faces, and its own faces need not be simplices.

The paper also proves:

- a sharper bound for the total number of faces if the section is transverse. It depends on the dimension of the polytope that is cut, and all transverse central sections of a cross-polytope attain it.
- an inequality N(T) − 1 ≤ 3^k (N(P) − 1) for sections P of codimension k that meet the interior of every facet of a simplicial polytope T. It needs no symmetry.
- the bound 2^j C(d, j) for every finite simplicial complex with a free involution for which the (d − 1)st power of the characteristic class of the quotient map is not zero modulo 2. The case j = d was known (Bárány–Lovász, Avvakumov–Karasev).

Kalai's conjecture for all centrally symmetric polytopes remains open.

- The paper: [PDF](paper/main.pdf), [source](paper/main.tex), [Hexagon 2612.10275](https://hexagonmath.org/2612.10275), [interactive page](https://onlytheorems.com/paper/central-sections)
- Tests: [sections.py](check/sections.py), [complexes.py](check/complexes.py), with their [output](check/output.txt)

## Check it yourself

The proofs are complete in the paper and do not use a computer. The two programs test the statements on small examples with exact arithmetic. They need Python 3 and no packages.

```sh
sh check/all.sh        # both programs, compared with check/output.txt, about a minute
```

`sections.py` takes random centrally symmetric simplicial polytopes of dimension 3 to 6 and random central subspaces, among them subspaces through vertices and through points inside faces. It computes the face numbers of 1,578 sections, 362 of them in two ways, and compares them with the theorems. `complexes.py` takes random complexes with a free involution and checks the bound, the parity lemma, the determinant formula and the independence statement behind it. Such tests can find mistakes but they prove nothing about the general case.

There is no formal proof.

## Who did what

AI systems run by Mack Grenfell did the mathematics and the writing. GPT-6.3 Astra, in Codex, found the theorems and the proofs and wrote the first draft. Claude Opus 5.6 checked the proofs again, rewrote the paper, weakened the hypothesis of the theorem on complexes, searched for earlier work and wrote the programs.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
