# Ice Stackings: the Keep-and-Swap Rule in Lean

A Lean 4 / Mathlib formalisation of **Theorem 4 of DICTO's paper #131** on the bond graph of every stacking, with the
link between letter words and stackings and an abstract form of the key of Proposition 4(a): *Four Cells Build Every
Ice Stacking* (Version 1, 8 December 2026, DICTO DOI: [10.5281/zenodo.24962889](https://doi.org/10.5281/zenodo.24962889);
all versions [10.5281/zenodo.24962888](https://doi.org/10.5281/zenodo.24962888)).

Repository: <https://github.com/DICTOR-Master/dicto-ice-stacking-lean>.

**Known, new, and the question answered.** The stacking of ordinary ice, hexagonal (Ih), cubic (Ic) or
stacking-disordered, is written as a word in the letters h and c (Jagodzinski's notation; the related numerical symbols
are Zhdanov's and Ramsdell's). Paper #131 labels every atom of the bond graph of a stacking by an ordered pair of
letters and states two contact rules: across a vertical bond the two atoms keep their first letter (keep); across a
sideways bond they carry swapped pairs (swap). New here: a machine-checked proof that, **on the bond graph of any
stacking, the labellings obeying keep and swap correspond one to one to the words in h and c**, that every word is the
letter word of exactly one stacking from any two first positions, that neither rule alone is enough, and that the key's
mark pattern fits exactly the pairs of cell types `(x, y)`, `(y, x)`. Question answered: does the keep-and-swap rule on
the bond graph of a stacking admit exactly the stacking words? Yes.

Author and maintainer: DICTO. The statements and proofs were written with an AI agent (Claude Code, Opus); see
`formalization.yaml`, section `automation`.

## The result

```lean
def bond (σ : ℤ → Bool) (i : ℤ) (u l : ℤ × ℤ) : Prop :=
  if σ i then l = u ∨ l = u + (1, 0) ∨ l = u + (0, 1) else l = u ∨ l = u - (1, 0) ∨ l = u - (0, 1)

theorem keep_swap_iff_word (σ : ℤ → Bool) (τU τL : ℤ → ℤ × ℤ → Bool × Bool) :
    ((∀ i p, (τL i p).1 = (τU i p).1) ∧ (∀ i u l, bond σ i u l → τL (i + 1) l = (τU i u).swap)) ↔
      ∃! x : ℤ → Bool, ∀ i p, τU i p = (x i, x (i + 1)) ∧ τL i p = (x i, x (i - 1))

theorem stacking_of_word (x : ℤ → Bool) (a0 a1 : ZMod 3) (h01 : a0 ≠ a1) :
    ∃! a : ℤ → ZMod 3, IsStacking a ∧ a 0 = a0 ∧ a 1 = a1 ∧ ∀ i, letter a i = x i
```

Layers are indexed by `ℤ`; sites are the points of the triangular lattice, coordinates `ℤ × ℤ` (steps `e₁ = (1, 0)`,
`e₂ = (0, 1)`). Over each site a layer has a lower and an upper atom joined by a vertical bond; `τU i p`, `τL i p` are
their labels (pairs of letters, `Bool` standing for h and c). `σ i` says whether layer `i + 1` lies one position forward
or back; `bond σ i u l`: the upper atom of layer `i` over `u` is bonded sideways to the lower atom of layer `i + 1` over
`l`, one of its three nearest sites (the paper's Section 5, "The bond graph"). A stacking is a sequence of positions
`a : ℤ → ZMod 3` with consecutive layers in different positions (`IsStacking`); `letter a i` is h exactly when the layers
below and above layer `i` are in the same position; its bond graph is `bond (dir a)`, `dir a i` the direction of the
step from layer `i` to `i + 1`.

12 compared theorems (namespace `DictoIce`):

| Lean | Statement |
|---|---|
| `keep_swap_iff_word` | on the bond graph of any stacking, keep-and-swap labellings are exactly the word labellings, with a unique word |
| `labelling_is_word` | the abstract lemma: on any layered bond graph (`hconn`, `hcov`), keep-and-swap labellings are words |
| `word_is_labelling` | every word labelling obeys keep and swap, for any sideways relation |
| `bond_cover`, `bond_connected` | the bond graph of a stacking satisfies `hcov` and `hconn` |
| `stacking_of_word` | every word is the letter word of exactly one stacking with given first positions `a0 ≠ a1` |
| `letter_eq_dir_change` | a layer is h exactly when the steps into and out of it go in opposite directions |
| `keep_alone_not_enough`, `swap_alone_not_enough` | neither rule alone forces a word |
| `needs_hconn`, `needs_hcov` | neither hypothesis of the abstract lemma can be dropped |
| `key_fits_iff` | on the abstract slanted hexagon, over the twelve matchings, types `(x, y)` and `(x', y')` fit exactly when `(x', y') = (y, x)` |

The main statement of the abstract lemma, verbatim:

```lean
theorem labelling_is_word
    (S : ℤ → P → P → Prop) (τU τL : ℤ → P → Bool × Bool)
    (hv : ∀ i p, (τL i p).1 = (τU i p).1)
    (hs : ∀ i u l, S i u l → τL (i + 1) l = (τU i u).swap)
    (hconn : ∀ i u u', Relation.ReflTransGen (fun a b => ∃ l, S i a l ∧ S i b l) u u')
    (hcov : ∀ i l, ∃ u, S i u l) :
    ∃ x : ℤ → Bool, ∀ i p, τU i p = (x i, x (i + 1)) ∧ τL i p = (x i, x (i - 1))
```

## Correspondence with the paper

| #131 | Lean (`Challenge.lean`) |
|---|---|
| Section 5, the bond graph of a stacking (three nearest sites; every lower atom bonded down; layers connected) | `bond`, `bond_cover`, `bond_connected` |
| Theorem 4: keep-and-swap labellings are exactly the words | `keep_swap_iff_word` (with `labelling_is_word`, `word_is_labelling`) |
| Theorem 4: every word is the letter word of a stacking (positions: h repeats the one before last, c takes the third) | `stacking_of_word`, `letter_eq_dir_change` |
| Theorem 4, controls: keep alone is not enough | `keep_alone_not_enough`; also `swap_alone_not_enough`, `needs_hconn`, `needs_hcov` |
| Proposition 4(a), the key's pattern on the twelve matchings | `key_fits_iff` (abstract hexagon) |

## What is assumed and what is not formalised

The bond graph is the combinatorial one of the paper's Section 5: sites of the triangular lattice, each upper atom bonded
to the three nearest lower sites of the next layer. That this graph is the bond graph of the real crystal is not derived
from coordinates. `key_fits_iff` works on an abstract hexagon: the cyclic order of the corners (level, away, away, level,
toward, toward) and that the twelve matchings are the rotations and reflections of the hexagon are a modelling
assumption; the exact geometry of the cells and of their slanted hexagons (Proposition 4, checked exactly in the paper's
study) is not formalised. Also not formalised: the four oxygen cells (Theorem 1), the similarity with the
three-heptahedra solid (Theorem 2), the heptahedron counts (Proposition 5), and that the cells of a stacking carry the
labelling given by its letter word (Theorem 1 with Theorem 4). Open in the paper and not stated here: whether every
face-to-face assembly of the keyed cells has the contacts of a layered bond graph (rigidity).

## Proof account

`Solution.lean` repeats the definitions block of `Challenge.lean` verbatim, restates each theorem word for word, and
proves it; the proofs are short and need no separate library.

* `labelling_is_word`: swap on two sideways bonds into the same lower atom gives two upper atoms of a layer the same
  pair; by induction along `hconn` all upper atoms of a layer share one pair; a bond down (`hcov`) and keep give the
  second letter of layer `i` as the first letter of layer `i + 1`; the lower pairs follow from swap.
* `bond_connected`: the upper atoms over `u` and `u ± e₁`, `u ± e₂` share a lower neighbour, and these steps reach every
  site. `keep_swap_iff_word` combines the abstract lemma with `bond_cover` and `bond_connected`; the word is the first
  letter of any upper atom of each layer, hence unique.
* `stacking_of_word`: the positions are built forward and backward from `a0, a1` (h: the position before last; c: the
  third position, `-p - q` in `ZMod 3`), and are unique by the same recursion; finite facts about `ZMod 3` by `decide`.
* `key_fits_iff`: a finite check by `decide`.

## Why it is of interest

* **A rule that makes whole layers choose together, proved for every stacking.** Keep and swap are local contact rules
  between neighbouring atoms; the theorem shows that on the bond graph of any stacking they force one letter per layer
  and nothing else, and every word arises. The necessity controls show that neither rule and neither graph property can
  be dropped.
* **Words and stackings, both ways.** The classical correspondence between h/c words and A, B, C stackings is stated and
  proved exactly (for every word and every start).
* **The key as a finite statement.** The pattern of bumps and sockets fits exactly the legal pairs `(x, y)`, `(y, x)`.

## Literature and sources checked

H. Jagodzinski, Acta Crystallographica 2 (1949) 201–207 (the h/c notation); G. S. Zhdanov, Doklady Akademii Nauk SSSR
48 (1945), and L. S. Ramsdell, American Mineralogist 32 (1947) 64–82 (numerical symbols), as cited in the paper; the
paper's own references for ice stacking. A web search of 8 December 2026 for formalisations of h/c stacking words in Lean
or another proof assistant found none; we found no earlier formalisation in the sources checked.

## Files

- `Challenge.lean`: the statement surface (definitions and statements, every proof `sorry`), 12 compared theorems;
  read this first.
- `Solution.lean`: the same definitions and statements with proofs.
- `comparator.json`: the 12 compared theorems and the permitted axioms.
- `formalization.yaml`: metadata (v0.4).
- `scripts/`: `check-lean-sources.py`, `verify-comparator.sh`, `validate-formalization.rb` (Palomar template),
  `compare_statements.py` (every Challenge theorem stated word for word in Solution up to its `:= by`, the names those
  of `comparator.json`, and the definitions block of Challenge copied verbatim, in one piece, into Solution).

## Build and check

```text
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
python3 scripts/compare_statements.py Challenge.lean Solution.lean comparator.json
./scripts/verify-comparator.sh
```

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. `scripts/verify-comparator.sh` runs the toolchain's
`lake comparator` with Lean's kernel and the independent kernels NanoDa and con-ron. Axioms: `propext`,
`Classical.choice`, `Quot.sound` only (several theorems use a subset); no `sorry` outside `Challenge.lean`, no
`native_decide` (the finite checks use `decide`). The entry's own modules compile in seconds once Mathlib's cache is
fetched.

Controls. Proved inside the entry: `keep_alone_not_enough`, `swap_alone_not_enough`, `needs_hconn`, `needs_hcov`.
Changed claims fail: copies of the entry with a statement changed in `Challenge.lean` are rejected by the comparator
("theorem statement do not match"), and the original proofs do not prove changed statements (listed in the submission
notes).

Submission, when the author decides: <https://submit.palomar-registry.org/>.

## Authorship

DICTO: the questions and directions of paper #131. The h/c notation is Jagodzinski's. The computations and proofs, the
Lean statements and proofs, and drafting were done with Claude (Anthropic); see `formalization.yaml`, section
`automation`. The paper has not had human peer review; no independent human line-by-line audit of the Lean code has
been made.

## Licence

Apache-2.0 (`LICENSE`). The paper is CC BY-SA 4.0.
