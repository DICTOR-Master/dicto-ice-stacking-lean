module

public import Mathlib

@[expose] public section

/-!
# Ice stackings: on the bond graph of any stacking, the keep-and-swap labellings are exactly the words in h and c

Source: DICTO, *Four Cells Build Every Ice Stacking*, paper #131, Version 1, 8 December 2026, Theorem 4 (keep and swap
on the bond graph) and Proposition 4(a) in an abstract form, DICTO DOI: 10.5281/zenodo.24962889 (all versions:
10.5281/zenodo.24962888).

**Atoms and labels.** Layers are indexed by `ℤ`. In layer `i` each site has a lower and an upper atom, joined by a
vertical bond. A labelling gives every atom an ordered pair of letters (`Bool`, standing for h and c): `τU i p` for
the upper atom and `τL i p` for the lower atom of layer `i` over site `p`. KEEP: the two atoms of every vertical bond
share their first letter. SWAP: the two atoms of every sideways bond carry swapped pairs.

**The bond graph of a stacking** (`bond`). Sites are the points of the triangular lattice, coordinates `ℤ × ℤ`. Layer
`i + 1` lies one position forward or back from layer `i` (`σ i`), and each upper atom of layer `i` is bonded sideways
to the lower atoms of layer `i + 1` over its three nearest sites: `u`, `u + e₁`, `u + e₂` forward, or `u`, `u - e₁`,
`u - e₂` back. A stacking is a sequence of positions `a : ℤ → ZMod 3` (A, B, C) with consecutive layers in different
positions (`IsStacking`); `letter a i` is h (`true`) when the layers below and above layer `i` are in the same
position; `dir a i` is the direction of the step from layer `i` to `i + 1`, so the bond graph of the stacking `a` is
`bond (dir a)`.

**Informal statements.** `keep_swap_iff_word`: for every `σ`, a labelling of the bond graph obeys keep and swap exactly
when it is given by a word `x : ℤ → Bool`, upper atoms of layer `i` labelled `(x i, x (i + 1))` and lower atoms
`(x i, x (i - 1))`, and the word is then unique; with `bond_cover` and `bond_connected` (every lower atom has a bond
down; each layer's upper atoms are connected through shared lower atoms) it rests on the abstract lemma
`labelling_is_word` and its converse `word_is_labelling`. `stacking_of_word`: every word is the letter word of exactly
one stacking with any two different first positions; `letter_eq_dir_change`: a layer is h exactly when the stacking
turns there. Controls: `keep_alone_not_enough`, `swap_alone_not_enough` (neither rule alone forces a word),
`needs_hconn`, `needs_hcov` (neither hypothesis of the abstract lemma can be dropped). `key_fits_iff`: on an abstract
slanted hexagon (corners level, away, away, level, toward, toward; bumps of the own letter away, sockets of the
neighbour letter toward), over the twelve matchings of corners, types `(x, y)` and `(x', y')` fit exactly when
`(x', y') = (y, x)`; the hexagon geometry itself is a modelling assumption, not derived here.
-/

namespace DictoIce

/-- The bond graph of a stacking: the upper atom of layer `i` over site `u` is bonded sideways to the lower atom of
layer `i + 1` over site `l` when `l` is one of its three nearest sites. Sites are points of the triangular lattice in
the coordinates `ℤ × ℤ` (steps `e₁ = (1, 0)`, `e₂ = (0, 1)`); `σ i` says whether layer `i + 1` lies one position
forward (`true`) or back (`false`) from layer `i`. -/
def bond (σ : ℤ → Bool) (i : ℤ) (u l : ℤ × ℤ) : Prop :=
  if σ i then l = u ∨ l = u + (1, 0) ∨ l = u + (0, 1) else l = u ∨ l = u - (1, 0) ∨ l = u - (0, 1)

/-- A stacking as a sequence of layer positions `A, B, C` (`ZMod 3`), consecutive layers in different positions. -/
def IsStacking (a : ℤ → ZMod 3) : Prop :=
  ∀ i, a (i + 1) ≠ a i

/-- The letter of layer `i` of a stacking: `true` (h) when the layers below and above it are in the same position,
`false` (c) when all three positions occur. -/
def letter (a : ℤ → ZMod 3) (i : ℤ) : Bool :=
  decide (a (i - 1) = a (i + 1))

/-- The direction of the step from layer `i` to layer `i + 1`: `true` when one position forward. -/
def dir (a : ℤ → ZMod 3) (i : ℤ) : Bool :=
  decide (a (i + 1) = a i + 1)

/-- Marks on the corners of a slanted hexagon: none (level corners), a bump of a letter, a socket of a letter. -/
inductive Mark
  | level
  | bump (b : Bool)
  | socket (b : Bool)
  deriving DecidableEq

/-- The marks of a cell of type `(x, y)` on a slanted hexagon, corners in cyclic order: level, away, away, level,
toward, toward (away from and toward the cell's own vertical bond); bumps of its own letter `x` on the away corners,
sockets of its neighbour letter `y` on the toward corners. -/
def marks (x y : Bool) : Fin 6 → Mark :=
  ![Mark.level, Mark.bump x, Mark.bump x, Mark.level, Mark.socket y, Mark.socket y]

/-- Two corners fit: level on level, or a bump on a socket of the same letter. -/
def fits : Mark → Mark → Bool
  | Mark.level, Mark.level => true
  | Mark.bump b, Mark.socket b' => b == b'
  | Mark.socket b, Mark.bump b' => b == b'
  | _, _ => false

/-- The twelve ways of matching the corners of two hexagons: the rotations `k ↦ k + r` and the reflections
`k ↦ r - k`. -/
def matching (r : Fin 6) (s : Bool) (k : Fin 6) : Fin 6 :=
  if s then r - k else k + r

-- END DEFINITIONS

variable {P : Type*}

/-- Every labelling obeying the keep and swap rules on a layered bond graph is a word of layer letters (the abstract
lemma: the bond graph enters through `hconn` and `hcov`). -/
theorem labelling_is_word
    (S : ℤ → P → P → Prop) (τU τL : ℤ → P → Bool × Bool)
    (hv : ∀ i p, (τL i p).1 = (τU i p).1)
    (hs : ∀ i u l, S i u l → τL (i + 1) l = (τU i u).swap)
    (hconn : ∀ i u u', Relation.ReflTransGen (fun a b => ∃ l, S i a l ∧ S i b l) u u')
    (hcov : ∀ i l, ∃ u, S i u l) :
    ∃ x : ℤ → Bool, ∀ i p, τU i p = (x i, x (i + 1)) ∧ τL i p = (x i, x (i - 1)) := by
  sorry

/-- Conversely, the labelling given by a word obeys the keep and swap rules, for any sideways relation. -/
theorem word_is_labelling (S : ℤ → P → P → Prop) (x : ℤ → Bool) (τU τL : ℤ → P → Bool × Bool)
    (hU : ∀ i p, τU i p = (x i, x (i + 1))) (hL : ∀ i p, τL i p = (x i, x (i - 1))) :
    (∀ i p, (τL i p).1 = (τU i p).1) ∧ (∀ i u l, S i u l → τL (i + 1) l = (τU i u).swap) := by
  sorry

/-- Every lower atom of the bond graph of a stacking has a sideways bond down. -/
theorem bond_cover (σ : ℤ → Bool) (i : ℤ) (l : ℤ × ℤ) : ∃ u, bond σ i u l := by
  sorry

/-- The upper atoms of each layer of the bond graph of a stacking are connected through shared lower atoms. -/
theorem bond_connected (σ : ℤ → Bool) (i : ℤ) (u u' : ℤ × ℤ) :
    Relation.ReflTransGen (fun a b => ∃ l, bond σ i a l ∧ bond σ i b l) u u' := by
  sorry

/-- **Theorem 4 on the bond graph of any stacking**: for every sequence of steps `σ`, a labelling of the atoms obeys
keep and swap exactly when it is given by a word, and the word is unique. -/
theorem keep_swap_iff_word (σ : ℤ → Bool) (τU τL : ℤ → ℤ × ℤ → Bool × Bool) :
    ((∀ i p, (τL i p).1 = (τU i p).1) ∧ (∀ i u l, bond σ i u l → τL (i + 1) l = (τU i u).swap)) ↔
      ∃! x : ℤ → Bool, ∀ i p, τU i p = (x i, x (i + 1)) ∧ τL i p = (x i, x (i - 1)) := by
  sorry

/-- **Words and stackings**: for every word `x` and every two different first positions, there is exactly one
stacking with these first positions whose letter word is `x`. -/
theorem stacking_of_word (x : ℤ → Bool) (a0 a1 : ZMod 3) (h01 : a0 ≠ a1) :
    ∃! a : ℤ → ZMod 3, IsStacking a ∧ a 0 = a0 ∧ a 1 = a1 ∧ ∀ i, letter a i = x i := by
  sorry

/-- The letter of a layer is h exactly when the stacking turns there: the step into the layer and the step out of it
go in opposite directions. -/
theorem letter_eq_dir_change (a : ℤ → ZMod 3) (ha : IsStacking a) (i : ℤ) :
    letter a i = (dir a (i - 1) != dir a i) := by
  sorry

/-- Keep alone is not enough: on the atoms of the bond graph (sites `ℤ × ℤ`) a labelling obeying keep need not be a
word, since two columns of one layer can carry different pairs. -/
theorem keep_alone_not_enough :
    ∃ τU τL : ℤ → ℤ × ℤ → Bool × Bool, (∀ i p, (τL i p).1 = (τU i p).1) ∧
      ¬ ∃ x : ℤ → Bool, ∀ i p, τU i p = (x i, x (i + 1)) := by
  sorry

/-- Swap alone is not enough: on the bond graph of any stacking a labelling obeying swap need not be a word. -/
theorem swap_alone_not_enough (σ : ℤ → Bool) :
    ∃ τU τL : ℤ → ℤ × ℤ → Bool × Bool, (∀ i u l, bond σ i u l → τL (i + 1) l = (τU i u).swap) ∧
      ¬ ∃ x : ℤ → Bool, ∀ i p, τU i p = (x i, x (i + 1)) := by
  sorry

/-- Connectedness is needed: with two columns, each upper atom bonded only to the lower atom of its own column
(every lower atom bonded down, the layer not connected), keep and swap admit a labelling that is not a word. -/
theorem needs_hconn :
    ∃ (S : ℤ → Bool → Bool → Prop) (τU τL : ℤ → Bool → Bool × Bool), (∀ i p, (τL i p).1 = (τU i p).1) ∧
      (∀ i u l, S i u l → τL (i + 1) l = (τU i u).swap) ∧ (∀ i l, ∃ u, S i u l) ∧
      ¬ ∃ x : ℤ → Bool, ∀ i p, τU i p = (x i, x (i + 1)) ∧ τL i p = (x i, x (i - 1)) := by
  sorry

/-- A bond down from every lower atom is needed: with one column and no sideways bonds (the layer trivially
connected), keep and swap admit a labelling that is not a word. -/
theorem needs_hcov :
    ∃ (S : ℤ → Unit → Unit → Prop) (τU τL : ℤ → Unit → Bool × Bool), (∀ i p, (τL i p).1 = (τU i p).1) ∧
      (∀ i u l, S i u l → τL (i + 1) l = (τU i u).swap) ∧
      (∀ i u u', Relation.ReflTransGen (fun a b => ∃ l, S i a l ∧ S i b l) u u') ∧
      ¬ ∃ x : ℤ → Bool, ∀ i p, τU i p = (x i, x (i + 1)) ∧ τL i p = (x i, x (i - 1)) := by
  sorry

/-- **The key as a finite statement**: on the abstract slanted hexagon, over the twelve matchings of corners, the
marks of cell types `(x, y)` and `(x', y')` fit for some matching exactly when `(x', y') = (y, x)`. -/
theorem key_fits_iff (x y x' y' : Bool) :
    (∃ r s, ∀ k, fits (marks x y k) (marks x' y' (matching r s k)) = true) ↔ (x' = y ∧ y' = x) := by
  sorry

end DictoIce
