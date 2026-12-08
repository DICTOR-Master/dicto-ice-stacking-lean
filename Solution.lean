module

public import Mathlib

@[expose] public section

/-!
# Ice stackings: on the bond graph of any stacking, the keep-and-swap labellings are exactly the words in h and c (proved)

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
  rcases isEmpty_or_nonempty P with hP | ⟨⟨p0⟩⟩
  · exact ⟨fun _ => false, fun _ p => (IsEmpty.false p).elim⟩
  -- (A) within a layer all upper atoms carry the same pair
  have hA : ∀ i u u', τU i u = τU i u' := by
    intro i u u'
    induction hconn i u u' with
    | refl => rfl
    | @tail b c _ hbc ih =>
      obtain ⟨l, h1, h2⟩ := hbc
      have h := (hs i b l h1).symm.trans (hs i c l h2)
      rw [ih]; simpa using congrArg Prod.swap h
  refine ⟨fun i => (τU i p0).1, ?_⟩
  -- the upper pair of layer i
  have hU : ∀ i p, τU i p = ((τU i p0).1, (τU (i + 1) p0).1) := by
    intro i p
    obtain ⟨u, hu⟩ := hcov i p0
    have e := hs i u p0 hu
    have h2 : (τU i p0).2 = (τU (i + 1) p0).1 := by
      rw [← hv (i + 1) p0, e, hA i u p0]; rfl
    rw [hA i p p0]; ext <;> simp [h2]
  intro i p
  refine ⟨hU i p, ?_⟩
  obtain ⟨u, hu⟩ := hcov (i - 1) p
  have e := hs (i - 1) u p hu
  rw [sub_add_cancel] at e
  rw [e, hU (i - 1) u, sub_add_cancel]; rfl

/-- Conversely, the labelling given by a word obeys the keep and swap rules, for any sideways relation. -/
theorem word_is_labelling (S : ℤ → P → P → Prop) (x : ℤ → Bool) (τU τL : ℤ → P → Bool × Bool)
    (hU : ∀ i p, τU i p = (x i, x (i + 1))) (hL : ∀ i p, τL i p = (x i, x (i - 1))) :
    (∀ i p, (τL i p).1 = (τU i p).1) ∧ (∀ i u l, S i u l → τL (i + 1) l = (τU i u).swap) := by
  refine ⟨fun i p => by rw [hU, hL], fun i u l _ => ?_⟩
  rw [hU, hL]; simp

/-- Every lower atom of the bond graph of a stacking has a sideways bond down. -/
theorem bond_cover (σ : ℤ → Bool) (i : ℤ) (l : ℤ × ℤ) : ∃ u, bond σ i u l := by
  refine ⟨l, ?_⟩
  unfold bond; split <;> simp

/-- The upper atoms of each layer of the bond graph of a stacking are connected through shared lower atoms. -/
theorem bond_connected (σ : ℤ → Bool) (i : ℤ) (u u' : ℤ × ℤ) :
    Relation.ReflTransGen (fun a b => ∃ l, bond σ i a l ∧ bond σ i b l) u u' := by
  set R := fun a b => ∃ l, bond σ i a l ∧ bond σ i b l with hR
  have symm : ∀ a b, R a b → R b a := fun a b ⟨l, h1, h2⟩ => ⟨l, h2, h1⟩
  have s1 : ∀ a : ℤ × ℤ, R a (a + (1, 0)) := by
    intro a
    by_cases h : σ i
    · exact ⟨a + (1, 0), by simp [bond, h], by simp [bond, h]⟩
    · exact ⟨a, by simp [bond, h], by simp [bond, h]⟩
  have s2 : ∀ a : ℤ × ℤ, R a (a + (0, 1)) := by
    intro a
    by_cases h : σ i
    · exact ⟨a + (0, 1), by simp [bond, h], by simp [bond, h]⟩
    · exact ⟨a, by simp [bond, h], by simp [bond, h]⟩
  have line : ∀ (v : ℤ × ℤ), (∀ a, R a (a + v)) → ∀ (a : ℤ × ℤ) (m : ℤ),
      Relation.ReflTransGen R a (a + m • v) := by
    intro v hv a m
    induction m using Int.induction_on with
    | zero => rw [zero_smul, add_zero]
    | succ n ih =>
      refine ih.tail ?_
      have := hv (a + n • v)
      rwa [add_smul, one_smul, ← add_assoc]
    | pred n ih =>
      refine ih.tail ?_
      have e : a + (-(n : ℤ)) • v = a + (-(n : ℤ) - 1) • v + v := by rw [sub_smul, one_smul]; abel
      rw [e]; exact symm _ _ (hv _)
  have key : u' = u + (u'.1 - u.1) • ((1 : ℤ), (0 : ℤ)) + (u'.2 - u.2) • ((0 : ℤ), (1 : ℤ)) := by
    ext <;> simp
  rw [key]
  exact (line _ s1 u _).trans (line _ s2 _ _)

/-- **Theorem 4 on the bond graph of any stacking**: for every sequence of steps `σ`, a labelling of the atoms obeys
keep and swap exactly when it is given by a word, and the word is unique. -/
theorem keep_swap_iff_word (σ : ℤ → Bool) (τU τL : ℤ → ℤ × ℤ → Bool × Bool) :
    ((∀ i p, (τL i p).1 = (τU i p).1) ∧ (∀ i u l, bond σ i u l → τL (i + 1) l = (τU i u).swap)) ↔
      ∃! x : ℤ → Bool, ∀ i p, τU i p = (x i, x (i + 1)) ∧ τL i p = (x i, x (i - 1)) := by
  constructor
  · rintro ⟨hv, hs⟩
    obtain ⟨x, hx⟩ := labelling_is_word (bond σ) τU τL hv hs (bond_connected σ) (bond_cover σ)
    refine ⟨x, hx, fun y hy => funext fun i => ?_⟩
    have h1 := (hx i 0).1
    have h2 := (hy i 0).1
    rw [h1] at h2
    exact (Prod.mk.inj h2).1.symm
  · rintro ⟨x, hx, -⟩
    exact word_is_labelling (bond σ) x τU τL (fun i p => (hx i p).1) (fun i p => (hx i p).2)

/-- The third position: for `p ≠ q` in `ZMod 3`, `-p - q` is the position other than `p` and `q`. -/
private def nxt (p q : ZMod 3) (b : Bool) : ZMod 3 := if b then p else -p - q

private theorem nxt_ne : ∀ (p q : ZMod 3) (b : Bool), p ≠ q → nxt p q b ≠ q := by decide
private theorem nxt_letter : ∀ (p q : ZMod 3) (b : Bool), p ≠ q → decide (p = nxt p q b) = b := by decide
private theorem nxt_letter' : ∀ (p q : ZMod 3) (b : Bool), p ≠ q → decide (nxt q p b = q) = b := by decide
private theorem pos_unique : ∀ (p q r r' : ZMod 3) (b : Bool), r ≠ q → r' ≠ q →
    decide (p = r) = b → decide (p = r') = b → p ≠ q → r = r' := by decide


private theorem stacking_unique (b c : ℤ → ZMod 3) (hb : IsStacking b) (hc : IsStacking c) (h0 : b 0 = c 0)
    (h1 : b 1 = c 1) (hl : ∀ i, letter b i = letter c i) : b = c := by
  have back : ∀ (d : ℤ → ZMod 3), IsStacking d → ∀ i, d i ≠ d (i - 1) := fun d hd i h => by
    have := hd (i - 1); rw [sub_add_cancel] at this; exact this h
  have up : ∀ i, b (i - 1) = c (i - 1) → b i = c i → b (i + 1) = c (i + 1) := by
    intro i hm hi
    refine pos_unique (b (i - 1)) (b i) (b (i + 1)) (c (i + 1)) (letter b i) (hb i)
      (by rw [hi]; exact hc i) rfl ?_ (fun h => back b hb i h.symm)
    rw [hm, hl]; rfl
  have down : ∀ i, b i = c i → b (i + 1) = c (i + 1) → b (i - 1) = c (i - 1) := by
    intro i hi hp
    refine pos_unique (b (i + 1)) (b i) (b (i - 1)) (c (i - 1)) (letter b i) (fun h => back b hb i h.symm)
      (by rw [hi]; exact fun h => back c hc i h.symm) ?_ ?_ (hb i)
    · exact decide_eq_decide.mpr eq_comm
    · rw [hp, hl]; exact decide_eq_decide.mpr eq_comm
  have fw : ∀ n : ℕ, b n = c n ∧ b ((n : ℤ) + 1) = c ((n : ℤ) + 1) := by
    intro n; induction n with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ n ih =>
      push_cast
      refine ⟨ih.2, up _ (by simpa using ih.1) ih.2⟩
  have bw : ∀ n : ℕ, b (-(n : ℤ)) = c (-(n : ℤ)) ∧ b (-(n : ℤ) + 1) = c (-(n : ℤ) + 1) := by
    intro n; induction n with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ n ih =>
      have e : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by push_cast; ring
      rw [e, sub_add_cancel]
      exact ⟨down _ ih.1 ih.2, ih.1⟩
  funext i
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · exact (fw n).1
  · exact (bw n).1

/-- **Words and stackings**: for every word `x` and every two different first positions, there is exactly one
stacking with these first positions whose letter word is `x`. -/
theorem stacking_of_word (x : ℤ → Bool) (a0 a1 : ZMod 3) (h01 : a0 ≠ a1) :
    ∃! a : ℤ → ZMod 3, IsStacking a ∧ a 0 = a0 ∧ a 1 = a1 ∧ ∀ i, letter a i = x i := by
  -- forward pairs (a n, a (n + 1)) and backward pairs (a (-n), a (-n + 1))
  let fwd : ℕ → ZMod 3 × ZMod 3 := fun n => Nat.rec (a0, a1)
    (fun n pr => (pr.2, nxt pr.1 pr.2 (x ((n : ℤ) + 1)))) n
  let bwd : ℕ → ZMod 3 × ZMod 3 := fun n => Nat.rec (a0, a1)
    (fun n pr => (nxt pr.2 pr.1 (x (-(n : ℤ))), pr.1)) n
  have fwd_succ : ∀ n, fwd (n + 1) = ((fwd n).2, nxt (fwd n).1 (fwd n).2 (x ((n : ℤ) + 1))) := fun _ => rfl
  have bwd_succ : ∀ n, bwd (n + 1) = (nxt (bwd n).2 (bwd n).1 (x (-(n : ℤ))), (bwd n).1) := fun _ => rfl
  have fwd_ne : ∀ n, (fwd n).1 ≠ (fwd n).2 := by
    intro n; induction n with
    | zero => exact h01
    | succ n ih => rw [fwd_succ]; exact (nxt_ne _ _ _ ih).symm
  have bwd_ne : ∀ n, (bwd n).1 ≠ (bwd n).2 := by
    intro n; induction n with
    | zero => exact h01
    | succ n ih => rw [bwd_succ]; exact nxt_ne _ _ _ (Ne.symm ih)
  let a : ℤ → ZMod 3 := fun i => match i with
    | Int.ofNat n => (fwd n).1
    | Int.negSucc n => (bwd (n + 1)).1
  have aN : ∀ n : ℕ, a n = (fwd n).1 := fun _ => rfl
  have aN1 : ∀ n : ℕ, a ((n : ℤ) + 1) = (fwd n).2 := fun n => by
    have : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this]
  have aZ : ∀ n : ℕ, a (-(n : ℤ)) = (bwd n).1 := by
    intro n; cases n with
    | zero => rfl
    | succ n => rfl
  have aZ1 : ∀ n : ℕ, a (-(n : ℤ) + 1) = (bwd n).2 := by
    intro n; cases n with
    | zero => rfl
    | succ n =>
      have : (-((n + 1 : ℕ) : ℤ) + 1) = -(n : ℤ) := by push_cast; ring
      rw [this, aZ]
  have stack : IsStacking a := by
    intro i
    rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
    · rw [aN1, aN]; exact (fwd_ne n).symm
    · rw [aZ1, aZ]; exact (bwd_ne n).symm
  have letterNeg : ∀ n : ℕ, letter a (-(n : ℤ)) = x (-(n : ℤ)) := by
    intro n
    unfold letter
    have e1 : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, aZ (n + 1), aZ1 n, bwd_succ]
    exact nxt_letter' _ _ _ (bwd_ne n)
  have letterPos : ∀ n : ℕ, letter a ((n : ℤ) + 1) = x ((n : ℤ) + 1) := by
    intro n
    unfold letter
    have e1 : (n : ℤ) + 1 + 1 = ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [add_sub_cancel_right, e1, aN1 (n + 1), aN n, fwd_succ]
    exact nxt_letter _ _ _ (fwd_ne n)
  have letters : ∀ i, letter a i = x i := by
    intro i
    rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
    · cases n with
      | zero => simpa using letterNeg 0
      | succ n => push_cast; exact letterPos n
    · exact letterNeg n
  refine ⟨a, ⟨stack, rfl, rfl, letters⟩, fun c ⟨hc, c0, c1, hcl⟩ => ?_⟩
  exact stacking_unique c a hc stack (by rw [c0]) (by rw [c1]) (fun i => by rw [hcl, letters])

/-- The letter of a layer is h exactly when the stacking turns there: the step into the layer and the step out of it
go in opposite directions. -/
theorem letter_eq_dir_change (a : ℤ → ZMod 3) (ha : IsStacking a) (i : ℤ) :
    letter a i = (dir a (i - 1) != dir a i) := by
  unfold letter dir
  rw [sub_add_cancel]
  have h1 := ha (i - 1)
  rw [sub_add_cancel] at h1
  have h2 := ha i
  revert h1 h2
  generalize a (i - 1) = p
  generalize a i = q
  generalize a (i + 1) = r
  revert p q r
  decide

/-- Keep alone is not enough: on the atoms of the bond graph (sites `ℤ × ℤ`) a labelling obeying keep need not be a
word, since two columns of one layer can carry different pairs. -/
theorem keep_alone_not_enough :
    ∃ τU τL : ℤ → ℤ × ℤ → Bool × Bool, (∀ i p, (τL i p).1 = (τU i p).1) ∧
      ¬ ∃ x : ℤ → Bool, ∀ i p, τU i p = (x i, x (i + 1)) := by
  refine ⟨fun _ p => (decide (p = 0), decide (p = 0)), fun _ p => (decide (p = 0), decide (p = 0)),
    fun _ _ => rfl, ?_⟩
  rintro ⟨x, hx⟩
  have h1 := hx 0 0
  have h2 := hx 0 (1, 0)
  simp only [Prod.mk.injEq] at h1 h2
  rw [← h1.1] at h2
  exact absurd h2.1 (by decide)

/-- Swap alone is not enough: on the bond graph of any stacking a labelling obeying swap need not be a word. -/
theorem swap_alone_not_enough (σ : ℤ → Bool) :
    ∃ τU τL : ℤ → ℤ × ℤ → Bool × Bool, (∀ i u l, bond σ i u l → τL (i + 1) l = (τU i u).swap) ∧
      ¬ ∃ x : ℤ → Bool, ∀ i p, τU i p = (x i, x (i + 1)) := by
  refine ⟨fun _ _ => (true, false), fun _ _ => (false, true), fun _ _ _ _ => rfl, ?_⟩
  rintro ⟨x, hx⟩
  have h1 := hx 0 0
  have h2 := hx 1 0
  simp only [Prod.mk.injEq] at h1 h2
  rw [zero_add] at h1
  rw [← h1.2] at h2
  exact absurd h2.1 (by decide)

/-- Connectedness is needed: with two columns, each upper atom bonded only to the lower atom of its own column
(every lower atom bonded down, the layer not connected), keep and swap admit a labelling that is not a word. -/
theorem needs_hconn :
    ∃ (S : ℤ → Bool → Bool → Prop) (τU τL : ℤ → Bool → Bool × Bool), (∀ i p, (τL i p).1 = (τU i p).1) ∧
      (∀ i u l, S i u l → τL (i + 1) l = (τU i u).swap) ∧ (∀ i l, ∃ u, S i u l) ∧
      ¬ ∃ x : ℤ → Bool, ∀ i p, τU i p = (x i, x (i + 1)) ∧ τL i p = (x i, x (i - 1)) := by
  refine ⟨fun _ u l => u = l, fun _ p => (p, p), fun _ p => (p, p), fun _ _ => rfl, ?_, fun _ l => ⟨l, rfl⟩, ?_⟩
  · rintro i u l rfl; rfl
  · rintro ⟨x, hx⟩
    have h1 := (hx 0 true).1
    have h2 := (hx 0 false).1
    simp only [Prod.mk.injEq] at h1 h2
    rw [← h1.1] at h2
    exact Bool.noConfusion h2.1

/-- A bond down from every lower atom is needed: with one column and no sideways bonds (the layer trivially
connected), keep and swap admit a labelling that is not a word. -/
theorem needs_hcov :
    ∃ (S : ℤ → Unit → Unit → Prop) (τU τL : ℤ → Unit → Bool × Bool), (∀ i p, (τL i p).1 = (τU i p).1) ∧
      (∀ i u l, S i u l → τL (i + 1) l = (τU i u).swap) ∧
      (∀ i u u', Relation.ReflTransGen (fun a b => ∃ l, S i a l ∧ S i b l) u u') ∧
      ¬ ∃ x : ℤ → Bool, ∀ i p, τU i p = (x i, x (i + 1)) ∧ τL i p = (x i, x (i - 1)) := by
  refine ⟨fun _ _ _ => False, fun _ _ => (true, false), fun _ _ => (true, true), fun _ _ => rfl,
    fun _ _ _ h => h.elim, fun _ _ _ => Relation.ReflTransGen.refl, ?_⟩
  rintro ⟨x, hx⟩
  have h1 := (hx 0 ()).1
  have h2 := (hx 1 ()).1
  simp only [Prod.mk.injEq] at h1 h2
  rw [zero_add] at h1
  rw [← h1.2] at h2
  exact absurd h2.1 (by decide)

/-- **The key as a finite statement**: on the abstract slanted hexagon, over the twelve matchings of corners, the
marks of cell types `(x, y)` and `(x', y')` fit for some matching exactly when `(x', y') = (y, x)`. -/
theorem key_fits_iff (x y x' y' : Bool) :
    (∃ r s, ∀ k, fits (marks x y k) (marks x' y' (matching r s k)) = true) ↔ (x' = y ∧ y' = x) := by
  revert x y x' y'
  decide

end DictoIce
