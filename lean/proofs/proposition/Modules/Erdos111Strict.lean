/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Tanner Clary.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Author of the original proof: Tanner Clary. The definition
`SimpleGraph.chromaticCardinal` follows the Formal Conjectures Authors.
-/
import Mathlib


/-!
Erdős Problem 111, strict finite bipartization.

Adapted from Tanner Clary's Solution.lean at c6c96fa3e993f1859b297eb508f46d44ea9102e3.
This version makes the construction universe-polymorphic, adds zero-cost lifting of
weighted colorings, and bounds edge deletion for arbitrary finite subgraphs.
The fixed-coefficient argument is also discussed by Cinna Davis in
“Erdős Problem 111: Arbitrary Cardinal Bipartization.”
-/

open Filter Cardinal SimpleGraph Set
open scoped BigOperators Classical

namespace SimpleGraph

/-- The chromatic cardinal is the minimal number of colors needed to color a graph. -/
noncomputable def chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

end SimpleGraph

namespace Erdos111

universe u

/- Part 1: Increasing tuples and shift graphs -/

abbrev IncTuple (L : Type*) [LinearOrder L] (j : ℕ) :=
  { f : Fin j → L // StrictMono f }

namespace IncTuple

variable {L : Type*} [LinearOrder L]

def left {j : ℕ} (x : IncTuple L (j + 1)) : IncTuple L j :=
  ⟨fun i => x.1 i.castSucc, fun _ _ hab => x.2 (Fin.castSucc_lt_castSucc_iff.mpr hab)⟩

def right {j : ℕ} (x : IncTuple L (j + 1)) : IncTuple L j :=
  ⟨fun i => x.1 i.succ, fun _ _ hab => x.2 (Fin.succ_lt_succ_iff.mpr hab)⟩

def last {j : ℕ} (x : IncTuple L (j + 1)) : L :=
  x.1 (Fin.last j)

lemma left_right_eq_right_left {j : ℕ} (z : IncTuple L (j + 2)) :
    z.left.right = z.right.left := by
  ext i
  rfl

lemma left_last_lt_right_last {j : ℕ} (z : IncTuple L (j + 2)) :
    z.left.last < z.right.last := by
  change z.1 (Fin.last j).castSucc < z.1 (Fin.last j).succ
  exact z.2 Fin.castSucc_lt_succ

lemma left_right_injective {j : ℕ} :
    Function.Injective (fun z : IncTuple L (j + 2) => (z.left, z.right)) := by
  intro x y h
  have hl : x.left = y.left := congrArg Prod.fst h
  have hr : x.right = y.right := congrArg Prod.snd h
  ext i
  refine Fin.cases ?_ ?_ i
  · have := congrArg (fun t => t.1 0) hl
    simpa [left] using this
  · intro m
    have := congrArg (fun t => t.1 m) hr
    simpa [right] using this

end IncTuple

/-- Directed shift adjacency on strictly increasing `(j + 1)`-tuples.
For `j = 0`, `x.right = y.left` holds trivially so this reduces to `x.last < y.last`.
For `j ≥ 1`, `x.right = y.left` already implies `x.last < y.last`. -/
def shiftDir {L : Type*} [LinearOrder L] {j : ℕ} (x y : IncTuple L (j + 1)) : Prop :=
  x.right = y.left ∧ x.last < y.last

lemma shiftDir_left_right {L : Type*} [LinearOrder L] {j : ℕ} (z : IncTuple L (j + 2)) :
    shiftDir z.left z.right :=
  ⟨IncTuple.left_right_eq_right_left z, IncTuple.left_last_lt_right_last z⟩

lemma shiftDir_of_right_eq_left {L : Type*} [LinearOrder L] {j : ℕ}
    {x y : IncTuple L (j + 2)} (h : x.right = y.left) : shiftDir x y := by
  refine ⟨h, ?_⟩
  have h1 : x.last = x.right.last := by
    simp [IncTuple.last, IncTuple.right, Fin.succ_last]
  have h2 : y.left.last < y.last := by
    change y.1 (Fin.last j).castSucc < y.1 (Fin.last (j + 1))
    exact y.2 (by simp [Fin.lt_def])
  rw [h1, h]
  exact h2

lemma shiftDir_glue {L : Type*} [LinearOrder L] {j : ℕ} {q₁ q₂ : IncTuple L (j + 1)}
    (h : shiftDir q₁ q₂) : ∃ z : IncTuple L (j + 2), z.left = q₁ ∧ z.right = q₂ := by
  let f : Fin (j + 2) → L := Fin.lastCases q₂.last q₁.1
  have hf : StrictMono f := by
    intro a b hab
    revert a hab
    refine Fin.lastCases ?_ ?_ b
    · intro a
      refine Fin.lastCases (fun hab => (lt_irrefl _ hab).elim) (fun a' _ => ?_) a
      simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc]
      exact lt_of_le_of_lt (q₁.2.monotone (Fin.le_last a')) h.2
    · intro b' a
      refine Fin.lastCases (fun hab => ?_) (fun a' hab => ?_) a
      · exact absurd hab (not_lt.mpr (Fin.le_last _))
      · simp only [f, Fin.lastCases_castSucc]
        exact q₁.2 (Fin.castSucc_lt_castSucc_iff.mp hab)
  refine ⟨⟨f, hf⟩, ?_, ?_⟩
  · ext i
    simp [IncTuple.left, f]
  · ext i
    refine Fin.lastCases ?_ ?_ i
    · change f (Fin.last j).succ = q₂.last
      rw [Fin.succ_last]
      simp [f]
    · intro i'
      change f i'.castSucc.succ = q₂.1 i'.castSucc
      have hidx : i'.castSucc.succ = i'.succ.castSucc := Fin.ext (by simp)
      rw [hidx]
      simp only [f, Fin.lastCases_castSucc]
      have := congrArg (fun t => t.1 i') h.1
      simpa [IncTuple.right, IncTuple.left] using this

/-- The undirected shift graph on `(j + 1)`-tuples of `L`. -/
def shiftGraph (L : Type*) [LinearOrder L] (j : ℕ) : SimpleGraph (IncTuple L (j + 1)) where
  Adj x y := shiftDir x y ∨ shiftDir y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact lt_irrefl _ h.2⟩

/- Part 2: `shiftGraph (PowTower (j + 1)) j` has uncountable chromatic number -/

def PowTower : ℕ → Type u
  | 0 => ULift.{u} ℕ
  | m + 1 => Set (PowTower m)

/-- A proper coloring of `shiftGraph L (j + 1)` with `α` induces one of `shiftGraph L j`
with `Set α`. -/
lemma shiftGraph_coloring_step {L : Type*} [LinearOrder L] {j : ℕ} {α : Type*}
    (c : (shiftGraph L (j + 1)).Coloring α) :
    Nonempty ((shiftGraph L j).Coloring (Set α)) := by
  let col : IncTuple L (j + 1) → Set α :=
    fun q => {a : α | ∃ x : IncTuple L (j + 2), x.right = q ∧ c x = a}
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro q₁ q₂ hadj hEq
  have haux : ∀ u v : IncTuple L (j + 1), shiftDir u v → col u = col v → False := by
    intro u v huv heq
    obtain ⟨y, hyl, hyr⟩ := shiftDir_glue huv
    have hmem : c y ∈ col u := by
      rw [heq]
      exact ⟨y, hyr, rfl⟩
    obtain ⟨x, hxr, hcx⟩ := hmem
    have hxy : shiftDir x y := shiftDir_of_right_eq_left (hxr.trans hyl.symm)
    have hadj_xy : (shiftGraph L (j + 1)).Adj x y := Or.inl hxy
    exact c.valid hadj_xy hcx
  rcases hadj with h | h
  · exact haux q₁ q₂ h hEq
  · exact haux q₂ q₁ h hEq.symm

lemma shiftGraph_coloring_iter {L : Type*} [LinearOrder L] :
    ∀ (d r : ℕ), Nonempty ((shiftGraph L d).Coloring (PowTower.{u} r)) →
      Nonempty ((shiftGraph L 0).Coloring (PowTower.{u} (r + d)))
  | 0, _, h => h
  | d + 1, r, ⟨c⟩ => by
    obtain ⟨c'⟩ := shiftGraph_coloring_step c
    have h1 := shiftGraph_coloring_iter d (r + 1) ⟨c'⟩
    have heq : r + 1 + d = r + (d + 1) := by omega
    exact heq ▸ h1

/-- Construct a `LinearOrder` from `WellOrderingRel` on any type. -/
@[instance_reducible]
noncomputable def wellOrderLinearOrder (α : Type*) : LinearOrder α :=
  letI : LT α := ⟨WellOrderingRel⟩
  letI : LE α := ⟨fun a b => WellOrderingRel a b ∨ a = b⟩
  have htrich : ∀ a b : α, WellOrderingRel a b ∨ a = b ∨ WellOrderingRel b a :=
    fun a b => trichotomous (r := WellOrderingRel) a b
  have hirrefl : ∀ a : α, ¬ WellOrderingRel a a :=
    fun a => irrefl (r := WellOrderingRel) a
  have htrans : ∀ a b c : α, WellOrderingRel a b → WellOrderingRel b c → WellOrderingRel a c :=
    fun _ _ _ => _root_.trans (r := WellOrderingRel)
  { le := (· ≤ ·)
    lt := (· < ·)
    le_refl := fun _ => Or.inr rfl
    le_trans := fun a b c hab hbc => by
      rcases hab with hab | rfl
      · rcases hbc with hbc | rfl
        · exact Or.inl (htrans a b c hab hbc)
        · exact Or.inl hab
      · exact hbc
    lt_iff_le_not_ge := fun a b => by
      constructor
      · intro h
        refine ⟨Or.inl h, ?_⟩
        rintro (hba | rfl)
        · exact hirrefl a (htrans a b a h hba)
        · exact hirrefl _ h
      · rintro ⟨hab | rfl, hnot⟩
        · exact hab
        · exact absurd (Or.inr rfl) hnot
    le_antisymm := fun a b hab hba => by
      rcases hab with hab | rfl
      · rcases hba with hba | rfl
        · exact absurd (htrans a b a hab hba) (hirrefl a)
        · rfl
      · rfl
    le_total := fun a b => by
      rcases htrich a b with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl h)
    toDecidableLE := Classical.decRel _ }

lemma wellOrderLinearOrder_wf (α : Type*) :
    @WellFounded α (wellOrderLinearOrder α).lt :=
  (WellOrderingRel.isWellOrder (α := α)).wf

/-- `shiftGraph` on `PowTower (j + 1)` has no countable coloring. -/
lemma shiftGraph_no_nat_coloring (j : ℕ) :
    let _ : LinearOrder (PowTower.{u} (j + 1)) := wellOrderLinearOrder (PowTower.{u} (j + 1))
    IsEmpty ((shiftGraph (PowTower.{u} (j + 1)) j).Coloring ℕ) := by
  let _ : LinearOrder (PowTower.{u} (j + 1)) := wellOrderLinearOrder (PowTower.{u} (j + 1))
  refine ⟨fun c => ?_⟩
  have cup := SimpleGraph.Coloring.mk (fun x => ULift.up.{u} (c x))
    (fun hadj heq => c.valid hadj (congrArg ULift.down heq))
  obtain ⟨c0⟩ := shiftGraph_coloring_iter j 0 ⟨cup⟩
  simp only [zero_add] at c0
  -- Any coloring of `shiftGraph L 0` gives an injection `L → PowTower j`, contradicting Cantor.
  let mk1 : PowTower.{u} (j + 1) → IncTuple (PowTower.{u} (j + 1)) 1 :=
    fun s => ⟨fun _ => s, fun a b hab => absurd hab (by omega)⟩
  let f : PowTower.{u} (j + 1) → PowTower j := fun s => c0 (mk1 s)
  have hf_inj : Function.Injective f := by
    intro s t hst
    by_contra hne
    have hadj : (shiftGraph (PowTower.{u} (j + 1)) 0).Adj (mk1 s) (mk1 t) := by
      rcases lt_trichotomy s t with hlt | heq | hgt
      · exact Or.inl ⟨Subsingleton.elim _ _, hlt⟩
      · exact absurd heq hne
      · exact Or.inr ⟨Subsingleton.elim _ _, hgt⟩
    exact c0.valid hadj hst
  let D : Set (PowTower j) := { x : PowTower j | ∃ s : Set (PowTower j), f s = x ∧ x ∉ s }
  by_cases hD : f D ∈ D
  · have hD' := hD
    obtain ⟨s, hfs, hnot⟩ := hD'
    have hsD : s = D := hf_inj hfs
    exact hnot (hsD ▸ hD)
  · exact hD ⟨D, rfl, hD⟩

/- Part 3: Tree-of-colorings graph `G` with `χ(G) = ℵ_ 1` and `G ↪ shiftGraph L̃ j` -/

section TreeShift

variable (I : Type u) [LinearOrder I] (j : ℕ)

/-- History of an `ℕ`-coloring on all `(j + 1)`-tuples with last coordinate `< α`. -/
abbrev Hist (α : I) : Type u :=
  { w : IncTuple I (j + 1) // w.last < α } → ℕ

/-- Vertices of the tree-of-colorings graph. -/
abbrev TreeVert : Type u :=
  Σ y : IncTuple I (j + 1), Hist I j y.last

def restrictHist {α β : I} (τ : Hist I j β) (h : α < β) : Hist I j α :=
  fun w => τ ⟨w.1, lt_trans w.2 h⟩

def treeDir (u v : TreeVert I j) : Prop :=
  ∃ m : ℕ, ∃ h : ∃ x : IncTuple I (j + 1), ∃ hxy : shiftDir x v.1, v.2 ⟨x, hxy.2⟩ = m,
    u = ⟨Classical.choose h, restrictHist I j v.2 (Classical.choose_spec h).1.2⟩

lemma treeDir_shiftDir {u v : TreeVert I j} (h : treeDir I j u v) : shiftDir u.1 v.1 := by
  rcases h with ⟨_, hex, rfl⟩
  exact (Classical.choose_spec hex).1

lemma treeDir_last_lt {u v : TreeVert I j} (h : treeDir I j u v) : u.1.last < v.1.last :=
  (treeDir_shiftDir I j h).2

def treeShiftGraph : SimpleGraph (TreeVert I j) where
  Adj u v := treeDir I j u v ∨ treeDir I j v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact lt_irrefl _ (treeDir_last_lt I j h)⟩

lemma treeDir_countable (v : TreeVert I j) : { u : TreeVert I j | treeDir I j u v }.Countable := by
  let f : ℕ → TreeVert I j := fun m =>
    if h : ∃ x : IncTuple I (j + 1), ∃ hxy : shiftDir x v.1, v.2 ⟨x, hxy.2⟩ = m then
      ⟨Classical.choose h, restrictHist I j v.2 (Classical.choose_spec h).1.2⟩
    else v
  have hsub : { u : TreeVert I j | treeDir I j u v } ⊆ Set.range f := by
    rintro u ⟨m, hex, rfl⟩
    exact ⟨m, by simp only [f, hex, ↓reduceDIte]⟩
  exact (Set.countable_range f).mono hsub

lemma exists_notMem_of_countable {α : Type*} [Uncountable α] {s : Set α} (hs : s.Countable) :
    ∃ x : α, x ∉ s := by
  by_contra h
  push Not at h
  have huniv : s = Set.univ := Set.eq_univ_iff_forall.mpr h
  have hc : Countable α := Set.countable_univ_iff.mp (huniv ▸ hs)
  exact not_countable hc

/-- If `I` is well-ordered, `treeShiftGraph I j` has chromatic cardinal `≤ ℵ_ 1`. -/
lemma treeShiftGraph_chromaticCardinal_le (hwf : WellFounded ((· < ·) : I → I → Prop)) :
    (treeShiftGraph I j).chromaticCardinal ≤ ℵ_ 1 := by
  let Ω₁ : Type u := (ℵ_ 1).out
  have hcard : Cardinal.mk Ω₁ = ℵ_ 1 := Cardinal.mk_out (ℵ_ 1)
  have hunc : Uncountable Ω₁ := by
    rw [← Cardinal.aleph0_lt_mk_iff, hcard]
    exact Cardinal.aleph0_lt_aleph_one
  have hwfV : WellFounded (InvImage (· < ·) (fun v : TreeVert I j => v.1.last)) :=
    InvImage.wf _ hwf
  -- Define coloring greedily by well-founded recursion on `v.1.last`.
  let col : TreeVert I j → Ω₁ :=
    hwfV.fix fun v rec =>
      let forb : Set Ω₁ :=
        { c | ∃ u : TreeVert I j, ∃ huv : treeDir I j u v, rec u (treeDir_last_lt I j huv) = c }
      have hforb : forb.Countable := by
        have hsub : forb ⊆ Set.range (fun u : { u : TreeVert I j // treeDir I j u v } =>
            rec u.1 (treeDir_last_lt I j u.2)) := by
          rintro c ⟨u, huv, rfl⟩
          exact ⟨⟨u, huv⟩, rfl⟩
        have : Countable { u : TreeVert I j // treeDir I j u v } :=
          (treeDir_countable I j v).to_subtype
        exact (Set.countable_range _).mono hsub
      Classical.choose (exists_notMem_of_countable hforb)
  have hcol_ne : ∀ {u v : TreeVert I j}, treeDir I j u v → col u ≠ col v := by
    intro u v huv
    have hforb_c : ({ c : Ω₁ | ∃ u' : TreeVert I j, ∃ _ : treeDir I j u' v,
        col u' = c }).Countable := by
      have : Countable { u' : TreeVert I j // treeDir I j u' v } :=
        (treeDir_countable I j v).to_subtype
      refine (Set.countable_range (fun u' : { u' : TreeVert I j // treeDir I j u' v } =>
        col u'.1)).mono ?_
      rintro c ⟨u', huv', rfl⟩
      exact ⟨⟨u', huv'⟩, rfl⟩
    have hfix : col v = Classical.choose (exists_notMem_of_countable hforb_c) := by
      simpa only [col] using hwfV.fix_eq _ v
    have hnot : col v ∉ { c : Ω₁ | ∃ u' : TreeVert I j, ∃ _ : treeDir I j u' v, col u' = c } := by
      rw [hfix]
      exact Classical.choose_spec (exists_notMem_of_countable hforb_c)
    intro heq
    exact hnot ⟨u, huv, heq⟩
  have hC : (treeShiftGraph I j).Coloring Ω₁ :=
    SimpleGraph.Coloring.mk col fun {u v} hadj => by
      rcases hadj with h | h
      · exact hcol_ne h
      · exact (hcol_ne h).symm
  exact csInf_le (OrderBot.bddBelow _) ⟨Ω₁, hcard, ⟨hC⟩⟩

/-- If `shiftGraph I j` has no `ℕ`-coloring and `I` is well-ordered,
then `treeShiftGraph I j` has no `ℕ`-coloring either. -/
lemma treeShiftGraph_no_nat_coloring (hwf : WellFounded ((· < ·) : I → I → Prop))
    (hno : IsEmpty ((shiftGraph I j).Coloring ℕ)) :
    IsEmpty ((treeShiftGraph I j).Coloring ℕ) := by
  refine ⟨fun c => ?_⟩
  have hwfT : WellFounded (InvImage (· < ·) (IncTuple.last (L := I) (j := j))) :=
    InvImage.wf _ hwf
  let ρ : IncTuple I (j + 1) → ℕ :=
    hwfT.fix fun y rec => c ⟨y, fun w => rec w.1 w.2⟩
  have hρ : ∀ y : IncTuple I (j + 1), ρ y = c ⟨y, fun w => ρ w.1⟩ := fun y => by
    simpa only [ρ] using hwfT.fix_eq _ y
  -- Since `shiftGraph I j` has no `ℕ`-coloring, `ρ` has a monochromatic edge.
  have hnot_proper : ¬ ∀ {x y : IncTuple I (j + 1)}, (shiftGraph I j).Adj x y → ρ x ≠ ρ y := by
    intro hvalid
    exact hno.false (SimpleGraph.Coloring.mk ρ hvalid)
  push Not at hnot_proper
  obtain ⟨x₀, y₀, hadj, hρeq⟩ := hnot_proper
  have hdir_contra : ∀ u₀ v₀ : IncTuple I (j + 1), shiftDir u₀ v₀ → ρ u₀ = ρ v₀ → False := by
    intro u₀ v₀ huv hEq
    let v : TreeVert I j := ⟨v₀, fun w => ρ w.1⟩
    let m : ℕ := ρ v₀
    have hex : ∃ x : IncTuple I (j + 1), ∃ hxy : shiftDir x v.1, v.2 ⟨x, hxy.2⟩ = m :=
      ⟨u₀, huv, hEq⟩
    let x : IncTuple I (j + 1) := Classical.choose hex
    have hx := Classical.choose_spec hex
    let u : TreeVert I j := ⟨x, fun w => ρ w.1⟩
    have htd : treeDir I j u v := ⟨m, hex, rfl⟩
    have hcu : c u = m := by
      rw [← hρ x]
      exact hx.2
    have hcv : c v = m := (hρ v₀).symm
    have hadj_uv : (treeShiftGraph I j).Adj u v := Or.inl htd
    exact c.valid hadj_uv (hcu.trans hcv.symm)
  rcases hadj with h | h
  · exact hdir_contra x₀ y₀ h hρeq
  · exact hdir_contra y₀ x₀ h hρeq.symm

lemma treeShiftGraph_chromaticCardinal_eq (hwf : WellFounded ((· < ·) : I → I → Prop))
    (hno : IsEmpty ((shiftGraph I j).Coloring ℕ)) :
    (treeShiftGraph I j).chromaticCardinal = ℵ_ 1 := by
  apply le_antisymm (treeShiftGraph_chromaticCardinal_le I j hwf)
  have hself : (treeShiftGraph I j).Coloring (TreeVert I j) :=
    SimpleGraph.Coloring.mk id (fun hadj => (treeShiftGraph I j).ne_of_adj hadj)
  have hne : {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ),
      Nonempty ((treeShiftGraph I j).Coloring C)}.Nonempty :=
    ⟨Cardinal.mk (TreeVert I j), TreeVert I j, rfl, ⟨hself⟩⟩
  refine le_csInf hne ?_
  rintro κ ⟨C, rfl, ⟨col⟩⟩
  have haleph1 : (ℵ_ 1 : Cardinal) = Order.succ ℵ₀ := by
    rw [← Cardinal.aleph_zero, Cardinal.succ_aleph]
    simp
  rw [haleph1, Order.succ_le_iff]
  by_contra hle
  rw [not_lt] at hle
  have : Countable C := Cardinal.mk_le_aleph0_iff.mp hle
  obtain ⟨f, hf_inj⟩ := exists_injective_nat C
  have hnat : (treeShiftGraph I j).Coloring ℕ :=
    SimpleGraph.Coloring.mk (fun v => f (col v)) fun hadj heq =>
      col.valid hadj (hf_inj heq)
  exact (treeShiftGraph_no_nat_coloring I j hwf hno).false hnat

/-- Enriched linear order `L̃ = Σ α : I, Hist I j α` into whose shift graph `treeShiftGraph I j`
embeds injectively. -/
abbrev EnrichedL : Type u := Σ α : I, Hist I j α

@[instance_reducible]
noncomputable instance enrichedLinearOrder : LinearOrder (EnrichedL I j) :=
  let ltRel : EnrichedL I j → EnrichedL I j → Prop := fun a b =>
    a.1 < b.1 ∨ ∃ h : a.1 = b.1, WellOrderingRel (h ▸ a.2) b.2
  have hlt_irrefl : ∀ a : EnrichedL I j, ¬ ltRel a a := by
    rintro ⟨a₁, a₂⟩ (h1 | ⟨_, h2⟩)
    · exact lt_irrefl _ h1
    · exact irrefl (r := WellOrderingRel) a₂ h2
  have hlt_trans : ∀ a b c : EnrichedL I j, ltRel a b → ltRel b c → ltRel a c := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ hab hbc
    rcases hab with h1 | ⟨h1, h2⟩
    · rcases hbc with h3 | ⟨h3, h4⟩
      · exact Or.inl (lt_trans h1 h3)
      · dsimp only at h3; clear h4; subst h3; exact Or.inl h1
    · dsimp only at h1; cases h1
      rcases hbc with h3 | ⟨h3, h4⟩
      · exact Or.inl h3
      · dsimp only at h3; cases h3; exact Or.inr ⟨rfl, _root_.trans (r := WellOrderingRel) h2 h4⟩
  { le := fun a b => ltRel a b ∨ a = b
    lt := ltRel
    le_refl := fun _ => Or.inr rfl
    le_trans := fun a b c hab hbc => by
      rcases hab with hab | rfl
      · rcases hbc with hbc | rfl
        · exact Or.inl (hlt_trans a b c hab hbc)
        · exact Or.inl hab
      · exact hbc
    lt_iff_le_not_ge := fun a b => by
      constructor
      · intro h
        refine ⟨Or.inl h, ?_⟩
        rintro (hba | rfl)
        · exact hlt_irrefl a (hlt_trans a b a h hba)
        · exact hlt_irrefl _ h
      · rintro ⟨h | rfl, hnot⟩
        · exact h
        · exact absurd (Or.inr rfl) hnot
    le_antisymm := fun a b hab hba => by
      rcases hab with hab | rfl
      · rcases hba with hba | rfl
        · exact absurd (hlt_trans a b a hab hba) (hlt_irrefl a)
        · rfl
      · rfl
    le_total := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      rcases lt_trichotomy a₁ b₁ with h | rfl | h
      · exact Or.inl (Or.inl (Or.inl h))
      · rcases trichotomous (r := WellOrderingRel) a₂ b₂ with h2 | rfl | h2
        · exact Or.inl (Or.inl (Or.inr ⟨rfl, h2⟩))
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, h2⟩))
      · exact Or.inr (Or.inl (Or.inl h))
    toDecidableLE := Classical.decRel _ }

/-- Embed each vertex `⟨y, τ⟩` of `treeShiftGraph I j` into `IncTuple (EnrichedL I j) (j + 1)`. -/
def embedVert (v : TreeVert I j) : IncTuple (EnrichedL I j) (j + 1) :=
  ⟨fun i => ⟨v.1.1 i, fun w => v.2 ⟨w.1, lt_of_lt_of_le w.2 (v.1.2.monotone (Fin.le_last i))⟩⟩,
   fun _ _ hab => Or.inl (v.1.2 hab)⟩

lemma embedVert_injective : Function.Injective (embedVert I j) := by
  intro u v huv
  have h1 : u.1 = v.1 := by
    ext i
    have hi := congrArg (fun t => (t.1 i).1) huv
    simpa [embedVert] using hi
  rcases u with ⟨yu, τu⟩
  rcases v with ⟨yv, τv⟩
  dsimp only at h1
  subst h1
  have hlast := congrArg (fun t => t.1 (Fin.last j)) huv
  simp only [embedVert, IncTuple.last] at hlast
  have h2 : τu = τv := by
    have hEq := eq_of_heq (Sigma.mk.inj_iff.mp hlast).2
    funext w
    exact congrFun hEq w
  subst h2
  rfl

lemma hist_restrict_heq {α β γ : I} (τ : Hist I j γ) (hαβ : α = β)
    (hα : ∀ w : {w : IncTuple I (j + 1) // w.last < α}, w.1.last < γ)
    (hβ : ∀ w : {w : IncTuple I (j + 1) // w.last < β}, w.1.last < γ) :
    (fun w : {w : IncTuple I (j + 1) // w.last < α} => τ ⟨w.1, hα w⟩) ≍
    (fun w : {w : IncTuple I (j + 1) // w.last < β} => τ ⟨w.1, hβ w⟩) := by
  subst hαβ
  rfl

lemma embedVert_preserves_dir {u v : TreeVert I j} (h : treeDir I j u v) :
    shiftDir (embedVert I j u) (embedVert I j v) := by
  rcases h with ⟨m, hex, rfl⟩
  have hxy : shiftDir (Classical.choose hex) v.1 := (Classical.choose_spec hex).1
  refine ⟨?_, Or.inl hxy.2⟩
  ext i
  · have hi := congrArg (fun t => t.1 i) hxy.1
    simpa [embedVert, IncTuple.right, IncTuple.left] using hi
  · have hi : (Classical.choose hex).1 i.succ = v.1.1 i.castSucc :=
      congrArg (fun t => t.1 i) hxy.1
    dsimp [embedVert, IncTuple.right, IncTuple.left, restrictHist]
    exact hist_restrict_heq I j v.2 hi _ _

end TreeShift

/- Part 4: Weighted inductive 2-coloring bound for `shiftGraph L j` -/

section ShiftBound

variable {L : Type*} [LinearOrder L]

noncomputable def monoCost {j : ℕ} (H : Finset (IncTuple L (j + 1)))
    (a b : IncTuple L (j + 1) → ℝ) (χ : IncTuple L (j + 1) → Bool) : ℝ :=
  ∑ x ∈ H, ∑ y ∈ H, if shiftDir x y ∧ χ x = χ y then min (a x) (b y) else 0

lemma min_le_sqrt_mul_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y ≤ Real.sqrt x * Real.sqrt y := by
  rw [← Real.sqrt_mul hx]
  have h1 : (min x y) ^ 2 ≤ x * y := by
    rw [sq]
    exact mul_le_mul (min_le_left x y) (min_le_right x y) (le_min hx hy) hx
  calc min x y = Real.sqrt ((min x y) ^ 2) := (Real.sqrt_sq (le_min hx hy)).symm
    _ ≤ Real.sqrt (x * y) := Real.sqrt_le_sqrt h1

lemma sum_sqrt_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (N : ℝ)
    (ha0 : ∀ x ∈ s, 0 ≤ a x) (haN : ∑ x ∈ s, a x ≤ N) :
    ∑ x ∈ s, Real.sqrt (a x) ≤ Real.sqrt ((s.card : ℝ) * N) := by
  have hnonneg : 0 ≤ ∑ x ∈ s, Real.sqrt (a x) :=
    Finset.sum_nonneg fun x _ => Real.sqrt_nonneg _
  have hsq : (∑ x ∈ s, Real.sqrt (a x)) ^ 2 ≤ (s.card : ℝ) * N := by
    calc (∑ x ∈ s, Real.sqrt (a x)) ^ 2
        ≤ (s.card : ℝ) * ∑ x ∈ s, (Real.sqrt (a x)) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (s.card : ℝ) * ∑ x ∈ s, a x := by
          congr 1
          exact Finset.sum_congr rfl fun x hx => Real.sq_sqrt (ha0 x hx)
      _ ≤ (s.card : ℝ) * N :=
          mul_le_mul_of_nonneg_left haN (Nat.cast_nonneg _)
  calc ∑ x ∈ s, Real.sqrt (a x)
      = Real.sqrt ((∑ x ∈ s, Real.sqrt (a x)) ^ 2) := (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt ((s.card : ℝ) * N) := Real.sqrt_le_sqrt hsq

/-- Lift a bounded-cost coloring of the heavy overlap set. -/
theorem exists_coloring_monoCost_step (j : ℕ) (H : Finset (IncTuple L (j + 2)))
    (a b : IncTuple L (j + 2) → ℝ) (N T B : ℝ)
    (ha0 : ∀ x ∈ H, 0 ≤ a x) (hb0 : ∀ x ∈ H, 0 ≤ b x)
    (haN : ∑ x ∈ H, a x ≤ N) (hbN : ∑ x ∈ H, b x ≤ N)
    (hT : 0 ≤ T)
    (hcolor : ∀ (K : Finset (IncTuple L (j + 1))) (a' b' : IncTuple L (j + 1) → ℝ),
      (∀ x ∈ K, 0 ≤ a' x) → (∀ x ∈ K, 0 ≤ b' x) →
      (∑ x ∈ K, a' x ≤ N) → (∑ x ∈ K, b' x ≤ N) →
      (K.card : ℝ) * T ≤ (H.card : ℝ) →
      (H.Nonempty → K.card < H.card) →
      ∃ χ : IncTuple L (j + 1) → Bool, monoCost K a' b' χ ≤ B) :
    ∃ χ : IncTuple L (j + 2) → Bool, monoCost H a b χ ≤ 2 * T * N + B := by
  let Q : Finset (IncTuple L (j + 1)) := H.image IncTuple.right ∪ H.image IncTuple.left
  let Lset : IncTuple L (j + 1) → Finset (IncTuple L (j + 2)) :=
    fun q => H.filter (fun x => x.right = q)
  let Rset : IncTuple L (j + 1) → Finset (IncTuple L (j + 2)) :=
    fun q => H.filter (fun y => y.left = q)
  let a' : IncTuple L (j + 1) → ℝ := fun q => ∑ x ∈ Lset q, a x
  let b' : IncTuple L (j + 1) → ℝ := fun q => ∑ y ∈ Rset q, b y
  let H' : Finset (IncTuple L (j + 1)) :=
    Q.filter (fun q => T < ((Lset q).card : ℝ) ∧ T < ((Rset q).card : ℝ))
  have ha'0 : ∀ q, 0 ≤ a' q := fun q =>
    Finset.sum_nonneg fun x hx => ha0 x (Finset.mem_filter.mp hx).1
  have hb'0 : ∀ q, 0 ≤ b' q := fun q =>
    Finset.sum_nonneg fun y hy => hb0 y (Finset.mem_filter.mp hy).1
  have hsum_a'Q : ∑ q ∈ Q, a' q = ∑ x ∈ H, a x := by
    exact Finset.sum_fiberwise_of_maps_to (g := IncTuple.right)
      (fun x hx => Finset.mem_union_left _ (Finset.mem_image_of_mem IncTuple.right hx)) a
  have hsum_b'Q : ∑ q ∈ Q, b' q = ∑ y ∈ H, b y := by
    exact Finset.sum_fiberwise_of_maps_to (g := IncTuple.left)
      (fun y hy => Finset.mem_union_right _ (Finset.mem_image_of_mem IncTuple.left hy)) b
  have ha'N : ∑ q ∈ H', a' q ≤ N := by
    calc ∑ q ∈ H', a' q ≤ ∑ q ∈ Q, a' q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun q _ _ => ha'0 q)
      _ = ∑ x ∈ H, a x := hsum_a'Q
      _ ≤ N := haN
  have hb'N : ∑ q ∈ H', b' q ≤ N := by
    calc ∑ q ∈ H', b' q ≤ ∑ q ∈ Q, b' q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun q _ _ => hb'0 q)
      _ = ∑ y ∈ H, b y := hsum_b'Q
      _ ≤ N := hbN
  -- Size bound: `H'.card * T ≤ H.card`
  have hH'_card : (H'.card : ℝ) * T ≤ (H.card : ℝ) := by
    have hcard_eq : (∑ q ∈ Q, ((Lset q).card : ℝ)) = (H.card : ℝ) := by
      have := Finset.sum_fiberwise_of_maps_to (s := H) (t := Q) (g := IncTuple.right)
        (fun x hx => Finset.mem_union_left _ (Finset.mem_image_of_mem IncTuple.right hx))
        (fun _ : IncTuple L (j + 2) => (1 : ℝ))
      simpa [Lset] using this
    calc (H'.card : ℝ) * T = ∑ _q ∈ H', T := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ H', ((Lset q).card : ℝ) :=
          Finset.sum_le_sum fun q hq => le_of_lt (Finset.mem_filter.mp hq).2.1
      _ ≤ ∑ q ∈ Q, ((Lset q).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
      _ = (H.card : ℝ) := hcard_eq
  have hcard_strict (hH : H.Nonempty) : H'.card < H.card := by
    obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image H IncTuple.last hH
    have hxright : x.right ∈ H.image IncTuple.right := Finset.mem_image_of_mem _ hx
    have hnot : x.right ∉ H' := by
      intro h
      have hR : 0 < (Rset x.right).card := by
        exact_mod_cast hT.trans_lt (Finset.mem_filter.mp h).2.2
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hR
      have hy' := Finset.mem_filter.mp hy
      exact (not_lt_of_ge (hxmax y hy'.1)) (shiftDir_of_right_eq_left hy'.2.symm).2
    have hsub : H' ⊆ H.image IncTuple.right := by
      intro q hq
      have haf := (Finset.mem_filter.mp hq).2.1
      have hL : 0 < (Lset q).card := by
        exact_mod_cast hT.trans_lt haf
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hL
      obtain ⟨hyH, rfl⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_image_of_mem _ hyH
    exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq => hnot (heq ▸ hxright)⟩)).trans_le Finset.card_image_le
  obtain ⟨χ', hχ'⟩ := hcolor H' a' b'
    (fun q _ => ha'0 q) (fun q _ => hb'0 q) ha'N hb'N hH'_card hcard_strict
  -- Lift `χ'` to `χ : IncTuple L (j + 2) → Bool`
  let χ : IncTuple L (j + 2) → Bool := fun z =>
    if z.left ∈ H' then
      if z.right ∈ H' then
        if χ' z.left ≠ χ' z.right then χ' z.left
        else if a' z.left ≤ b' z.right then !(χ' z.right)
        else χ' z.left
      else χ' z.left
    else if z.right ∈ H' then !(χ' z.right)
    else false
  refine ⟨χ, ?_⟩
  -- Define the two disjoint conflict sets
  let CaseA : Finset (IncTuple L (j + 2)) :=
    H.filter (fun z => z.left ∈ H' ∧ z.right ∈ H' ∧ χ' z.left = χ' z.right ∧ a' z.left ≤ b' z.right)
  let CaseB : Finset (IncTuple L (j + 2)) :=
    H.filter (fun z => z.left ∈ H' ∧ z.right ∈ H' ∧ χ' z.left = χ' z.right ∧ b' z.right < a' z.left)
  -- Key property of `χ`: if `x → y` has `q = x.right = y.left ∈ H'` and `χ x = χ y`,
  -- then `x ∈ CaseB` or `y ∈ CaseA`.
  have hconflict : ∀ x ∈ H, ∀ y ∈ H, x.right = y.left → x.right ∈ H' → χ x = χ y →
      x ∈ CaseB ∨ y ∈ CaseA := by
    intro x hx y hy hxy hq hcol
    by_contra hneither
    push Not at hneither
    have hx_eq : χ x = !(χ' x.right) := by
      dsimp only [χ]
      by_cases hxl : x.left ∈ H'
      · simp only [hxl, hq, ↓reduceIte]
        by_cases hne : χ' x.left ≠ χ' x.right
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]
          cases hc1 : χ' x.left <;> cases hc2 : χ' x.right <;> simp_all
        · push Not at hne
          simp only [hne, ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases hab : a' x.left ≤ b' x.right
          · simp only [hab, ↓reduceIte]
          · exfalso
            exact hneither.1 (Finset.mem_filter.mpr ⟨hx, hxl, hq, hne, lt_of_not_ge hab⟩)
      · simp only [hxl, hq, ↓reduceIte]
    have hy_eq : χ y = χ' y.left := by
      dsimp only [χ]
      have hyl : y.left ∈ H' := hxy ▸ hq
      simp only [hyl, ↓reduceIte]
      by_cases hyr : y.right ∈ H'
      · simp only [hyr, ↓reduceIte]
        by_cases hne : χ' y.left ≠ χ' y.right
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]
        · push Not at hne
          simp only [hne, ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases hab : a' y.left ≤ b' y.right
          · exfalso
            exact hneither.2 (Finset.mem_filter.mpr ⟨hy, hyl, hyr, hne, hab⟩)
          · simp only [hab, ↓reduceIte]
      · simp only [hyr, ↓reduceIte]
    rw [hx_eq, hy_eq, hxy] at hcol
    cases hc : χ' y.left <;> simp [hc] at hcol
  -- Re-index `monoCost H a b χ` by `q = x.right = y.left ∈ Q`
  have hdecomp : monoCost H a b χ =
      ∑ q ∈ Q, ∑ x ∈ Lset q, ∑ y ∈ Rset q,
        if χ x = χ y then min (a x) (b y) else 0 := by
    unfold monoCost
    rw [← Finset.sum_fiberwise_of_maps_to (g := IncTuple.right)
      (fun x hx => Finset.mem_union_left _ (Finset.mem_image_of_mem IncTuple.right hx))
      (fun x => ∑ y ∈ H, if shiftDir x y ∧ χ x = χ y then min (a x) (b y) else 0)]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x hx => ?_
    have hxr : x.right = q := (Finset.mem_filter.mp hx).2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hyl : y.left = q
    · have hdir : shiftDir x y := shiftDir_of_right_eq_left (hxr.trans hyl.symm)
      simp [hyl, hdir]
    · have hndir : ¬ shiftDir x y := fun h => hyl (h.1.symm.trans hxr)
      simp [hyl, hndir]
  -- Split `Q` into `Q \ H'` (light) and `H'` (heavy)
  have hsplitQ : monoCost H a b χ =
      (∑ q ∈ Q \ H', ∑ x ∈ Lset q, ∑ y ∈ Rset q, if χ x = χ y then min (a x) (b y) else 0) +
      (∑ q ∈ H', ∑ x ∈ Lset q, ∑ y ∈ Rset q, if χ x = χ y then min (a x) (b y) else 0) := by
    have hsubH' : H' ⊆ Q := Finset.filter_subset _ Q
    rw [hdecomp, ← Finset.sum_sdiff hsubH']
  -- Bound light terms by `2 * T * N`
  have hlight :
      (∑ q ∈ Q \ H', ∑ x ∈ Lset q, ∑ y ∈ Rset q, if χ x = χ y then min (a x) (b y) else 0)
      ≤ 2 * T * N := by
    have hq_bound : ∀ q ∈ Q \ H',
        (∑ x ∈ Lset q, ∑ y ∈ Rset q, if χ x = χ y then min (a x) (b y) else 0)
        ≤ T * a' q + T * b' q := by
      intro q hq
      have hqQ : q ∈ Q := (Finset.mem_sdiff.mp hq).1
      have hnotH' : q ∉ H' := (Finset.mem_sdiff.mp hq).2
      have hcases : ((Lset q).card : ℝ) ≤ T ∨ ((Rset q).card : ℝ) ≤ T := by
        by_contra hboth
        push Not at hboth
        exact hnotH' (Finset.mem_filter.mpr ⟨hqQ, hboth.1, hboth.2⟩)
      rcases hcases with hL | hR
      · have h1 : (∑ x ∈ Lset q, ∑ y ∈ Rset q, if χ x = χ y then min (a x) (b y) else 0)
            ≤ ∑ x ∈ Lset q, ∑ y ∈ Rset q, b y := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy => ?_
          split_ifs
          · exact min_le_right _ _
          · exact hb0 y (Finset.mem_filter.mp hy).1
        have h2 : (∑ _x ∈ Lset q, ∑ y ∈ Rset q, b y) = ((Lset q).card : ℝ) * b' q := by
          simp [b', Finset.sum_const, nsmul_eq_mul]
        calc (∑ x ∈ Lset q, ∑ y ∈ Rset q, if χ x = χ y then min (a x) (b y) else 0)
            ≤ ((Lset q).card : ℝ) * b' q := h2 ▸ h1
          _ ≤ T * b' q := mul_le_mul_of_nonneg_right hL (hb'0 q)
          _ ≤ T * a' q + T * b' q := le_add_of_nonneg_left (mul_nonneg hT (ha'0 q))
      · have h1 : (∑ x ∈ Lset q, ∑ y ∈ Rset q, if χ x = χ y then min (a x) (b y) else 0)
            ≤ ∑ x ∈ Lset q, ∑ _y ∈ Rset q, a x := by
          refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun _ _ => ?_
          split_ifs
          · exact min_le_left _ _
          · exact ha0 x (Finset.mem_filter.mp hx).1
        have h2 : (∑ x ∈ Lset q, ∑ _y ∈ Rset q, a x) = ((Rset q).card : ℝ) * a' q := by
          simp [a', Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        calc (∑ x ∈ Lset q, ∑ y ∈ Rset q, if χ x = χ y then min (a x) (b y) else 0)
            ≤ ((Rset q).card : ℝ) * a' q := h2 ▸ h1
          _ ≤ T * a' q := mul_le_mul_of_nonneg_right hR (ha'0 q)
          _ ≤ T * a' q + T * b' q := le_add_of_nonneg_right (mul_nonneg hT (hb'0 q))
    calc (∑ q ∈ Q \ H', ∑ x ∈ Lset q, ∑ y ∈ Rset q,
            if χ x = χ y then min (a x) (b y) else 0)
        ≤ ∑ q ∈ Q \ H', (T * a' q + T * b' q) := Finset.sum_le_sum hq_bound
      _ ≤ ∑ q ∈ Q, (T * a' q + T * b' q) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun q _ _ =>
            add_nonneg (mul_nonneg hT (ha'0 q)) (mul_nonneg hT (hb'0 q))
      _ = T * (∑ q ∈ Q, a' q) + T * (∑ q ∈ Q, b' q) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = T * (∑ x ∈ H, a x) + T * (∑ y ∈ H, b y) := by rw [hsum_a'Q, hsum_b'Q]
      _ ≤ T * N + T * N :=
          add_le_add (mul_le_mul_of_nonneg_left haN hT)
            (mul_le_mul_of_nonneg_left hbN hT)
      _ = 2 * T * N := by ring
  -- Bound heavy terms by `monoCost H' a' b' χ'`
  have hheavy :
      (∑ q ∈ H', ∑ x ∈ Lset q, ∑ y ∈ Rset q, if χ x = χ y then min (a x) (b y) else 0)
      ≤ monoCost H' a' b' χ' := by
    -- Pointwise bound each heavy `(q, x, y)` term by CaseB contribution + CaseA contribution
    have hterm : ∀ q ∈ H', ∀ x ∈ Lset q, ∀ y ∈ Rset q,
        (if χ x = χ y then min (a x) (b y) else 0)
        ≤ (if x ∈ CaseB then b y else 0) + (if y ∈ CaseA then a x else 0) := by
      intro q hq x hx y hy
      have hxH : x ∈ H := (Finset.mem_filter.mp hx).1
      have hxr : x.right = q := (Finset.mem_filter.mp hx).2
      have hyH : y ∈ H := (Finset.mem_filter.mp hy).1
      have hyl : y.left = q := (Finset.mem_filter.mp hy).2
      have hB_nn : 0 ≤ (if x ∈ CaseB then b y else 0) := by
        by_cases h : x ∈ CaseB <;> simp [h, hb0 y hyH]
      have hA_nn : 0 ≤ (if y ∈ CaseA then a x else 0) := by
        by_cases h : y ∈ CaseA <;> simp [h, ha0 x hxH]
      by_cases hcol : χ x = χ y
      · simp only [hcol, ↓reduceIte]
        rcases hconflict x hxH y hyH (hxr.trans hyl.symm) (hxr.symm ▸ hq) hcol with hB | hA
        · simp only [hB, ↓reduceIte]
          exact le_trans (min_le_right _ _) (le_add_of_nonneg_right hA_nn)
        · simp only [hA, ↓reduceIte]
          exact le_trans (min_le_left _ _) (le_add_of_nonneg_left hB_nn)
      · simp only [hcol, ↓reduceIte]
        exact add_nonneg hB_nn hA_nn
    have hsum1 :
        (∑ q ∈ H', ∑ x ∈ Lset q, ∑ y ∈ Rset q, if χ x = χ y then min (a x) (b y) else 0)
        ≤ (∑ q ∈ H', ∑ x ∈ Lset q, ∑ y ∈ Rset q, if x ∈ CaseB then b y else 0) +
          (∑ q ∈ H', ∑ x ∈ Lset q, ∑ y ∈ Rset q, if y ∈ CaseA then a x else 0) := by
      calc _ ≤ ∑ q ∈ H', ∑ x ∈ Lset q, ∑ y ∈ Rset q,
            ((if x ∈ CaseB then b y else 0) + (if y ∈ CaseA then a x else 0)) :=
              Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun x hx =>
                Finset.sum_le_sum fun y hy => hterm q hq x hx y hy
        _ = _ := by
            simp_rw [Finset.sum_add_distrib]
    -- Simplify CaseB sum to `∑ z ∈ CaseB, min (a' z.left) (b' z.right)`
    have hsumB :
        (∑ q ∈ H', ∑ x ∈ Lset q, ∑ y ∈ Rset q, if x ∈ CaseB then b y else 0) =
        ∑ z ∈ CaseB, min (a' z.left) (b' z.right) := by
      have h1 : ∀ q ∈ H', (∑ x ∈ Lset q, ∑ y ∈ Rset q, if x ∈ CaseB then b y else 0) =
          ∑ x ∈ Lset q, if x ∈ CaseB then b' x.right else 0 := by
        intro q _
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxr : x.right = q := (Finset.mem_filter.mp hx).2
        by_cases hxB : x ∈ CaseB
        · simp [hxB, hxr, b']
        · simp [hxB]
      rw [Finset.sum_congr rfl h1]
      have hmaps : ∀ z ∈ CaseB, z.right ∈ H' := fun z hz => (Finset.mem_filter.mp hz).2.2.1
      have h2 : (∑ q ∈ H', ∑ x ∈ Lset q, if x ∈ CaseB then b' x.right else 0) =
          ∑ z ∈ CaseB, b' z.right := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := IncTuple.right) hmaps (fun z => b' z.right)]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z
        simp only [Finset.mem_filter, Lset, CaseB]
        tauto
      rw [h2]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hlt : b' z.right < a' z.left := (Finset.mem_filter.mp hz).2.2.2.2
      exact (min_eq_right (le_of_lt hlt)).symm
    -- Simplify CaseA sum to `∑ z ∈ CaseA, min (a' z.left) (b' z.right)`
    have hsumA :
        (∑ q ∈ H', ∑ x ∈ Lset q, ∑ y ∈ Rset q, if y ∈ CaseA then a x else 0) =
        ∑ z ∈ CaseA, min (a' z.left) (b' z.right) := by
      have h1 : ∀ q ∈ H', (∑ x ∈ Lset q, ∑ y ∈ Rset q, if y ∈ CaseA then a x else 0) =
          ∑ y ∈ Rset q, if y ∈ CaseA then a' y.left else 0 := by
        intro q _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyl : y.left = q := (Finset.mem_filter.mp hy).2
        by_cases hyA : y ∈ CaseA
        · simp [hyA, hyl, a']
        · simp [hyA]
      rw [Finset.sum_congr rfl h1]
      have hmaps : ∀ z ∈ CaseA, z.left ∈ H' := fun z hz => (Finset.mem_filter.mp hz).2.1
      have h2 : (∑ q ∈ H', ∑ y ∈ Rset q, if y ∈ CaseA then a' y.left else 0) =
          ∑ z ∈ CaseA, a' z.left := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := IncTuple.left) hmaps (fun z => a' z.left)]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z
        simp only [Finset.mem_filter, Rset, CaseA]
        tauto
      rw [h2]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hle : a' z.left ≤ b' z.right := (Finset.mem_filter.mp hz).2.2.2.2
      exact (min_eq_left hle).symm
    -- Combine `CaseB ∪ CaseA` and inject via `z ↦ (z.left, z.right)` into `H' ×ˢ H'`
    have hdisj : Disjoint CaseB CaseA := by
      rw [Finset.disjoint_left]
      intro z hzB hzA
      have h1 : b' z.right < a' z.left := (Finset.mem_filter.mp hzB).2.2.2.2
      have h2 : a' z.left ≤ b' z.right := (Finset.mem_filter.mp hzA).2.2.2.2
      exact not_lt.mpr h2 h1
    rw [hsumB, hsumA, ← Finset.sum_union hdisj] at hsum1
    refine le_trans hsum1 ?_
    unfold monoCost
    rw [← Finset.sum_product']
    let emb : IncTuple L (j + 2) → IncTuple L (j + 1) × IncTuple L (j + 1) :=
      fun z => (z.left, z.right)
    have hemb_inj : Function.Injective emb := IncTuple.left_right_injective
    have hsub : (CaseB ∪ CaseA).image emb ⊆ H' ×ˢ H' := by
      intro p hp
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_product]
      rcases Finset.mem_union.mp hz with hzB | hzA
      · exact ⟨(Finset.mem_filter.mp hzB).2.1, (Finset.mem_filter.mp hzB).2.2.1⟩
      · exact ⟨(Finset.mem_filter.mp hzA).2.1, (Finset.mem_filter.mp hzA).2.2.1⟩
    have hrew : (∑ z ∈ CaseB ∪ CaseA, min (a' z.left) (b' z.right)) =
        ∑ p ∈ (CaseB ∪ CaseA).image emb,
          if shiftDir p.1 p.2 ∧ χ' p.1 = χ' p.2 then min (a' p.1) (b' p.2) else 0 := by
      rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hdir : shiftDir z.left z.right := shiftDir_left_right z
      have hceq : χ' z.left = χ' z.right := by
        rcases Finset.mem_union.mp hz with hzB | hzA
        · exact (Finset.mem_filter.mp hzB).2.2.2.1
        · exact (Finset.mem_filter.mp hzA).2.2.2.1
      simp [emb, hdir, hceq]
    rw [hrew]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => ?_
    split_ifs
    · exact le_min (ha'0 p.1) (hb'0 p.2)
    · exact le_rfl
  linarith [hsplitQ, hlight, hheavy, hχ']

/-- Core inductive 2-coloring bound on weighted shift graphs. -/
theorem exists_coloring_monoCost_le :
    ∀ (j : ℕ) (H : Finset (IncTuple L (j + 1)))
      (a b : IncTuple L (j + 1) → ℝ) (N T : ℝ),
      (∀ x ∈ H, 0 ≤ a x) → (∀ x ∈ H, 0 ≤ b x) →
      (∑ x ∈ H, a x ≤ N) → (∑ x ∈ H, b x ≤ N) →
      0 ≤ N → 0 < T →
      ∃ χ : IncTuple L (j + 1) → Bool,
        monoCost H a b χ ≤ 2 * (j : ℝ) * T * N + (H.card : ℝ) * N / T ^ j
  | 0, H, a, b, N, T, ha0, hb0, haN, hbN, hN, _ => by
    refine ⟨fun _ => false, ?_⟩
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, pow_zero, div_one]
    have h1 : monoCost H a b (fun _ => false) ≤
        ∑ x ∈ H, ∑ y ∈ H, Real.sqrt (a x) * Real.sqrt (b y) := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      split_ifs
      · exact min_le_sqrt_mul_sqrt (ha0 x hx) (hb0 y hy)
      · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h2 : (∑ x ∈ H, ∑ y ∈ H, Real.sqrt (a x) * Real.sqrt (b y)) =
        (∑ x ∈ H, Real.sqrt (a x)) * (∑ y ∈ H, Real.sqrt (b y)) := by
      rw [Finset.sum_mul_sum]
    have hA := sum_sqrt_le H a N ha0 haN
    have hB := sum_sqrt_le H b N hb0 hbN
    calc monoCost H a b (fun _ => false)
        ≤ (∑ x ∈ H, Real.sqrt (a x)) * (∑ y ∈ H, Real.sqrt (b y)) := h2 ▸ h1
      _ ≤ Real.sqrt ((H.card : ℝ) * N) * Real.sqrt ((H.card : ℝ) * N) :=
          mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = (H.card : ℝ) * N := Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg _) hN)
  | j + 1, H, a, b, N, T, ha0, hb0, haN, hbN, hN, hT => by
    let B := 2 * (j : ℝ) * T * N + (H.card : ℝ) * N / T ^ (j + 1)
    have hlift := exists_coloring_monoCost_step j H a b N T B ha0 hb0 haN hbN hT.le (by
      intro K a' b' ha' hb' hNa' hNb' hK _
      obtain ⟨χ, hχ⟩ := exists_coloring_monoCost_le j K a' b' N T ha' hb' hNa' hNb' hN hT
      refine ⟨χ, hχ.trans ?_⟩
      dsimp [B]
      apply add_le_add_right
      rw [div_le_div_iff₀ (pow_pos hT j) (pow_pos hT (j + 1))]
      calc
        (K.card : ℝ) * N * T ^ (j + 1) = ((K.card : ℝ) * T) * (N * T ^ j) := by rw [pow_succ]; ring
        _ ≤ (H.card : ℝ) * (N * T ^ j) :=
          mul_le_mul_of_nonneg_right hK (mul_nonneg hN (pow_nonneg hT.le j))
        _ = (H.card : ℝ) * N * T ^ j := by ring)
    obtain ⟨χ, hχ⟩ := hlift
    refine ⟨χ, hχ.trans_eq ?_⟩
    dsimp [B]
    push_cast
    ring


/-- With sufficiently long tuples, zero-cost lifting eliminates every monochromatic edge. -/
theorem exists_coloring_monoCost_zero :
    ∀ (j : ℕ) (H : Finset (IncTuple L (j + 1))) (a b : IncTuple L (j + 1) → ℝ) (N : ℝ),
      H.card ≤ j → (∀ x ∈ H, 0 ≤ a x) → (∀ x ∈ H, 0 ≤ b x) →
      (∑ x ∈ H, a x ≤ N) → (∑ x ∈ H, b x ≤ N) →
      ∃ χ : IncTuple L (j + 1) → Bool, monoCost H a b χ ≤ 0
  | 0, H, a, b, _, hH, _, _, _, _ => by
    have hempty : H = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hH)
    exact ⟨fun _ => false, by simp [monoCost, hempty]⟩
  | j + 1, H, a, b, N, hH, ha0, hb0, haN, hbN => by
    by_cases hne : H.Nonempty
    · have hlift := exists_coloring_monoCost_step j H a b N 0 0 ha0 hb0 haN hbN le_rfl (by
        intro K a' b' ha' hb' hNa' hNb' _ hK
        exact exists_coloring_monoCost_zero j K a' b' N (by have := hK hne; omega)
          ha' hb' hNa' hNb')
      simpa only [mul_zero, zero_mul, zero_add] using hlift
    · exact ⟨fun _ => false, by simp [monoCost, Finset.not_nonempty_iff_eq_empty.mp hne]⟩

/-- Increasing the tuple length preserves the weighted bound at any fixed shorter length. -/
theorem exists_coloring_monoCost_le_of_card_le (k m : ℕ) (N T : ℝ) (hN : 0 ≤ N) (hT : 0 < T) :
    ∀ (r : ℕ) (H : Finset (IncTuple L (k + r + 1))) (a b : IncTuple L (k + r + 1) → ℝ),
      H.card ≤ m → (∀ x ∈ H, 0 ≤ a x) → (∀ x ∈ H, 0 ≤ b x) →
      (∑ x ∈ H, a x ≤ N) → (∑ x ∈ H, b x ≤ N) →
      ∃ χ : IncTuple L (k + r + 1) → Bool,
        monoCost H a b χ ≤ 2 * (k : ℝ) * T * N + (m : ℝ) * N / T ^ k
  | 0, H, a, b, hH, ha0, hb0, haN, hbN => by
    obtain ⟨χ, hχ⟩ := exists_coloring_monoCost_le k H a b N T ha0 hb0 haN hbN hN hT
    refine ⟨χ, hχ.trans ?_⟩
    gcongr
  | r + 1, H, a, b, hH, ha0, hb0, haN, hbN => by
    by_cases hne : H.Nonempty
    · have hlift := exists_coloring_monoCost_step (k + r) H a b N 0
        (2 * (k : ℝ) * T * N + (m : ℝ) * N / T ^ k) ha0 hb0 haN hbN le_rfl (by
          intro K a' b' ha' hb' hNa' hNb' _ hK
          exact exists_coloring_monoCost_le_of_card_le k m N T hN hT r K a' b'
            ((hK hne).le.trans hH) ha' hb' hNa' hNb')
      obtain ⟨χ, hχ⟩ := hlift
      refine ⟨χ, ?_⟩
      simpa only [mul_zero, zero_mul, zero_add] using hχ
    · exact ⟨fun _ => false, by
        simp [monoCost, Finset.not_nonempty_iff_eq_empty.mp hne]
        positivity⟩

end ShiftBound


/-- Restrict a tuple coloring to the subgraph and delete exactly its monochromatic edges. -/
private theorem exists_deletion_of_monoCost (I : Type u) [LinearOrder I] (j : ℕ)
    (S : (treeShiftGraph I j).Subgraph) (hSfin : S.verts.Finite)
    (χ : IncTuple (EnrichedL I j) (j + 1) → Bool) :
    ∃ D ⊆ S.edgeSet, D.Finite ∧
      (D.ncard : ℝ) ≤ monoCost (hSfin.toFinset.image (embedVert I j)) (fun _ => 1) (fun _ => 1) χ ∧
      (S.deleteEdges D).coe.IsBipartite := by
  let H := hSfin.toFinset.image (embedVert I j)
  let color (u : TreeVert I j) := χ (embedVert I j u)
  let D : Set (Sym2 (TreeVert I j)) :=
    Sym2.fromRel (r := fun u v => S.Adj u v ∧ color u = color v)
      ⟨fun _ _ ⟨h, hc⟩ => ⟨h.symm, hc.symm⟩⟩
  have hD (u v : TreeVert I j) : s(u, v) ∈ D ↔ S.Adj u v ∧ color u = color v := by
    rfl
  have hDsub : D ⊆ S.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | _ u v => exact fun he => (hD u v).mp he |>.1
  let badPairs : Finset (IncTuple (EnrichedL I j) (j + 1) × IncTuple (EnrichedL I j) (j + 1)) :=
    (H ×ˢ H).filter (fun p => shiftDir p.1 p.2 ∧ χ p.1 = χ p.2)
  have hmono_eq : monoCost H (fun _ => 1) (fun _ => 1) χ = (badPairs.card : ℝ) := by
    unfold monoCost
    rw [← Finset.sum_product']
    simp [badPairs, Finset.sum_boole]
  let fSym := Sym2.map (embedVert I j)
  have hfSym_inj : Function.Injective fSym := Sym2.map.injective (embedVert_injective I j)
  let pairToSym : IncTuple (EnrichedL I j) (j + 1) × IncTuple (EnrichedL I j) (j + 1) →
      Sym2 (IncTuple (EnrichedL I j) (j + 1)) := fun p => s(p.1, p.2)
  have himg_sub : fSym '' D ⊆ (badPairs.image pairToSym : Set _) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hadj, hceq⟩ := (hD u v).mp he
      have huH : embedVert I j u ∈ H :=
        Finset.mem_image_of_mem _ (hSfin.mem_toFinset.mpr (S.edge_vert hadj))
      have hvH : embedVert I j v ∈ H :=
        Finset.mem_image_of_mem _ (hSfin.mem_toFinset.mpr (S.edge_vert hadj.symm))
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, badPairs, Finset.mem_filter,
        Finset.mem_product, fSym, Sym2.map_mk, pairToSym]
      rcases S.adj_sub hadj with huv | hvu
      · exact ⟨(embedVert I j u, embedVert I j v),
          ⟨⟨huH, hvH⟩, embedVert_preserves_dir I j huv, hceq⟩, rfl⟩
      · exact ⟨(embedVert I j v, embedVert I j u),
          ⟨⟨hvH, huH⟩, embedVert_preserves_dir I j hvu, hceq.symm⟩, Sym2.eq_swap⟩
  have hDfin : D.Finite := ((Finset.finite_toSet _).subset himg_sub).of_finite_image hfSym_inj.injOn
  have hncard_le : D.ncard ≤ badPairs.card := by
    rw [← Set.ncard_image_of_injective D hfSym_inj]
    calc (fSym '' D).ncard ≤ ((badPairs.image pairToSym : Finset _) : Set _).ncard :=
          Set.ncard_le_ncard himg_sub (Finset.finite_toSet _)
      _ = (badPairs.image pairToSym).card := Set.ncard_coe_finset _
      _ ≤ badPairs.card := Finset.card_image_le
  refine ⟨D, hDsub, hDfin, ?_, ?_⟩
  · change (D.ncard : ℝ) ≤ monoCost H (fun _ => 1) (fun _ => 1) χ
    rw [hmono_eq]
    exact_mod_cast hncard_le
  · refine ⟨SimpleGraph.Coloring.mk (fun u => if color u.1 then (0 : Fin 2) else 1) ?_⟩
    intro u v hadj heq
    have hne : color u.1 ≠ color v.1 := fun hc => hadj.2 ((hD u.1 v.1).mpr ⟨hadj.1, hc⟩)
    cases hu : color u.1 <;> cases hv : color v.1 <;> simp_all



/-- A fixed shorter tuple length controls the large-size tail. Extra zero-cost steps
give an exact two-coloring for each of the finitely many smaller sizes. -/
theorem exists_strict_bipartization (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type u) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ₁ ∧
      ∀ (m : ℕ), 0 < m →
        ∀ S : G.Subgraph, S.verts.Finite → S.verts.ncard = m →
          ∃ D ⊆ S.edgeSet, D.Finite ∧
            (D.ncard : ℝ) < (m : ℝ) ^ (1 + ε) ∧
            (S.deleteEdges D).coe.IsBipartite := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hExp : 1 / ((k + 1 : ℕ) : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hk1]
    have hbound := (div_lt_iff₀ hε).mp hk
    push_cast
    nlinarith
  have htend : Tendsto (fun m : ℕ => (m : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  obtain ⟨cutoff, hcutoff⟩ := eventually_atTop.mp
    (htend.eventually (eventually_gt_atTop (2 * (k : ℝ) + 1)))
  let j := k + cutoff
  let I : Type u := PowTower (j + 1)
  let _ : LinearOrder I := wellOrderLinearOrder I
  have hwf : WellFounded ((· < ·) : I → I → Prop) := wellOrderLinearOrder_wf I
  have hno : IsEmpty ((shiftGraph I j).Coloring ℕ) := shiftGraph_no_nat_coloring j
  refine ⟨TreeVert I j, treeShiftGraph I j, treeShiftGraph_chromaticCardinal_eq I j hwf hno, ?_⟩
  intro m hm S hS hSm
  let H := hS.toFinset.image (embedVert I j)
  have hH : H.card = m := by
    rw [Finset.card_image_of_injective _ (embedVert_injective I j)]
    exact (Set.ncard_eq_toFinset_card S.verts hS).symm.trans hSm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsum : ∑ _x ∈ H, (1 : ℝ) ≤ (m : ℝ) := by simp [hH]
  suffices ∃ χ, monoCost H (fun _ => 1) (fun _ => 1) χ < (m : ℝ) ^ (1 + ε) by
    obtain ⟨χ, hχ⟩ := this
    obtain ⟨D, hsub, hfin, hD, hbip⟩ := exists_deletion_of_monoCost I j S hS χ
    exact ⟨D, hsub, hfin, hD.trans_lt hχ, hbip⟩
  by_cases hs : m < cutoff
  · have hHj : H.card ≤ j := by rw [hH]; dsimp [j]; omega
    obtain ⟨χ, hχ⟩ := exists_coloring_monoCost_zero j H (fun _ => 1) (fun _ => 1) m hHj
      (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) hsum hsum
    exact ⟨χ, hχ.trans_lt (Real.rpow_pos_of_pos hm0 _)⟩
  · let K : ℝ := ((k + 1 : ℕ) : ℝ)
    let T : ℝ := (m : ℝ) ^ (1 / K)
    have hT : 0 < T := Real.rpow_pos_of_pos hm0 _
    obtain ⟨χ, hχ⟩ := exists_coloring_monoCost_le_of_card_le k m m T hm0.le hT cutoff H
      (fun _ => 1) (fun _ => 1) hH.le (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) hsum hsum
    refine ⟨χ, hχ.trans_lt ?_⟩
    have hTM : T * (m : ℝ) = (m : ℝ) ^ (1 + 1 / K) := by
      dsimp only [T]
      rw [Real.rpow_add hm0, Real.rpow_one, mul_comm]
    have hdiv : (m : ℝ) * (m : ℝ) / T ^ k = (m : ℝ) ^ (1 + 1 / K) := by
      dsimp only [T]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
      rw [← sq, ← Real.rpow_two, ← Real.rpow_sub hm0]
      congr 1
      have hkEq : (k : ℝ) = K - 1 := by dsimp only [K]; push_cast; ring
      rw [hkEq]
      have hK0 : K ≠ 0 := ne_of_gt hk1
      field_simp [hK0]
      ring
    calc
      2 * (k : ℝ) * T * (m : ℝ) + (m : ℝ) * (m : ℝ) / T ^ k =
          (2 * (k : ℝ) + 1) * (m : ℝ) ^ (1 + 1 / K) := by
        rw [hdiv, mul_assoc (2 * (k : ℝ)), hTM]
        ring
      _ < (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (1 + 1 / K) :=
        mul_lt_mul_of_pos_right (hcutoff m (Nat.le_of_not_gt hs)) (Real.rpow_pos_of_pos hm0 _)
      _ = (m : ℝ) ^ (ε / 2 + (1 + 1 / K)) := (Real.rpow_add hm0 _ _).symm
      _ ≤ (m : ℝ) ^ (1 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hm1 (by dsimp only [K]; linarith)


end Erdos111
