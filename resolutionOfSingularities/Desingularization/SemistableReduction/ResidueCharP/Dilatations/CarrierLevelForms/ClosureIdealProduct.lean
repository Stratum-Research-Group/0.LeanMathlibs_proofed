import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {k F : Type u} [Field k] {vk : Valuation k NNReal} [Field F] [Algebra k F]

theorem mul_mem_span_of_mem {R : Subalgebra vk.integer F} {V : Set F} {a x : F} (ha : a ∈ R) (hx : x ∈ span R V) : a * x ∈ span R V :=
  Submodule.smul_mem _ (⟨a, ha⟩ : R) hx

theorem subset_span {R : Subalgebra vk.integer F} {V : Set F} : V ⊆ span R V := fun _ h => Submodule.subset_span h

theorem mem_span_of_le_of_mem {A R : Subalgebra vk.integer F} (h : A ≤ R) {V : Set F} {x : F} (hx : x ∈ span A V) : x ∈ span R V := by
  refine Submodule.span_induction (p := fun y _ => y ∈ span R V) (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) (fun a y _ hy => ?_) hx
  exact mul_mem_span_of_mem (h a.2) hy

theorem span_subset_of_subset_span {R : Subalgebra vk.integer F} {V W : Set F} (h : V ⊆ span R W) : span R V ⊆ span R W :=
  fun _ hx => (Submodule.span_le.2 h) hx

theorem span_mono {R : Subalgebra vk.integer F} {V W : Set F} (h : V ⊆ W) : span R V ⊆ span R W :=
  span_subset_of_subset_span (h.trans subset_span)

theorem span_subset_of_subset {R : Subalgebra vk.integer F} {V : Set F} (h : V ⊆ R) : span R V ⊆ R := by
  intro x hx
  refine Submodule.span_induction (p := fun y _ => y ∈ R) (fun y hy => h hy) R.zero_mem (fun _ _ _ _ h1 h2 => R.add_mem h1 h2)
    (fun a y _ hy => ?_) hx
  exact R.mul_mem a.2 hy

theorem span_one (R : Subalgebra vk.integer F) : span R {1} = (R : Set F) := by
  ext x
  constructor
  · intro hx
    exact span_subset_of_subset (Set.singleton_subset_iff.2 R.one_mem) hx
  · intro hx
    have h := mul_mem_span_of_mem (V := {1}) hx (subset_span (R := R) (Set.mem_singleton (1 : F)))
    rwa [mul_one] at h

theorem subset_span_of_one_mem {R : Subalgebra vk.integer F} {V : Set F} (h : (1 : F) ∈ span R V) : (R : Set F) ⊆ span R V := fun x hx => by
  have h' := mul_mem_span_of_mem hx h
  rwa [mul_one] at h'

theorem mul_mem_span_of_mem_span {R : Subalgebra vk.integer F} {S1 S2 T : Set F} (h : ∀ a ∈ S1, ∀ b ∈ S2, a * b ∈ span R T)
    {a b : F} (ha : a ∈ span R S1) (hb : b ∈ span R S2) : a * b ∈ span R T := by
  refine Submodule.span_induction (p := fun y _ => y * b ∈ span R T) (fun y hy => ?_) (by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 => by rw [add_mul]; exact Submodule.add_mem _ h1 h2) (fun c y _ hy => ?_) ha
  · refine Submodule.span_induction (p := fun z _ => y * z ∈ span R T) (fun z hz => h y hy z hz) (by rw [mul_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact Submodule.add_mem _ h1 h2) (fun c z _ hz => ?_) hb
    show y * ((c : F) * z) ∈ span R T
    rw [mul_left_comm]
    exact mul_mem_span_of_mem c.2 hz
  · show (c : F) * y * b ∈ span R T
    rw [mul_assoc]
    exact mul_mem_span_of_mem c.2 hy

theorem dominates_self (R : Subalgebra vk.integer F) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem mul_mem_monomials {π : IdealSheaf vk F} {R : Subalgebra vk.integer F} {m m' : F} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R) :
    m * m' ∈ monomials π R := by
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun x hx => ⟨(hm.2.2 hx).1, ?_⟩⟩
  obtain ⟨a, ha⟩ := (hm.2.2 hx).2
  obtain ⟨b, hb⟩ := (hm'.2.2 hx).2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ha
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hb
  have hc' : (c : F) * m = x ^ a := hc
  have hd' : (d : F) * m' = x ^ b := hd
  refine ⟨a + b, ?_⟩
  have e : x ^ (a + b) = ((c : F) * d) * (m * m') := by rw [pow_add, ← hc', ← hd']; ring
  rw [e]
  exact mul_mem_span_of_mem (R.mul_mem c.2 d.2) (subset_span (Set.mem_singleton _))

theorem isMonomialIdeal_mul {π I J : IdealSheaf vk F} {R : Subalgebra vk.integer F} (hI : IsMonomialIdeal π I R) (hJ : IsMonomialIdeal π J R) :
    IsMonomialIdeal π (idealMul I J) R := by
  unfold IsMonomialIdeal
  apply Set.Subset.antisymm
  · show span R {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b} ⊆ _
    apply span_subset_of_subset_span
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [hI] at ha
    rw [hJ] at hb
    refine mul_mem_span_of_mem_span (T := idealMul I J R ∩ monomials π R) (fun a' ha' b' hb' => ?_) ha hb
    have hab : a' * b' ∈ idealMul I J R :=
      subset_span (R := R) (V := {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b}) ⟨a', ha'.1, b', hb'.1, rfl⟩
    exact subset_span (R := R) (V := idealMul I J R ∩ monomials π R) ⟨hab, mul_mem_monomials ha'.2 hb'.2⟩
  · exact span_subset_of_subset_span (fun x hx => hx.1)

theorem isMonomialIdeal_add {π I J : IdealSheaf vk F} {R : Subalgebra vk.integer F} (hI : IsMonomialIdeal π I R) (hJ : IsMonomialIdeal π J R) :
    IsMonomialIdeal π (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd I J) R := by
  unfold IsMonomialIdeal
  have hIs : I R ⊆ Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd I J R := fun x hx => subset_span (Or.inl hx)
  have hJs : J R ⊆ Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd I J R := fun x hx => subset_span (Or.inr hx)
  apply Set.Subset.antisymm
  · show span R (I R ∪ J R) ⊆ _
    apply span_subset_of_subset_span
    rintro x (hx | hx)
    · rw [hI] at hx
      exact span_mono (Set.inter_subset_inter_left _ hIs) hx
    · rw [hJ] at hx
      exact span_mono (Set.inter_subset_inter_left _ hJs) hx
  · exact span_subset_of_subset_span (fun x hx => hx.1)

theorem isMonomialIdeal_of_one_mem {π J : IdealSheaf vk F} {R : Subalgebra vk.integer F} (hπ : π R ⊆ R) (hJ : J R ⊆ R) (hJs : span R (J R) ⊆ J R)
    (h1 : (1 : F) ∈ J R) : IsMonomialIdeal π J R := by
  have hm : (1 : F) ∈ monomials π R := ⟨R.one_mem, one_ne_zero, fun x hx => ⟨hπ hx, 1, by rw [pow_one, span_one]; exact hπ hx⟩⟩
  apply Set.Subset.antisymm
  · intro x hx
    have h := mul_mem_span_of_mem (hJ hx) (subset_span (R := R) (V := J R ∩ monomials π R) ⟨h1, hm⟩)
    rwa [mul_one] at h
  · exact fun x hx => hJs (span_mono Set.inter_subset_left hx)

theorem isMonomialIdeal_of_principal_of_pow_mem {π J : IdealSheaf vk F} {R : Subalgebra vk.integer F} {p g : F} {n : ℕ} (hπ : π R = span R {p}) (hp : p ∈ R)
    (hp0 : p ≠ 0) (hJ : J R ⊆ R) (hg : J R = span R {g}) (hn : p ^ n ∈ J R) : IsMonomialIdeal π J R := by
  have hgJ : g ∈ J R := by
    rw [hg]
    exact subset_span (Set.mem_singleton g)
  have hpn : p ^ n ∈ span R {g} := hg ▸ hn
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hpn
  have hc' : (c : F) * g = p ^ n := hc
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc'
    exact pow_ne_zero n hp0 hc'.symm
  have hm : g ∈ monomials π R := by
    refine ⟨hJ hgJ, hg0, fun x hx => ?_⟩
    rw [hπ] at hx
    refine ⟨span_subset_of_subset (Set.singleton_subset_iff.2 hp) hx, n, ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx
    have ha' : (a : F) * p = x := ha
    have e : x ^ n = ((a : F) ^ n * c) * g := by rw [← ha', mul_pow, mul_assoc, hc']
    rw [e]
    exact mul_mem_span_of_mem (R.mul_mem (R.pow_mem a.2 n) c.2) (subset_span (Set.mem_singleton g))
  unfold IsMonomialIdeal
  rw [hg]
  apply Set.Subset.antisymm
  · exact span_subset_of_subset_span (Set.singleton_subset_iff.2 (subset_span ⟨subset_span (Set.mem_singleton g), hm⟩))
  · exact span_subset_of_subset_span (fun y hy => hy.1)

noncomputable def unitIdeal : IdealSheaf vk F := fun R => (R : Set F)

noncomputable def closureProdIdeal (l : List (Subalgebra vk.integer F)) : IdealSheaf vk F := l.foldr (fun a J => idealMul (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal a) J) unitIdeal

theorem closureIdealProd_cons (a : Subalgebra vk.integer F) (l : List (Subalgebra vk.integer F)) : closureProdIdeal (a :: l) = idealMul (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal a) (closureProdIdeal l) := rfl

theorem closureIdealProd_subset (l : List (Subalgebra vk.integer F)) (R : Subalgebra vk.integer F) : closureProdIdeal l R ⊆ R := by
  induction l with
  | nil => exact fun _ h => h
  | cons a t ih =>
    rw [closureIdealProd_cons]
    apply span_subset_of_subset
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact R.mul_mem hx.1 (ih hy)

theorem span_closureIdealProd_subset (l : List (Subalgebra vk.integer F)) (R : Subalgebra vk.integer F) : span R (closureProdIdeal l R) ⊆ closureProdIdeal l R := by
  cases l with
  | nil => exact span_subset_of_subset (fun _ h => h)
  | cons a t =>
    rw [closureIdealProd_cons]
    exact span_subset_of_subset_span (fun _ h => h)

theorem one_mem_closureIdealProd (l : List (Subalgebra vk.integer F)) {R : Subalgebra vk.integer F} (h : ∀ ξ' ∈ l, ¬ R ≤ ξ') : (1 : F) ∈ closureProdIdeal l R := by
  induction l with
  | nil => exact R.one_mem
  | cons a t ih =>
    rw [closureIdealProd_cons]
    refine subset_span ⟨1, ⟨R.one_mem, fun hR => absurd hR (h a List.mem_cons_self)⟩, 1,
      ih (fun ξ' h' => h ξ' (List.mem_cons_of_mem a h')), (mul_one 1).symm⟩

theorem exists_le_of_one_not_mem_closureIdealProd (l : List (Subalgebra vk.integer F)) {R : Subalgebra vk.integer F} (h : (1 : F) ∉ closureProdIdeal l R) : ∃ ξ' ∈ l, R ≤ ξ' := by
  by_contra hc
  push_neg at hc
  exact h (one_mem_closureIdealProd l hc)

theorem closureIdealProd_subset_nonunitsIn (l : List (Subalgebra vk.integer F)) {R ξ' : Subalgebra vk.integer F} (hξ : ξ' ∈ l) (hle : R ≤ ξ')
    (hN : span ξ' (nonunitsIn ξ') ⊆ nonunitsIn ξ') : closureProdIdeal l R ⊆ nonunitsIn ξ' := by
  induction l with
  | nil => exact absurd hξ List.not_mem_nil
  | cons a t ih =>
    rw [closureIdealProd_cons]
    intro z hz
    apply hN
    refine mem_span_of_le_of_mem hle (span_subset_of_subset_span ?_ hz)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rcases List.mem_cons.1 hξ with rfl | ht
    · rw [mul_comm]
      exact mul_mem_span_of_mem (closureIdealProd_subset t R hy) (subset_span (hx.2 hle))
    · exact mul_mem_span_of_mem hx.1 (subset_span (ih ht hy))

theorem isMonomialIdeal_closureIdealProd (l : List (Subalgebra vk.integer F)) {π : IdealSheaf vk F} {R : Subalgebra vk.integer F} (hπ : π R ⊆ R)
    (h : ∀ ξ' ∈ l, IsMonomialIdeal π (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ') R) : IsMonomialIdeal π (closureProdIdeal l) R := by
  induction l with
  | nil => exact isMonomialIdeal_of_one_mem hπ (fun _ h => h) (span_subset_of_subset (fun _ h => h)) R.one_mem
  | cons a t ih =>
    rw [closureIdealProd_cons]
    exact isMonomialIdeal_mul (h a List.mem_cons_self) (ih (fun ξ' h' => h ξ' (List.mem_cons_of_mem a h')))

end

section
variable {k F : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field F] [Algebra k F]

theorem isCoherentIdealSheaf_closureIdealProd (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties vk) (l : List (Subalgebra vk.integer F)) {W : ModelSpace vk F} (h0 : IsCoherentIdealSheaf W (unitIdeal (vk := vk)))
    (h : ∀ ξ' ∈ l, IsCoherentIdealSheaf W (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ')) : IsCoherentIdealSheaf W (closureProdIdeal l) := by
  induction l with
  | nil => exact h0
  | cons a t ih =>
    rw [closureIdealProd_cons]
    exact (hI.ops (h a List.mem_cons_self) (ih (fun ξ' h' => h ξ' (List.mem_cons_of_mem a h')))).1

end

end Desingularization.SemistableReduction.LevelIdeals
