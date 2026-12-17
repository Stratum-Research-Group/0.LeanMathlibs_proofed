import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonomialFaces
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {r : ℕ} {Q F : Set (k × (Fin r → ℤ))}

structure IsNonzeroFace (vk : Valuation k NNReal) (Q F : Set (k × (Fin r → ℤ))) : Prop where
  int : ∀ u : k, vk u ≤ 1 → (u, (0 : Fin r → ℤ)) ∈ Q
  zero : ∀ a : Fin r → ℤ, ((0 : k), a) ∈ Q
  mul : ∀ a ∈ Q, ∀ b ∈ Q, (a.1 * b.1, a.2 + b.2) ∈ Q
  nz : ∀ q ∈ F, q.1 ≠ 0
  face : ∀ a ∈ Q, ∀ b ∈ Q, (a.1 * b.1, a.2 + b.2) ∈ F → a ∈ F

theorem IsNonzeroFace.mul_mem_of_valuation_le_one (h : IsNonzeroFace vk Q F) {c u : k} {a : Fin r → ℤ} (hu : vk u ≤ 1) (hc : (c, a) ∈ Q ∧ (c, a) ∉ F) :
    (c * u, a) ∈ Q ∧ (c * u, a) ∉ F := by
  have e : ((c * u, a) : k × (Fin r → ℤ)) = ((c, a).1 * (u, (0 : Fin r → ℤ)).1, (c, a).2 + (u, (0 : Fin r → ℤ)).2) := by simp
  rw [e]
  exact ⟨h.mul _ hc.1 _ (h.int u hu), fun hF => hc.2 (h.face _ hc.1 _ (h.int u hu) hF)⟩

theorem IsNonzeroFace.add_mem_of_valuation_le (h : IsNonzeroFace vk Q F) {c c' : k} {a : Fin r → ℤ} (hc : (c, a) ∈ Q ∧ (c, a) ∉ F) (hle : vk c' ≤ vk c) :
    (c + c', a) ∈ Q ∧ (c + c', a) ∉ F := by
  by_cases h0 : c = 0
  · subst h0
    have : c' = 0 := by simpa using hle
    subst this; simpa using hc
  · have hu : vk (1 + c' / c) ≤ 1 := by
      refine (vk.map_add _ _).trans (max_le (by simp) ?_)
      rw [map_div₀]
      exact div_le_one_of_le₀ hle (by simp)
    have := h.mul_mem_of_valuation_le_one hu hc
    have e : c * (1 + c' / c) = c + c' := by field_simp
    rwa [e] at this

def coeffsOutsideFace (h : IsNonzeroFace vk Q F) (a : Fin r → ℤ) : AddSubgroup k where
  carrier := {c | (c, a) ∈ Q ∧ (c, a) ∉ F}
  zero_mem' := ⟨h.zero a, fun hF => h.nz _ hF rfl⟩
  add_mem' := by
    intro c c' hc hc'
    rcases le_total (vk c') (vk c) with hle | hle
    · exact h.add_mem_of_valuation_le hc hle
    · rw [add_comm]; exact h.add_mem_of_valuation_le hc' hle
  neg_mem' := by
    intro c hc
    have := h.mul_mem_of_valuation_le_one (u := -1) (by simp) hc
    simpa using this

theorem IsNonzeroFace.empty (h : IsNonzeroFace vk Q F) : IsNonzeroFace vk Q ∅ :=
  ⟨h.int, h.zero, h.mul, fun _ hq => absurd hq (Set.notMem_empty _), fun _ _ _ _ hq => absurd hq (Set.notMem_empty _)⟩
end

abbrev MonomialIndex (r c d : ℕ) : Type := (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {r c d : ℕ} {Q F : Set (k × (Fin r → ℤ))}

def CoeffsMemOutsideFace (h : IsNonzeroFace vk Q F) (x : AddMonoidAlgebra k (MonomialIndex r c d)) : Prop := ∀ t, x.coeff t ∈ coeffsOutsideFace h t.1

theorem coeffsMemOutsideFace_zero (h : IsNonzeroFace vk Q F) : CoeffsMemOutsideFace h (0 : AddMonoidAlgebra k (MonomialIndex r c d)) := fun t => by
  simp

theorem coeffsMemOutsideFace_add (h : IsNonzeroFace vk Q F) {x z : AddMonoidAlgebra k (MonomialIndex r c d)} (hx : CoeffsMemOutsideFace h x) (hz : CoeffsMemOutsideFace h z) : CoeffsMemOutsideFace h (x + z) :=
  fun t => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hx t) (hz t)

theorem coeffsMemOutsideFace_single (h : IsNonzeroFace vk Q F) {t : MonomialIndex r c d} {a : k} (ha : a ∈ coeffsOutsideFace h t.1) :
    CoeffsMemOutsideFace h (AddMonoidAlgebra.single t a) := fun s => by
  classical
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with e
  · subst e; exact ha
  · exact zero_mem _

theorem coeffsMemOutsideFace_mul (h : IsNonzeroFace vk Q F) {x z : AddMonoidAlgebra k (MonomialIndex r c d)} (hx : CoeffsMemOutsideFace h x) (hz : CoeffsMemOutsideFace h.empty z) :
    CoeffsMemOutsideFace h (x * z) := fun t => by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  refine AddSubgroup.sum_mem _ fun s _ => AddSubgroup.sum_mem _ fun s' _ => ?_
  show (if s + s' = t then x.coeff s * z.coeff s' else 0) ∈ coeffsOutsideFace h t.1
  split_ifs with e
  · subst e
    exact ⟨h.mul (x.coeff s, s.1) (hx s).1 (z.coeff s', s'.1) (hz s').1,
      fun hF => (hx s).2 (h.face (x.coeff s, s.1) (hx s).1 (z.coeff s', s'.1) (hz s').1 hF)⟩
  · exact zero_mem _

open Classical in
def partInFace (F : Set (k × (Fin r → ℤ))) (x : AddMonoidAlgebra k (MonomialIndex r c d)) : AddMonoidAlgebra k (MonomialIndex r c d) :=
  .ofCoeff (x.coeff.filter fun t => (x.coeff t, t.1) ∈ F)
open Classical in
def partOutsideFace (F : Set (k × (Fin r → ℤ))) (x : AddMonoidAlgebra k (MonomialIndex r c d)) : AddMonoidAlgebra k (MonomialIndex r c d) :=
  .ofCoeff (x.coeff.filter fun t => ¬ (x.coeff t, t.1) ∈ F)

theorem partInFace_add_partOutsideFace (x : AddMonoidAlgebra k (MonomialIndex r c d)) : partInFace F x + partOutsideFace F x = x := by
  classical
  apply AddMonoidAlgebra.ext
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.filter_add_filter_not _ _

theorem coeffsMemOutsideFace_partOutsideFace (h : IsNonzeroFace vk Q F) {x : AddMonoidAlgebra k (MonomialIndex r c d)} (hx : CoeffsMemOutsideFace h.empty x) : CoeffsMemOutsideFace h (partOutsideFace F x) := fun t => by
  classical
  show (x.coeff.filter fun t => ¬ (x.coeff t, t.1) ∈ F) t ∈ coeffsOutsideFace h t.1
  rw [Finsupp.filter_apply]
  split_ifs with e
  · exact zero_mem _
  · exact ⟨(hx t).1, e⟩

theorem coeffsMemOutsideFace_empty_partInFace (h : IsNonzeroFace vk Q F) {x : AddMonoidAlgebra k (MonomialIndex r c d)} (hx : CoeffsMemOutsideFace h.empty x) : CoeffsMemOutsideFace h.empty (partInFace F x) := fun t => by
  classical
  show (x.coeff.filter fun t => (x.coeff t, t.1) ∈ F) t ∈ coeffsOutsideFace h.empty t.1
  rw [Finsupp.filter_apply]
  split_ifs with e
  · exact hx t
  · exact zero_mem _

theorem partInFace_coeff_of_mem_support (x : AddMonoidAlgebra k (MonomialIndex r c d)) {t : MonomialIndex r c d} (ht : t ∈ (partInFace F x).coeff.support) :
    (partInFace F x).coeff t = x.coeff t ∧ (x.coeff t, t.1) ∈ F := by
  classical
  have h1 : (partInFace F x).coeff t = if (x.coeff t, t.1) ∈ F then x.coeff t else 0 := Finsupp.filter_apply _ _ _
  rw [Finsupp.mem_support_iff, h1] at ht
  by_cases e : (x.coeff t, t.1) ∈ F
  · exact ⟨by rw [h1, if_pos e], e⟩
  · rw [if_neg e] at ht; exact absurd rfl ht

theorem partInFace_support_nonempty (h : IsNonzeroFace vk Q F) {x : AddMonoidAlgebra k (MonomialIndex r c d)} (hx : CoeffsMemOutsideFace h.empty x) (hn : ¬ CoeffsMemOutsideFace h x) :
    (partInFace F x).coeff.support.Nonempty := by
  classical
  unfold CoeffsMemOutsideFace at hn
  push Not at hn
  obtain ⟨t, ht⟩ := hn
  have hF : (x.coeff t, t.1) ∈ F := by
    by_contra e; exact ht ⟨(hx t).1, e⟩
  refine ⟨t, ?_⟩
  have h1 : (partInFace F x).coeff t = if (x.coeff t, t.1) ∈ F then x.coeff t else 0 := Finsupp.filter_apply _ _ _
  rw [Finsupp.mem_support_iff, h1, if_pos hF]
  exact h.nz _ hF

theorem coeffsMemOutsideFace_or_of_mul (h : IsNonzeroFace vk Q F) (hm : ∀ a ∈ F, ∀ b ∈ F, (a.1 * b.1, a.2 + b.2) ∈ F)
    {x z : AddMonoidAlgebra k (MonomialIndex r c d)} (hx : CoeffsMemOutsideFace h.empty x) (hz : CoeffsMemOutsideFace h.empty z) (hxz : CoeffsMemOutsideFace h (x * z)) :
    CoeffsMemOutsideFace h x ∨ CoeffsMemOutsideFace h z := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a0, ha0, b0, hb0, hu⟩ := UniqueSums.uniqueAdd_of_nonempty (partInFace_support_nonempty h hx hcon.1) (partInFace_support_nonempty h hz hcon.2)
  have hdec : partInFace F x * partInFace F z = x * z + -(partOutsideFace F x * z + partOutsideFace F z * partInFace F x) := by
    conv_rhs => rw [← partInFace_add_partOutsideFace (F := F) x, ← partInFace_add_partOutsideFace (F := F) z]
    have e1 : partOutsideFace F (partInFace F x + partOutsideFace F x) = partOutsideFace F x := by rw [partInFace_add_partOutsideFace]
    have e2 : partOutsideFace F (partInFace F z + partOutsideFace F z) = partOutsideFace F z := by rw [partInFace_add_partOutsideFace]
    have e3 : partInFace F (partInFace F x + partOutsideFace F x) = partInFace F x := by rw [partInFace_add_partOutsideFace]
    rw [e1, e2, e3]; ring
  have hI : (partInFace F x * partInFace F z).coeff (a0 + b0) ∈ coeffsOutsideFace h (a0 + b0).1 := by
    rw [hdec, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    refine add_mem (hxz _) ?_
    have := coeffsMemOutsideFace_add h (coeffsMemOutsideFace_mul h (coeffsMemOutsideFace_partOutsideFace h hx) hz) (coeffsMemOutsideFace_mul h (coeffsMemOutsideFace_partOutsideFace h hz) (coeffsMemOutsideFace_empty_partInFace h hx)) (a0 + b0)
    have e : (-(partOutsideFace F x * z + partOutsideFace F z * partInFace F x)).coeff (a0 + b0) = -((partOutsideFace F x * z + partOutsideFace F z * partInFace F x).coeff (a0 + b0)) := by
      simp
    rw [e]; exact neg_mem this
  rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu, (partInFace_coeff_of_mem_support x ha0).1, (partInFace_coeff_of_mem_support z hb0).1] at hI
  exact hI.2 (hm _ (partInFace_coeff_of_mem_support x ha0).2 _ (partInFace_coeff_of_mem_support z hb0).2)
end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonomialFaces
