import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.PrimitivePolynomialUnits
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.HorizontalLogCoordinates
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {R' : Subalgebra k K}

theorem monoid_eq_zero_of_one_mem_radical {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R' πR) (h1 : (1 : K) ∈ Desingularization.LogRegularModels.radical R' πR) : ∀ a ∈ C.Q, a = 0 := by
  have hmem : ∀ a ∈ C.Q, a ≠ 0 → ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ Desingularization.LogRegularModels.nonUnits R' := fun a ha h0 => by
    rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
  obtain ⟨a₀, ha₀, hint, hrad⟩ := C.bdry
  rw [hrad] at h1
  obtain ⟨-, n, hn⟩ := h1
  rw [one_pow] at hn
  obtain ⟨c, hc⟩ := (Submodule.mem_span_singleton).1 hn
  have ha0 : a₀ = 0 := by
    by_contra hne
    have hN := hmem a₀ ha₀ hne
    refine hN.2 ⟨hN.1, Units.ne_zero _, ?_⟩
    have : ((∏ i, C.e i ^ a₀ i : Kˣ) : K)⁻¹ = (c : K) := by
      have h2 : (c : K) * ((∏ i, C.e i ^ a₀ i : Kˣ) : K) = 1 := hc
      exact (eq_inv_of_mul_eq_one_left h2).symm
    rw [this]; exact c.2
  intro a ha
  by_contra hne
  obtain ⟨n', hn'⟩ := hint a ha
  rw [ha0, smul_zero, zero_sub] at hn'
  have hN := hmem a ha hne
  have hN' := hmem (-a) hn' (neg_ne_zero.2 hne)
  refine hN.2 ⟨hN.1, Units.ne_zero _, ?_⟩
  have : ((∏ i, C.e i ^ a i : Kˣ) : K)⁻¹ = ((∏ i, C.e i ^ (-a) i : Kˣ) : K) := by
    rw [← Units.val_inv_eq_inv_val, ← Finset.prod_inv_distrib]
    simp only [Pi.neg_apply, zpow_neg]
  rw [this]; exact hN'.1

theorem latticeRank_eq_zero_of_one_mem_radical {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R' πR) (h1 : (1 : K) ∈ Desingularization.LogRegularModels.radical R' πR) : C.r = 0 := by
  by_contra hr
  have i : Fin C.r := ⟨0, Nat.pos_of_ne_zero hr⟩
  have hle : AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) ≤ ⊥ :=
    (AddSubgroup.closure_le _).2 fun a ha => by simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.monoid_eq_zero_of_one_mem_radical C h1 a ha
  have hv : (Pi.single i 1 : Fin C.r → ℤ) ∈ (⊥ : AddSubgroup (Fin C.r → ℤ)) := hle (by rw [C.gen]; trivial)
  have := congrFun ((AddSubgroup.mem_bot).1 hv) i
  simp at this

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem semistableOfHorizontalLogCoordinates : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableOfHorizontalLogCoordinates.{u} := by
  intro kk _ g K _ _ L S hU hgood
  obtain ⟨C⟩ := hgood
  have h1 : (1 : L.formField) ∈ Desingularization.LogRegularModels.radical S (L.uniformizerIdeal S) := by
    have h0 : (1 : L.formField) ∈ Submodule.span S ({L.formUniformizer} : Set L.formField) :=
      Submodule.mem_span_singleton.2 ⟨⟨L.formUniformizer⁻¹, hU.2.2⟩, by
        rw [Subalgebra.smul_def, smul_eq_mul]; exact inv_mul_cancel₀ hU.2.1⟩
    refine ⟨S.one_mem, 1, ?_⟩
    rw [pow_one]
    exact Submodule.subset_span h0
  have hr := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HorizontalRanks.latticeRank_eq_zero_of_one_mem_radical C h1
  have hemp : IsEmpty (Fin C.r) := by rw [hr]; infer_instance
  refine ⟨C, fun a => ⟨fun _ i => (hemp.false i).elim, fun _ => ?_⟩, ?_⟩
  · rw [Subsingleton.elim a 0]; exact C.Q.zero_mem
  · rw [Finset.prod_of_isEmpty, inv_one, mul_one]; exact hU

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
