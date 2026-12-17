import Desingularization.SemistableReduction.SncBlowups.MinimalGeneratingOfLogCoord
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {R ξ : Subalgebra k K}

theorem isUnit_div_of_mem_monomials (hS : SncLogCoordProperties k) {π : Desingularization.LogRegularModels.IdealSheaf k K} (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (hR : IsEssentiallyFiniteType R) (hsnc : IsSncLogCoord C)
    (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) (hcl : ∀ i, (C.e i : K) ∈ closureIdeal ξ R) :
    ∀ a ∈ Desingularization.LogRegularModels.monomials π R, ∀ b ∈ Desingularization.LogRegularModels.monomials π R, Desingularization.LogRegularModels.IsUnitIn ξ (a / b) → Desingularization.LogRegularModels.IsUnitIn R (a / b) := by
  intro a ha b hb hab
  have hRξ : R ≤ ξ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hξ
  obtain ⟨α, hα⟩ := hS.mono C hR hsnc a ha.1 ha.2.1 ha.2.2
  obtain ⟨β, hβ⟩ := hS.mono C hR hsnc b hb.1 hb.2.1 hb.2.2
  have he0 : ∀ i, (C.e i : K) ≠ 0 := fun i => (C.e i).ne_zero
  have hEa0 : (∏ i, (C.e i : K) ^ α i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (he0 i)
  have hEb0 : (∏ i, (C.e i : K) ^ β i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (he0 i)
  have hEE : Desingularization.LogRegularModels.IsUnitIn ξ ((∏ i, (C.e i : K) ^ α i) / ∏ i, (C.e i : K) ^ β i) := by
    have e : (∏ i, (C.e i : K) ^ α i) / (∏ i, (C.e i : K) ^ β i) =
        (a / b) * (b / ∏ i, (C.e i : K) ^ β i) * (a / ∏ i, (C.e i : K) ^ α i)⁻¹ := by
      field_simp [ha.2.1, hb.2.1]
    rw [e]
    exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hab (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hRξ hβ))
      (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.inv (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hRξ hα))
  have hδ : ∀ i, α i = β i := by
    intro i
    by_contra hne
    obtain ⟨ξi, hξi, hcli, hui, -, -⟩ := hS.face C hR hsnc {i} ∅
    have hRξi : R ≤ ξi := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hξi
    have hle : ξ ≤ ξi := by
      apply le_of_closureIdeal_subset hξ hξi
      rw [hcli]
      apply span_subset_closureIdeal hξ
      rintro _ (⟨j, hj, rfl⟩ | ⟨l, hl, -⟩)
      · simp at hj
        subst hj
        exact hcl _
      · simp at hl
    have h1 : Desingularization.LogRegularModels.IsUnitIn ξi ((∏ i, (C.e i : K) ^ α i) / ∏ i, (C.e i : K) ^ β i) :=
      Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hle hEE
    have e2 : (∏ i, (C.e i : K) ^ α i) / (∏ i, (C.e i : K) ^ β i) =
        ∏ j, (C.e j : K) ^ ((α j : ℤ) - β j) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [zpow_sub₀ (he0 j), zpow_natCast, zpow_natCast]
    rw [e2, Fintype.prod_eq_mul_prod_compl i] at h1
    have h2 : Desingularization.LogRegularModels.IsUnitIn ξi (∏ j ∈ {i}ᶜ, (C.e j : K) ^ ((α j : ℤ) - β j)) :=
      isUnit_prod _ _ fun j hj => isUnit_zpow (hui j (Finset.mem_compl.1 hj)) _
    have h3 := isUnit_of_mul_isUnit h1 h2
    have h4 : Desingularization.LogRegularModels.IsUnitIn ξi (C.e i) := isUnit_of_zpow (hRξi (hcl i).1) (by omega) h3
    have h5 : (C.e i : K) ∈ closureIdeal ξi R := by
      rw [hcli]
      exact Submodule.subset_span (Or.inl ⟨i, by simp, rfl⟩)
    exact ((mem_closureIdeal_iff hRξi).1 h5).2.2 h4
  have hEq : (∏ i, (C.e i : K) ^ α i) = ∏ i, (C.e i : K) ^ β i := by
    apply Finset.prod_congr rfl
    intro i _
    rw [hδ i]
  have e : a / b = (a / ∏ i, (C.e i : K) ^ α i) / (b / ∏ i, (C.e i : K) ^ β i) := by
    rw [hEq]
    field_simp
  rw [e, div_eq_mul_inv]
  exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hα (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.inv hβ)
end Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut
