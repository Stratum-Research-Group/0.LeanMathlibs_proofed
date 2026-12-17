import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MinimalGeneratorsAppend
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {R ξ : Subalgebra k K}

theorem isUnitIn_div_monomials_of_mem_spec (hS : RegularParameterProperties k) {π : IdealSheaf k K} (C : LogCoordinates R (π R)) (hR : IsEssentiallyFiniteType R) (hsnc : IsSimpleNormalCrossings C)
    (hξ : ξ ∈ spec R) (hcl : ∀ i, (C.e i : K) ∈ closureIdeal ξ R) :
    ∀ a ∈ monomials π R, ∀ b ∈ monomials π R, IsUnitIn ξ (a / b) → IsUnitIn R (a / b) := by
  intro a ha b hb hab
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  obtain ⟨α, hα⟩ := hS.mono C hR hsnc a ha.1 ha.2.1 ha.2.2
  obtain ⟨β, hβ⟩ := hS.mono C hR hsnc b hb.1 hb.2.1 hb.2.2
  have he0 : ∀ i, (C.e i : K) ≠ 0 := fun i => (C.e i).ne_zero
  have hEa0 : (∏ i, (C.e i : K) ^ α i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (he0 i)
  have hEb0 : (∏ i, (C.e i : K) ^ β i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (he0 i)
  have hEE : IsUnitIn ξ ((∏ i, (C.e i : K) ^ α i) / ∏ i, (C.e i : K) ^ β i) := by
    have e : (∏ i, (C.e i : K) ^ α i) / (∏ i, (C.e i : K) ^ β i) =
        (a / b) * (b / ∏ i, (C.e i : K) ^ β i) * (a / ∏ i, (C.e i : K) ^ α i)⁻¹ := by
      field_simp [ha.2.1, hb.2.1]
    rw [e]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul hab (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono hRξ hβ))
      (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.inv (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono hRξ hα))
  have hδ : ∀ i, α i = β i := by
    intro i
    by_contra hne
    obtain ⟨ξi, hξi, hcli, hui, -, -⟩ := hS.face C hR hsnc {i} ∅
    have hRξi : R ≤ ξi := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξi
    have hle : ξ ≤ ξi := by
      apply le_of_closureIdeal_subset hξ hξi
      rw [hcli]
      apply spanIn_subset_closureIdeal hξ
      rintro _ (⟨j, hj, rfl⟩ | ⟨l, hl, -⟩)
      · simp at hj
        subst hj
        exact hcl _
      · simp at hl
    have h1 : IsUnitIn ξi ((∏ i, (C.e i : K) ^ α i) / ∏ i, (C.e i : K) ^ β i) :=
      Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono hle hEE
    have e2 : (∏ i, (C.e i : K) ^ α i) / (∏ i, (C.e i : K) ^ β i) =
        ∏ j, (C.e j : K) ^ ((α j : ℤ) - β j) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [zpow_sub₀ (he0 j), zpow_natCast, zpow_natCast]
    rw [e2, Fintype.prod_eq_mul_prod_compl i] at h1
    have h2 : IsUnitIn ξi (∏ j ∈ {i}ᶜ, (C.e j : K) ^ ((α j : ℤ) - β j)) :=
      isUnitIn_prod _ _ fun j hj => isUnitIn_zpow (hui j (Finset.mem_compl.1 hj)) _
    have h3 := isUnitIn_of_mul_isUnitIn h1 h2
    have h4 : IsUnitIn ξi (C.e i) := isUnitIn_of_zpow (hRξi (hcl i).1) (by omega) h3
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
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul hα (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.inv hβ)
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
