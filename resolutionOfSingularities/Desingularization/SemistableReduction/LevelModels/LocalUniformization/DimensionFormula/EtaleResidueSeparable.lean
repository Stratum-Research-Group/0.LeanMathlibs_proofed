import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FormallyUnramifiedAtPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ResidueSeparability
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts IsLocalRing Polynomial
universe u

theorem exists_common_denominator_coeff {κ : Type*} [Field κ] (M : Subring κ) (ν : κ[X])
    (hν : ∀ i, ν.coeff i ∈ Subfield.closure (M : Set κ)) :
    ∃ D ∈ M, D ≠ 0 ∧ ∀ i, D * ν.coeff i ∈ M := by
  classical
  have key : ∀ s : Finset ℕ, ∃ D ∈ M, D ≠ 0 ∧ ∀ i ∈ s, D * ν.coeff i ∈ M := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, M.one_mem, one_ne_zero, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, hD0, hs⟩ := ih
      obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.1 (hν j)
      rw [Subring.closure_eq] at ha hb
      by_cases hb0 : b = 0
      · refine ⟨D, hD, hD0, ?_⟩
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [← hab, hb0, div_zero, mul_zero]; exact M.zero_mem
        · exact hs i hi
      · refine ⟨D * b, M.mul_mem hD hb, mul_ne_zero hD0 hb0, ?_⟩
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · have : D * b * ν.coeff i = D * a := by rw [← hab]; field_simp
          rw [this]; exact M.mul_mem hD ha
        · rw [mul_comm D b, mul_assoc]; exact M.mul_mem hb (hs i hi)
  obtain ⟨D, hD, hD0, hs⟩ := key ν.support
  refine ⟨D, hD, hD0, fun i => ?_⟩
  by_cases hi : i ∈ ν.support
  · exact hs i hi
  · rw [Polynomial.notMem_support_iff.1 hi, mul_zero]; exact M.zero_mem

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

set_option maxHeartbeats 600000 in
theorem exists_separable_polynomial_residueField_of_isEtaleInclusion (hB : SpecLocalizationProperties vk) {P A R : Subalgebra vk.integer K} (hPA : P ≤ A) (hAR : A ≤ R)
    (hEt : IsEtaleInclusion P A hPA) (hA : IsAffineChart A) (hR : R ∈ spec A) [IsLocalRing R]
    (T : Subfield (ResidueField R))
    (hT : ∀ a : P, residue R (Subalgebra.inclusion (hPA.trans hAR) a) ∈ T) (z : ResidueField R) :
    ∃ ν : (ResidueField R)[X], (∀ i, ν.coeff i ∈ T) ∧ ν.eval z = 0 ∧ ν.derivative.eval z ≠ 0 := by
  classical
  let _ : Algebra P A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  have : Algebra.Etale P A := hEt
  let _ : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  let _ : Algebra P R := (Subalgebra.inclusion (hPA.trans hAR)).toRingHom.toAlgebra
  have : IsScalarTower P A R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower vk.integer P R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨p, hp, -, -, hloc⟩ := hB.atPrime hAR hR
  have := hloc
  have : Algebra.FormallyUnramified A R := Algebra.FormallyUnramified.of_isLocalization p.primeCompl
  have : Algebra.FormallyUnramified P R := Algebra.FormallyUnramified.comp P A R
  obtain ⟨-, -, -, -, -, -, hEssFiniteType⟩ := hB.pt ⟨A, hA, hR⟩
  set q : Ideal P := (maximalIdeal R).comap (algebraMap P R) with hqdef
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have hunit : ∀ y : q.primeCompl, IsUnit (algebraMap P R y) := by
    intro y
    have h1 : ¬ (y : P) ∈ (maximalIdeal R).comap (algebraMap P R) := y.2
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, not_not] at h1
    exact h1
  let _ : Algebra (Localization.AtPrime q) R :=
    (IsLocalization.lift (M := q.primeCompl) (S := Localization.AtPrime q) hunit).toAlgebra
  have : IsScalarTower P (Localization.AtPrime q) R :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq hunit x).symm)
  have : IsScalarTower vk.integer (Localization.AtPrime q) R := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply vk.integer P (Localization.AtPrime q), ← IsScalarTower.algebraMap_apply]
    rfl
  have : IsLocalHom (algebraMap (Localization.AtPrime q) R) := by
    constructor
    intro z hz
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
    have h1 : algebraMap (Localization.AtPrime q) R (IsLocalization.mk' (Localization.AtPrime q) a s) =
        algebraMap P R a * ↑(hunit s).unit⁻¹ := IsLocalization.lift_mk' hunit a s
    rw [h1] at hz
    have ha : IsUnit (algebraMap P R a) := by
      have := hz.mul (hunit s).unit.isUnit
      rwa [mul_assoc, Units.inv_mul, mul_one] at this
    rw [IsLocalization.AtPrime.isUnit_mk'_iff]
    intro hq
    have hq' : a ∈ q := hq
    rw [hqdef, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff] at hq'
    exact hq' ha
  have : Algebra.EssFiniteType (Localization.AtPrime q) R := Algebra.EssFiniteType.of_comp vk.integer _ _
  have : Algebra.FormallyUnramified (Localization.AtPrime q) R :=
    Algebra.FormallyUnramified.of_restrictScalars P _ _
  have hsep : Algebra.IsSeparable (ResidueField (Localization.AtPrime q)) (ResidueField R) :=
    inferInstance
  have hz : (minpoly (ResidueField (Localization.AtPrime q)) z).Separable :=
    Algebra.IsSeparable.isSeparable _ z
  refine ⟨(minpoly (ResidueField (Localization.AtPrime q)) z).map
    (algebraMap (ResidueField (Localization.AtPrime q)) (ResidueField R)), ?_, ?_, ?_⟩
  · intro i
    rw [coeff_map]
    obtain ⟨w, hw⟩ := residue_surjective ((minpoly (ResidueField (Localization.AtPrime q)) z).coeff i)
    rw [← hw]
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl w
    rw [ResidueField.algebraMap_residue]
    have h1 : algebraMap (Localization.AtPrime q) R (IsLocalization.mk' (Localization.AtPrime q) a s) =
        algebraMap P R a * ↑(hunit s).unit⁻¹ := IsLocalization.lift_mk' hunit a s
    rw [h1, map_mul, map_units_inv, IsUnit.unit_spec]
    exact T.mul_mem (hT a) (T.inv_mem (hT s))
  · rw [eval_map, ← aeval_def, minpoly.aeval]
  · rw [derivative_map, eval_map, ← aeval_def]
    exact hz.aeval_derivative_ne_zero (minpoly.aeval _ z)

end

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ResidueSeparability
