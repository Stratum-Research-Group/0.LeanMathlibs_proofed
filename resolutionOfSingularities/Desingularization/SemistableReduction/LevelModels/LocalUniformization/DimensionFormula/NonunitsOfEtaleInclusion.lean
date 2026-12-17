import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartResidueDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LocalizationAtUnits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts IsLocalRing
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem nonunitsIn_subset_span_of_isEtaleInclusion (hB : SpecLocalizationProperties vk) {P A R : Subalgebra vk.integer K} (hPA : P ≤ A) (hEt : IsEtaleInclusion P A hPA) (hA : IsAffineChart A)
    (hR : R ∈ spec A) : nonunitsIn R ⊆ span R {x | x ∈ P ∧ x ∈ nonunitsIn R} := by
  classical
  have hAR : A ≤ R := LogChartsNearGoodPoints.le_of_mem_spec hB hR
  obtain ⟨p, hp, -, -, hLoc⟩ := hB.atPrime hAR hR
  have hPR : P ≤ R := hPA.trans hAR
  obtain ⟨hloc, -, -, -, -, -, hEssFiniteType⟩ := hB.pt ⟨A, hA, hR⟩
  have : IsLocalRing R := hB.loc_iff.1 hloc
  let _ : Algebra P A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  let _ : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  let _ : Algebra P R := (Subalgebra.inclusion hPR).toRingHom.toAlgebra
  have : IsScalarTower P A R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower vk.integer P R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale P A := hEt
  have : IsLocalization.AtPrime R p := hLoc
  have : Algebra.FormallyUnramified A R := Algebra.FormallyUnramified.of_isLocalization p.primeCompl
  have : Algebra.FormallyUnramified P R := Algebra.FormallyUnramified.comp P A R
  set q : Ideal P := (maximalIdeal R).comap (algebraMap P R) with hqdef
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have memq : ∀ b : P, b ∈ q ↔ ¬ IsUnitIn R (b : K) := by
    intro b
    rw [hqdef, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
    rfl
  have hunit : ∀ y : q.primeCompl, IsUnit (algebraMap P R y) := by
    intro y
    have h1 : ¬ (y : P) ∈ q := y.2
    rw [memq, not_not] at h1
    rw [← hB.isU_iff]; exact h1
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
    Algebra.FormallyUnramified.of_restrictScalars P (Localization.AtPrime q) R
  have hmap := Algebra.FormallyUnramified.map_maximalIdeal (R := Localization.AtPrime q) (S := R)
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q), Ideal.map_map,
    ← IsScalarTower.algebraMap_eq] at hmap
  intro x hx
  have hT : {x | x ∈ P ∧ x ∈ nonunitsIn R} ⊆ (R : Set K) := fun z hz => hPR hz.1
  have hxm : (⟨x, hx.1⟩ : R) ∈ maximalIdeal R := by
    rw [mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]; exact hx.2
  rw [← hmap] at hxm
  rw [LogChartsNearGoodPoints.mem_span_iff hT hx.1]
  refine (Ideal.map_le_iff_le_comap.2 ?_) hxm
  intro b hb
  rw [Ideal.mem_comap]
  apply Ideal.subset_span
  exact ⟨b.2, hPR b.2, (memq b).1 hb⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LocalizationAtUnits
