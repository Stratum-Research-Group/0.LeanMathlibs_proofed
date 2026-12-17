import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace LiftedSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.torsorCoordinate_pow_mem_and_one_mem_boundaryIdeal (D : DivisorConstructionData Λ p e t) {R' : Subalgebra Λ D.Hp.K} (hR' : R' ∈ D.Hp.F.X) :
    D.Tp ^ D.S.radiusExponent ∈ R' ∧ (IsUnitIn R' (D.Tp ^ D.S.radiusExponent) → (1 : D.Hp.K) ∈ D.Hp.F.π R') := by
  obtain ⟨-, -, hX, hπ, -, -, -, hu⟩ := D.isRadiusTorsorFrame
  have hR'' := hR'
  rw [hX] at hR''
  obtain ⟨A, m₁, m₂, hTorsorChart, hspec⟩ := hR''
  have huR := hu A m₁ m₂ hTorsorChart R' hspec
  obtain ⟨-, -, hAV, hm₁A, hm₂A, -, -, hgen⟩ := hTorsorChart
  have hAR : ∀ a ∈ A, algebraMap D.H.K D.Hp.K a ∈ R' := fun a ha =>
    algebraMap_mem_of_mem_spec_normalization (S := {algebraMap D.H.K D.Hp.K (m₂ / m₁) * D.Tp ^ D.S.radiusExponent,
      (algebraMap D.H.K D.Hp.K (m₂ / m₁) * D.Tp ^ D.S.radiusExponent)⁻¹}) rfl hspec ha
  have hL : IsLocalSubalgebra (comapBase (K := D.H.K) R') := isLocalSubalgebra_comapBase (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hspec).1
  obtain ⟨R0, ⟨hR0, hdom⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates hL (fun a ha => hAR a ha)
  have hR0X : R0 ∈ D.H.F.X := hAV hR0
  obtain ⟨hg1, hg2⟩ := hgen R0 hR0
  have hm₂R0 : m₂ ∈ R0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR0 hm₂A
  have hm₂U : IsUnitIn R0 m₂ := isUnitIn_of_one_mem_spanIn hm₂R0 (by rw [← hg2]; exact one_mem R0)
  have hm₂U' : IsUnitIn R' (algebraMap D.H.K D.Hp.K m₂) := isUnitIn_algebraMap_of_isUnitIn_comapBase (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mono hdom.1 hm₂U)
  have hm₁π : algebraMap D.H.K D.Hp.K m₁ ∈ D.Hp.F.π R' := by
    rw [hπ R' hR']
    apply Submodule.subset_span
    refine ⟨m₁, ⟨R0, hR0X, hdom, ?_⟩, rfl⟩
    apply Submodule.subset_span
    exact ⟨R0, hR0X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.dominates_refl R0, by rw [hg1]; exact Submodule.subset_span (Set.mem_singleton m₁)⟩
  have hm₁0 : m₁ ≠ 0 := by
    rintro rfl; apply huR.2.1; simp
  have h1 : algebraMap D.H.K D.Hp.K m₁ ≠ 0 := (map_ne_zero _).mpr hm₁0
  have h2 : algebraMap D.H.K D.Hp.K m₂ ≠ 0 := hm₂U'.2.1
  have he : D.Tp ^ D.S.radiusExponent = algebraMap D.H.K D.Hp.K (m₂ / m₁) * D.Tp ^ D.S.radiusExponent *
      algebraMap D.H.K D.Hp.K m₁ * (algebraMap D.H.K D.Hp.K m₂)⁻¹ := by
    rw [map_div₀]; field_simp
  refine ⟨?_, fun hT => ?_⟩
  · rw [he]; exact mul_mem (mul_mem huR.1 (hAR _ hm₁A)) hm₂U'.2.2
  · have ht : D.Tp ^ D.S.radiusExponent ≠ 0 := hT.2.1
    have hm₁U : IsUnitIn R' (algebraMap D.H.K D.Hp.K m₁) := by
      have e2 : algebraMap D.H.K D.Hp.K m₁ = D.Tp ^ D.S.radiusExponent * algebraMap D.H.K D.Hp.K m₂ *
          (algebraMap D.H.K D.Hp.K (m₂ / m₁) * D.Tp ^ D.S.radiusExponent)⁻¹ := by
        rw [map_div₀]; field_simp
      rw [e2]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul hT hm₂U') (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.inv huR)
    rw [hπ R' hR'] at hm₁π ⊢
    exact one_mem_spanIn_of_isUnitIn hm₁π hm₁U

end LiftedSeminorm

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] {e m : ℕ} {t : Fin m → Λ}

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.lifts_off_boundary (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (s : Fin e → Λ) (φ : Λ →+* Λ) :
    LiftOffBoundary Λ p κ red s t φ := by
  intro _ D P w₀ hw₀ w' hw' wHp hR hover
  obtain ⟨hTR, himp⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.torsorCoordinate_pow_mem_and_one_mem_boundaryIdeal D hR
  apply himp
  have hL : w₀ ∈ D.S.F.normSphere := D.nb.1 hw₀
  have hin : idealNorm D.S.F.X D.S.F.π w₀ = Real.exp (-1) := hL.2
  obtain ⟨-, -, -, -, hT⟩ := hw'
  have hne : w'.v (D.XT.T D.j) ^ D.S.radiusExponent ≠ 0 := by rw [hT, hin]; exact (Real.exp_pos _).ne'
  have hTj : D.XT.T D.j ∈ w'.R := mem_point_of_apply_ne_zero w' (fun h => hne (by
    rw [h, zero_pow]; unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.radiusExponent; omega))
  obtain ⟨-, -, hvv⟩ := hover
  have hmem : D.Tp ^ D.S.radiusExponent ∈ P.ξ := pow_mem (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.torsorCoordinate_mem P) _
  have h1 : wHp.v (D.Tp ^ D.S.radiusExponent) = w'.v (P.fiberResidueMap ⟨_, hmem⟩) := hvv ⟨_, hmem⟩ hTR
  have h2 : P.fiberResidueMap ⟨_, hmem⟩ = D.XT.T D.j ^ D.S.radiusExponent := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.pointResidue_torsorCoordinate P, ← map_pow]; congr 1
  rw [h2, apply_pow w' hTj] at h1
  exact isUnitIn_point_of_apply_ne_zero wHp hTR (by rw [h1]; exact hne)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
