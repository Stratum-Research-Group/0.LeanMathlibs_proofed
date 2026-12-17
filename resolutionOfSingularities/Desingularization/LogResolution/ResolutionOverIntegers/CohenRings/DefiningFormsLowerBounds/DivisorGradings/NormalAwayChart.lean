import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.AwayChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SncLocusTorusStable
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackBoundaryIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalPullbackBoundaryIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {s : Fin e → Λ} {φ : Λ →+* Λ}
  {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.mem_away_of_mem_spanIn {B : Subalgebra Λ K} {T : Set K} {h : K} (hT : T ⊆ away B h) {x : K}
    (hx : x ∈ spanIn B T) : x ∈ away B h := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem z hz => exact hT hz
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => exact mul_mem (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away B h r.2) ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization.exists_isUnitIn_isNormalAffineChart_away (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) {B : Subalgebra Λ K} (hfg : B.FG) (hfr : IsFractionField B) {R : Subalgebra Λ K} (hR : R ∈ spec B)
    (hN : IsNormal R) : ∃ h ∈ B, IsUnitIn R h ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away B h) := by
  classical
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hFrobeniusLiftBase
  obtain ⟨hNc, T, hTf, hNormEqSpan⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hFrobeniusLiftBase hFN hfg hfr
  have hBR : B ≤ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR
  have hLO := (hb.spec_iff.1 hR).2
  have hTR : ∀ t ∈ T, t ∈ R := by
    intro t ht
    have htN : t ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B := by
      rw [← SetLike.mem_coe, hNormEqSpan]; exact Submodule.subset_span ht
    have hint : IsIntegral B t := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.mem_normalization_iff.1 htN
    apply hN
    exact hb.normal_val.2 fun O hO hRO => hb.normal_val.1 hint O hO (hBR.trans hRO)
  have hden : ∀ t ∈ T, ∃ a ∈ B, ∃ b ∈ B, IsUnitIn R b ∧ t = a / b := fun t ht => hLO.2 t (hTR t ht)
  choose! a ha b hbB hbu hab using hden
  let s := hTf.toFinset
  let h : K := ∏ t ∈ s, b t
  have hhB : h ∈ B := prod_mem fun t ht => hbB t (hTf.mem_toFinset.1 ht)
  have hhu : IsUnitIn R h := by
    refine Finset.prod_induction _ (fun x => IsUnitIn R x) (fun x y hx hy => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul hx hy)
      ⟨one_mem R, one_ne_zero, by simp⟩ fun t ht => hbu t (hTf.mem_toFinset.1 ht)
  have hTa : T ⊆ away B h := by
    intro t ht
    have hts : t ∈ s := hTf.mem_toFinset.2 ht
    have hsplit : b t * ∏ x ∈ s.erase t, b x = h := Finset.mul_prod_erase s b hts
    have hrest : ∏ x ∈ s.erase t, b x ∈ B := prod_mem fun x hx => hbB x (hTf.mem_toFinset.1 (Finset.mem_of_mem_erase hx))
    have hb0 : b t ≠ 0 := (hbu t ht).2.1
    have e : t = a t * (∏ x ∈ s.erase t, b x) * h⁻¹ := by
      have hne : ∏ x ∈ s.erase t, b x ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hsplit; exact hhu.2.1 hsplit.symm
      rw [← hsplit]; conv_lhs => rw [hab t ht]
      field_simp
    rw [e]
    exact mul_mem (mul_mem (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away B h (ha t ht)) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away B h hrest))
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away B h)
  have hNa : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B ≤ away B h := by
    intro x hx
    rw [← SetLike.mem_coe, hNormEqSpan] at hx
    exact mem_away_of_mem_spanIn hTa hx
  have hBN : B ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B := fun x hx =>
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.mem_normalization_iff.2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : B)))
  have heq : away B h = away (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B) h := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.union_subset (fun x hx => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away _ h (hBN hx))
        (by rintro _ rfl; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away _ h))
    · exact Algebra.adjoin_le (Set.union_subset (fun x hx => hNa hx)
        (by rintro _ rfl; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away _ h))
  refine ⟨h, hhB, hhu, ?_⟩
  rw [heq]
  exact (hb.away_chart hNc (hBN hhB) hhu.2.1).1
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVarietyLocalization
