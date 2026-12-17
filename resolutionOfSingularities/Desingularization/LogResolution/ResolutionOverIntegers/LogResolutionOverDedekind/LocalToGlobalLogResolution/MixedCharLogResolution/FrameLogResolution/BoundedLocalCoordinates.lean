import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DisjointedDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

def HasBoundedLocalCoordinates (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) : Prop :=
    ∃ B : ℕ, ∀ (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c) (e : ℕ) (P : Ideal (c.blowupChart e)) [P.IsPrime],
      c.quotientCoordinate e ∈ P → (∃ hπ : c.π₀ ∈ c.blowupChart e, (⟨c.π₀, hπ⟩ : c.blowupChart e) ∈ P) →
      ∀ (Q : Ideal (c.fractionChart ⧸ saturationKernelIdeal c.A c.fractionChart c.f c.g)) [Q.IsPrime],
        Q.comap (Ideal.Quotient.mk (saturationKernelIdeal c.A c.fractionChart c.f c.g)) =
          P.comap (Subalgebra.inclusion (c.fractionChart_le_blowupChart e)) →
      ∃ (r s : ℕ) (x : Fin r → c.fractionChart) (y : Fin h.m → c.fractionChart) (σ : Fin s ↪ Fin h.m) (γ α : Fin r → ℕ)
        (b : Fin h.m → Fin r → ℕ),
        (∀ i, i ∉ Set.range σ → y i = 1) ∧ (∀ l, 1 ≤ α l) ∧ (∀ l, α l ≤ B * γ l) ∧
        (∀ i l, b i l ≤ B * γ l) ∧
        IsRegularLocalRing (Localization.AtPrime Q) ∧
        IsPartOfRegularSystemOfParameters (Localization.AtPrime Q)
          (Fin.append (fun l => quotientStalkImage _ Q (x l)) (fun j => quotientStalkImage _ Q (y (σ j)))) ∧
        Ideal.span {quotientStalkImage _ Q (⟨c.g, c.chartRing_le_fractionChart hc.unitGenerator_mem_chartRing⟩ : c.fractionChart)} = Ideal.span {∏ l, quotientStalkImage _ Q (x l) ^ γ l} ∧
        Ideal.span {quotientStalkImage _ Q (⟨c.π₀, c.chartRing_le_fractionChart hc.πA⟩ : c.fractionChart)} = Ideal.span {∏ l, quotientStalkImage _ Q (x l) ^ α l} ∧
        ∀ i, Ideal.span {quotientStalkImage _ Q (⟨c.fs i, c.chartRing_le_fractionChart (hc.fsA i)⟩ : c.fractionChart)} =
          Ideal.span {(∏ l, quotientStalkImage _ Q (x l) ^ b i l) * quotientStalkImage _ Q (y i)}

end

def HasBoundedLocalCoordinatesOfDisjoint (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ → (∀ i j : Fin h.m, i ≠ j → Disjoint (h.D i.succ) (h.D j.succ)) → HasBoundedLocalCoordinates h MM

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem isSncWithDivisors_normalizedBlowup_of_hasBoundedLocalCoordinates (hC : ExistsFiniteChartCover.{u} p) (hK : SncAtNormalizedChartPoints.{u} p) {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] {j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH}
    {JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hy : BlowupHypotheses h j0 MM JJ) (hH : HasBoundedLocalCoordinates h MM) :
    ∃ e₀ : ℕ, ∀ e, e₀ ≤ e → ∀ R' ∈ normalizedBlowup h.Wa (idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e)), R' ≤ h.O →
      (1 : K) ∉ pullback h.F.X h.F.π R' → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.F.X h.F.π) h.D R' := by
  obtain ⟨C, hCf, hCok, hcov⟩ := hC K h j0 MM JJ hy
  obtain ⟨B, hB⟩ := hH
  have hd : ∀ c ∈ C, ∃ d, IsSaturationExponent c d := fun c hc =>
    saturationBounded c.A c.S c.f c.g (hCok c hc).noeth (hCok c hc).sfin (hCok c hc).sA (hCok c hc).componentEquation_mem_chartRing
      (hCok c hc).unitGenerator_mem_chartRing (hCok c hc).g0
  choose! dc hdc using hd
  refine ⟨hCf.toFinset.sup dc + B + 1, fun e he R' hR' hRO hZ => ?_⟩
  obtain ⟨c, hcC, P, hP, hu, hπP, hspec, hdom⟩ := hcov e R' hR' hRO hZ
  have := hP
  have hc := hCok c hcC
  have hdle : dc c ≤ hCf.toFinset.sup dc := Finset.le_sup (hCf.mem_toFinset.2 hcC)
  set d := hCf.toFinset.sup dc with hd_def
  have hsat : IsSaturationExponent c d := (hdc c hcC).mono hdle hc.unitGenerator_mem_chartRing
  obtain ⟨Q, hQ, hQc⟩ := exists_isPrime_comap_quotient_mk_eq _ _ (saturationKernelIdeal_le_comap_of_quotientCoordinate_mem hc.sA hc.componentEquation_mem_chartRing hc.unitGenerator_mem_chartRing hc.g0 (by omega) hsat P hu)
  have := hQ
  obtain ⟨r, s, x, y, σ, γ, α, b, hy1, hα1, hαB, hbB, hreg, hrsp, hg, hπ, hf⟩ :=
    hB c hc e P hu hπP Q hQc
  have hBe : B ≤ e - d := by omega
  have hEL := extensionRegularAtPoint c.A c.S c.f c.g c.π₀ c.fs d e hc.noeth hc.sfin hc.sA hc.componentEquation_mem_chartRing hc.f0 hc.unitGenerator_mem_chartRing
    hc.g0 (by omega) hsat (c.fractionChart_le_blowupChart e) P (c.div_pow_mem_blowupChart e) hu Q hQc
    (⟨c.g, c.chartRing_le_fractionChart hc.unitGenerator_mem_chartRing⟩ : c.fractionChart) (⟨c.π₀, c.chartRing_le_fractionChart hc.πA⟩ : c.fractionChart)
    (fun i => (⟨c.fs i, c.chartRing_le_fractionChart (hc.fsA i)⟩ : c.fractionChart)) rfl rfl (fun _ => rfl) x y σ γ α b hy1
    (fun l => (hαB l).trans (Nat.mul_le_mul_right _ hBe))
    (fun i l => (hbB i l).trans (Nat.mul_le_mul_right _ hBe)) hreg hrsp hg hπ hf
  exact hK K h j0 MM JJ hy c hc e P hu hπP R' hR' hRO hZ hspec hdom r s x y σ γ α b hy1 hα1
    hEL.1 hEL.2.1 hEL.2.2.1 hEL.2.2.2.1 hEL.2.2.2.2

theorem isSncWithDivisors_of_disjointedDivisors {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] {h : ComponentSetting p K} {j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH}
    {JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hy : BlowupHypotheses h j0 MM JJ) (J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)
    (hR' : R' ∈ normalizedBlowup h.Wa J) (hZ : (1 : K) ∉ pullback h.F.X h.F.π R')
    (hs : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.F.X h.F.π) (disjointedDivisors h.D) R') : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.F.X h.F.π) h.D R' := by
  refine isSncWithDivisors_of_isSncAt_boundaryIdealWithDivisors _ (disjointedDivisors h.D) h.D (iUnion_disjointedDivisors h.D).symm R' hs.1 fun i => ?_
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hR'
  induction i using Fin.cases with
  | zero =>
    have h0 := hs.2 0
    rwa [disjointedDivisors_zero] at h0
  | succ i =>
    have hZ0 : (1 : K) ∉ pullback h.F.X h.F.π R₀ := fun h1 => hZ (pullback_subset_of_dominates _ _ hdom h1)
    intro O₁ h₁ O₂ h₂
    exact (hy.snc R₀ hR₀ hZ0).2 i ⟨h₁.1, hdom.1.trans h₁.2⟩ ⟨h₂.1, hdom.1.trans h₂.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors

theorem sncOnNormalizedBlowup_of_sncAtNormalizedChartPoints (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hC : ExistsFiniteChartCover.{u} p) (hH : HasBoundedLocalCoordinatesOfDisjoint.{u} p)
    (hK : SncAtNormalizedChartPoints.{u} p) : SncOnNormalizedBlowupOfTraceSnc.{u} p := by
  intro K _ _ _ h _ j0 MM JJ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have hy : BlowupHypotheses h j0 MM JJ := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hy' : BlowupHypotheses (withDisjointedDivisors h) j0 MM JJ := blowupHypotheses_withDisjointedDivisors hy
  obtain ⟨e₀, he⟩ := isSncWithDivisors_normalizedBlowup_of_hasBoundedLocalCoordinates hC hK (withDisjointedDivisors h) hy' (hH K (withDisjointedDivisors h) j0 MM JJ hy' (disjoint_withDisjointedDivisors_succ h))
  refine ⟨e₀, fun e he' R' hR' hRO hZ => ?_⟩
  have hR'' : R' ∈ normalizedBlowup (withDisjointedDivisors h).Wa (idealMul JJ (powAddDivisorIdeal JJ ((withDisjointedDivisors h).D 0) e)) := by
    rw [withDisjointedDivisors_divisors_zero]
    exact hR'
  exact isSncWithDivisors_of_disjointedDivisors hy _ R' hR' hZ (he e he' R' hR'' hRO hZ)

theorem sncOnNormalizedBlowup_of_sncAtLocalizationOfChart (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hC : ExistsFiniteChartCover.{u} p) (hH : HasBoundedLocalCoordinatesOfDisjoint.{u} p)
    (hL : SncAtLocalizationOfChart.{u} p) : SncOnNormalizedBlowupOfTraceSnc.{u} p :=
  sncOnNormalizedBlowup_of_sncAtNormalizedChartPoints p hC hH (sncAtNormalizedChartPoints_of_sncAtLocalizationOfChart p hL)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
