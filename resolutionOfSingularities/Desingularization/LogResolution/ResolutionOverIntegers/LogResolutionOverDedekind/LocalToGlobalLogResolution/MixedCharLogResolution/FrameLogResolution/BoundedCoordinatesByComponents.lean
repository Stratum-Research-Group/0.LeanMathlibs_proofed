import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundedLocalCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

def coordinateOfIndex {R : Type*} [One R] {s m : ℕ} (z : Fin s → R) (τ : Fin m → Option (Fin s)) (i : Fin m) : R :=
  match τ i with
  | none => 1
  | some j => z j

def HasBoundedCoordinatesIndexedByComponents (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ →
    ∃ B : ℕ, ∀ (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c) (e : ℕ) (P : Ideal (c.blowupChart e)) [P.IsPrime],
      c.quotientCoordinate e ∈ P → (∃ hπ : c.π₀ ∈ c.blowupChart e, (⟨c.π₀, hπ⟩ : c.blowupChart e) ∈ P) →
      ∀ (Q : Ideal (c.fractionChart ⧸ saturationKernelIdeal c.A c.fractionChart c.f c.g)) [Q.IsPrime],
        Q.comap (Ideal.Quotient.mk (saturationKernelIdeal c.A c.fractionChart c.f c.g)) =
          P.comap (Subalgebra.inclusion (c.fractionChart_le_blowupChart e)) →
      ∃ (r s : ℕ) (x : Fin r → c.fractionChart) (z : Fin s → c.fractionChart) (τ : Fin h.m → Option (Fin s)) (γ α : Fin r → ℕ)
        (b : Fin h.m → Fin r → ℕ),
        (∀ l, 1 ≤ α l) ∧ (∀ l, α l ≤ B * γ l) ∧ (∀ i l, b i l ≤ B * γ l) ∧
        IsRegularLocalRing (Localization.AtPrime Q) ∧
        IsPartOfRegularSystemOfParameters (Localization.AtPrime Q)
          (Fin.append (fun l => quotientStalkImage _ Q (x l)) (fun j => quotientStalkImage _ Q (z j))) ∧
        Ideal.span {quotientStalkImage _ Q (⟨c.g, c.chartRing_le_fractionChart hc.unitGenerator_mem_chartRing⟩ : c.fractionChart)} = Ideal.span {∏ l, quotientStalkImage _ Q (x l) ^ γ l} ∧
        Ideal.span {quotientStalkImage _ Q (⟨c.π₀, c.chartRing_le_fractionChart hc.πA⟩ : c.fractionChart)} = Ideal.span {∏ l, quotientStalkImage _ Q (x l) ^ α l} ∧
        ∀ i, Ideal.span {quotientStalkImage _ Q (⟨c.fs i, c.chartRing_le_fractionChart (hc.fsA i)⟩ : c.fractionChart)} =
          Ideal.span {(∏ l, quotientStalkImage _ Q (x l) ^ b i l) * quotientStalkImage _ Q (coordinateOfIndex z τ i)}

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

def HasUniformBoundedCoordinatesOfDisjoint (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ → (∀ i j : Fin h.m, i ≠ j → Disjoint (h.D i.succ) (h.D j.succ)) →
    ∃ N : ℕ, ∀ (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c) (e : ℕ) (P : Ideal (c.blowupChart e)) [P.IsPrime],
      c.quotientCoordinate e ∈ P → (∃ hπ : c.π₀ ∈ c.blowupChart e, (⟨c.π₀, hπ⟩ : c.blowupChart e) ∈ P) →
      ∀ (Q : Ideal (c.fractionChart ⧸ saturationKernelIdeal c.A c.fractionChart c.f c.g)) [Q.IsPrime],
        Q.comap (Ideal.Quotient.mk (saturationKernelIdeal c.A c.fractionChart c.f c.g)) =
          P.comap (Subalgebra.inclusion (c.fractionChart_le_blowupChart e)) →
      ∃ (r s : ℕ) (x : Fin r → c.fractionChart) (y : Fin h.m → c.fractionChart) (σ : Fin s ↪ Fin h.m) (γ α : Fin r → ℕ)
        (b : Fin h.m → Fin r → ℕ),
        (∀ i, i ∉ Set.range σ → y i = 1) ∧ (∀ l, 1 ≤ α l) ∧ (∀ l, 1 ≤ γ l) ∧ (∀ l, α l ≤ N) ∧
        (∀ i l, b i l ≤ N) ∧
        IsRegularLocalRing (Localization.AtPrime Q) ∧
        IsPartOfRegularSystemOfParameters (Localization.AtPrime Q)
          (Fin.append (fun l => quotientStalkImage _ Q (x l)) (fun j => quotientStalkImage _ Q (y (σ j)))) ∧
        Ideal.span {quotientStalkImage _ Q (⟨c.g, c.chartRing_le_fractionChart hc.unitGenerator_mem_chartRing⟩ : c.fractionChart)} = Ideal.span {∏ l, quotientStalkImage _ Q (x l) ^ γ l} ∧
        Ideal.span {quotientStalkImage _ Q (⟨c.π₀, c.chartRing_le_fractionChart hc.πA⟩ : c.fractionChart)} = Ideal.span {∏ l, quotientStalkImage _ Q (x l) ^ α l} ∧
        ∀ i, Ideal.span {quotientStalkImage _ Q (⟨c.fs i, c.chartRing_le_fractionChart (hc.fsA i)⟩ : c.fractionChart)} =
          Ideal.span {(∏ l, quotientStalkImage _ Q (x l) ^ b i l) * quotientStalkImage _ Q (y i)}

theorem hasBoundedLocalCoordinatesOfDisjoint_of_uniform (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (H : HasUniformBoundedCoordinatesOfDisjoint.{u} p) : HasBoundedLocalCoordinatesOfDisjoint.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy hdis
  obtain ⟨N, hN⟩ := H K h j0 MM JJ hy hdis
  refine ⟨N, ?_⟩
  intro c hc e P hP hu hπ Q hQ hQc
  obtain ⟨r, s, x, y, σ, γ, α, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hN c hc e P hu hπ Q hQc
  have hle : ∀ l, N ≤ N * γ l := fun l => Nat.le_mul_of_pos_right _ (h3 l)
  exact ⟨r, s, x, y, σ, γ, α, b, h1, h2, fun l => (h4 l).trans (hle l), fun i l => (h5 i l).trans (hle l),
    h6, h7, h8, h9, h10⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
