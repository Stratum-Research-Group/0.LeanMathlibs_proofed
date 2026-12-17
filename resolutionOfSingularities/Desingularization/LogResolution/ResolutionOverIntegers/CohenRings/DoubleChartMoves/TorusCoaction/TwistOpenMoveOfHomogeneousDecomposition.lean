import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.CharacterTwistPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.RingHomOfIntegralTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ValuationBoundOfCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open MvPowerSeries
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

namespace TwistCoefficientSums

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistCoefficientSums.hasValue_unique (Vp : PerfectCompleteValuation p O) {kb K : Type u} [Field kb] [Field K] [Algebra kb K]
    (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) {f : K} {c c' : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c') : c = c' := by
  have hdom := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfChartPoint.isDomain Vp
  obtain ⟨h1, e1⟩ := h
  obtain ⟨h2, e2⟩ := h'
  apply IsFractionRing.injective O (FractionRing O)
  rw [← e1, ← e2]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistCoefficientSums.prod_fin_cast_zpow {N j : ℕ} (h : N = j) (g : Fin j → Oˣ) (w : Fin j → ℤ) :
    (∏ i : Fin N, g (Fin.cast h i) ^ w (Fin.cast h i)) = ∏ b, g b ^ w b := by
  subst h; simp

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistCoefficientSums.coeff_sum_C_mul_map {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (A : Subalgebra kb K) {σ ι : Type}
    (s : Finset ι) (u : ι → A) (T : ι → MvPowerSeries σ ℤ) (d : σ →₀ ℕ) :
    coeff d (∑ w ∈ s, C (u w : K) * map (Int.castRingHom K) (T w)) =
      ((∑ w ∈ s, u w * ((coeff d (T w) : ℤ) : A) : A) : K) := by
  simp [map_sum, coeff_C_mul, coeff_map]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistCoefficientSums.coeff_sum_C_ringHom_mul_map {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (A : Subalgebra kb K) {σ ι : Type}
    (τO : A →+* O) (s : Finset ι) (u : ι → A) (T : ι → MvPowerSeries σ ℤ) (d : σ →₀ ℕ) :
    coeff d (∑ w ∈ s, C (τO (u w)) * map (Int.castRingHom O) (T w)) =
      τO (∑ w ∈ s, u w * ((coeff d (T w) : ℤ) : A)) := by
  simp [map_sum, coeff_C_mul, coeff_map]

end TwistCoefficientSums

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistCoefficientSums in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.twistIsOpenMove_of_homogeneousDecompositionInInvariant {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] (h0 : HomogeneousDecompositionInInvariant.{u}) (h5 : TorusPresentationEqTorusSeries.{u}) (h6 : EvalTorusSeriesEqCharacter O) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TwistIsOpenMove Vp Λ kb := by
  intro red nt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V r₀ KY _ _ Y tor a ζ ζ' g htor hg hζ hζ' htw
  obtain ⟨τO, hτO⟩ := existsRingHomOfIntegralTiltPoint Vp kb KY ζ.1 (Y.A a) hζ
  obtain ⟨τO', hτO'⟩ := existsRingHomOfIntegralTiltPoint Vp kb KY ζ'.1 (Y.A a) hζ'
  obtain ⟨h, hτ⟩ := h5 kb KY Y.FY.G tor htor
  have dec : ∀ f ∈ Y.A a, ∃ (s : Finset (Fin (l + TD.r) → ℤ)) (u : (Fin (l + TD.r) → ℤ) → Y.A a),
      (∀ w, (u w : KY) ∈ Y.FY.G.pc w) ∧ f = ∑ w ∈ s, (u w : KY) ∧
      tor.τ f = ∑ w ∈ s, C (u w : KY) * map (Int.castRingHom KY) (torusCharacterSeries (fun i => w (Fin.cast h i))) := by
    intro f hf
    obtain ⟨s, fw, hfw, hfs⟩ := h0 kb KY Y.FY.G (Y.A a) (Y.inv a) f hf
    refine ⟨s, fun w => ⟨fw w, (hfw w).1⟩, fun w => (hfw w).2, hfs, ?_⟩
    rw [hfs, map_sum]
    exact Finset.sum_congr rfl fun w _ => hτ w (fw w) (hfw w).2
  refine ⟨fun x hx => (hτO ⟨x, hx⟩).1, fun x hx => (hτO' ⟨x, hx⟩).1, ?_, ?_⟩
  · intro f hf d
    obtain ⟨s, u, -, -, hτf⟩ := dec f hf
    rw [hτf, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistCoefficientSums.coeff_sum_C_mul_map]
    exact SetLike.coe_mem _
  · have hav : ∀ i, Vp.v ((g (Fin.cast h i) : O) - 1) < 1 := fun i => hg _
    obtain ⟨ψ, hψ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.exists_isPowerSeriesEval Vp _ hav
    refine ⟨_, ψ, hav, hψ, ?_⟩
    intro f hf
    obtain ⟨s, u, hpc, hfs, hτf⟩ := dec f hf
    refine ⟨∑ w ∈ s, C (τO (u w)) * map (Int.castRingHom O) (torusCharacterSeries (fun i => w (Fin.cast h i))), ?_, ?_⟩
    · intro d hd
      obtain ⟨hy, ey⟩ := hτO (∑ w ∈ s, u w * ((coeff d (torusCharacterSeries (fun i => w (Fin.cast h i))) : ℤ) : Y.A a))
      have e1 : (⟨coeff d (tor.τ f), hd⟩ : ζ.1.R) = ⟨_, hy⟩ := Subtype.ext (show coeff d (tor.τ f) = _ by rw [hτf, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistCoefficientSums.coeff_sum_C_mul_map])
      rw [e1, ey, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistCoefficientSums.coeff_sum_C_ringHom_mul_map]
    · intro hf'
      obtain ⟨hy, ey⟩ := hτO' ⟨f, hf⟩
      rw [show (⟨f, hf'⟩ : ζ'.1.R) = ⟨_, hy⟩ from rfl, ey]
      congr 1
      have hfA : (⟨f, hf⟩ : Y.A a) = ∑ w ∈ s, u w := Subtype.ext (by simp [hfs])
      rw [hfA, map_sum, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_mul, hψ.2.1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistCoefficientSums.hasValue_unique Vp ζ'.1 (hτO' (u w)) (htw w (u w) _ (hpc w) (hτO (u w))),
        h6 ψ (fun i => g (Fin.cast h i)) (fun i => hψ.1 i) hψ.2.1]
      simp only [character, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistCoefficientSums.prod_fin_cast_zpow h g w]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
