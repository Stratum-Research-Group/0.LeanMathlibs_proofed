import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfTubePoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.RingHomLiftOnProductChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LiftsOfBoundaryTubePoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryNormOnUntilt
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves (le_localizationAt coe_ne_zero_of_not_mem mem_localizationAt)

universe u

namespace ProductChartLift

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.toFun_one_add_of_lt_one {k K : Type u} [CommRing k] [Field K] [Algebra k K] (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R)
    (h : w.v x < 1) : w.v (1 + x) = 1 := by
  have h1R : (1 : K) ∈ w.R := w.R.one_mem
  have hm1 : w.v (-1) = 1 := by
    have e := w.mul (-1) (w.R.neg_mem h1R) (-1) (w.R.neg_mem h1R)
    rw [neg_one_mul, neg_neg, w.one] at e
    have h0 := w.nonneg (-1)
    nlinarith
  have hneg : w.v (-x) = w.v x := by
    have e := w.mul (-1) (w.R.neg_mem h1R) x hx
    rw [hm1, one_mul, neg_one_mul] at e
    exact e
  apply le_antisymm
  · have := w.add 1 h1R x hx
    rw [w.one] at this
    exact this.trans (max_le le_rfl h.le)
  · have := w.add (1 + x) (w.R.add_mem h1R hx) (-x) (w.R.neg_mem hx)
    rw [add_neg_cancel_right, w.one, hneg] at this
    rcases le_or_gt 1 (w.v (1 + x)) with h2 | h2
    · exact h2
    · exact absurd (this.trans_lt (max_lt h2 h)) (lt_irrefl 1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.mem_pullback_of_mem {k K : Type u} [CommRing k] [Field K] [Algebra k K] {X : PointSpace k K} {π : IdealSheaf k K}
    {R : Subalgebra k K} (hR : R ∈ X) {f : K} (hf : f ∈ π R) : f ∈ pullback X π R :=
  Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hf⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.residueMap_mul {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
    {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) {a b c : K} (ha : a ∈ ζ.R)
    (hb : b ∈ ζ.R) (hc : c ∈ ζ.R) (h : a * b = c) : ζ.η ⟨a, ha⟩ * ζ.η ⟨b, hb⟩ = ζ.η ⟨c, hc⟩ := by
  subst h; rw [← map_mul]; rfl

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j} (TD : TiltProductData Vp Λ kb red KV t j FV)
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.space_eq_spec : TD.T.Fb.X = spec TD.AAb := TD.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.compatible_of_mem_charts {D} (hD : D ∈ TD.T.ch) : IsDoubleChartOfTilt TD.AA TD.AAb TD.α TD.XA TD.XbA TD.eκ D :=
  TD.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 D hD
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.le_tiltAffineRing {D} (hD : D ∈ TD.T.ch) : TD.AAb ≤ D.Rb := by
  obtain ⟨⟨-, hb, -, -, -, h, -⟩, -⟩ := compatible_of_mem_charts TD hD
  rw [h]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.exists_isChartLift_iff_exists_isChartForm : ∀ D ∈ TD.T.ch, ∀ D' ∈ TD.T.ch, ∀ (P : UntiltPoint Vp Λ TD.Kh t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb TD.Kb),
    D'.Corresponds Vp P τP → ((∃ j, D.IsChartLift Vp P j) ↔ (∃ τ, D.IsChartForm Vp τP τ)) :=
  TD.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.exists_tiltPoint_liesOver_of_mem_boundaryTube [CharP kb p] (hAC : MonicPolynomialsHaveRoots Vp) (hF1 : BoundedSeminormsArePullbacks Vp kb) {w : LocalSeminorm kb TD.Kb}
    (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube TD.T.Fb TD.T.Fb.X) : ∃ τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb TD.Kb, τ.LiesOver w := by
  have : FaithfulSMul kb TD.Kb := (faithfulSMul_iff_algebraMap_injective kb _).2 (algebraMap kb _).injective
  obtain ⟨h1, h2, R, hR, hc⟩ := hw
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsTiltPointOfTubePoint Vp kb hAC hF1 TD.Kb _ TD.T.Fb w ⟨h1, h2, R, hR.1, hc⟩ fun a ha =>
    le_antisymm (w.triv a) (by
      have e := w.mul _ (w.R.algebraMap_mem a) _ (w.R.algebraMap_mem a⁻¹)
      rw [← map_mul, mul_inv_cancel₀ ha, map_one, w.one] at e
      nlinarith [w.triv a⁻¹, w.nonneg (algebraMap kb TD.Kb a)])
end

end ProductChartLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
