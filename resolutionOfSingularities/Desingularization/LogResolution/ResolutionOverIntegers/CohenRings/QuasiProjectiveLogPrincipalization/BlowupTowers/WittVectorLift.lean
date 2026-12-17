import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TeichmullerApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.WittVectorRepresentatives
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra
universe u

namespace MonomialNormOnUnitBall
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.BaseRestriction
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → Λ}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.untiltIdealNorm_nonneg (W : PointSpace Λ K) (J : IdealSheaf Λ K) (X : UntiltPoint Vp Λ K t) : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J X :=
  Real.sSup_nonneg (by rintro t ⟨-, -, -, f, -, rfl⟩; exact valuation_nonneg X f)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.v_le_of_mem_span (hCy : UntiltFieldIsValued Vp) {X : UntiltPoint Vp Λ K t} {R : Subalgebra Λ K} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X R) {S : Set K}
    (hS : S ⊆ R) {c : ℝ} (hc0 : 0 ≤ c) (h : ∀ s ∈ S, X.seminorm s ≤ c) {f : K} (hf : f ∈ spanIn R S) : X.seminorm f ≤ c := by
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => rw [UntiltFieldNorm.seminorm_zero hCy X]; exact hc0
  | add y z hy' hz' hy hz =>
      exact le_trans (valuation_add_le_max hCy X (hc.1 (SeparatedCenters.mem_of_mem_spanIn hS hy')) (hc.1 (SeparatedCenters.mem_of_mem_spanIn hS hz')))
        (max_le hy hz)
  | smul r y hy' hy =>
      rw [Subalgebra.smul_def, smul_eq_mul, valuation_mul hCy X (hc.1 r.2) (hc.1 (SeparatedCenters.mem_of_mem_spanIn hS hy'))]
      exact le_trans (mul_le_of_le_one_left (valuation_nonneg X y) (hc.2 r r.2).1) hy

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.untiltIdealNorm_pullback (hCy : UntiltFieldIsValued Vp) {X0 V : PointSpace Λ K} (hsep : SeparatedCenters.IsSeparated X0) {J : IdealSheaf Λ K}
    (hJsub : ∀ R ∈ X0, J R ⊆ R) (hV : ∀ R ∈ V, ∃ R0 ∈ X0, Dominates R R0) (X : UntiltPoint Vp Λ K t)
    (hc : ∃ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X R) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback X0 J) X = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X0 J X := by
  obtain ⟨R1, hR1, hc1⟩ := hc
  obtain ⟨RX, hRX, hd1⟩ := hV R1 hR1
  have hcX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X RX := UntiltFieldNorm.isCenter_of_dominates hc1 hd1
  have bddB : BddAbove {t | ∃ R ∈ X0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X R ∧ ∃ f ∈ J R, t = X.seminorm f} := ⟨1, by
    rintro t ⟨R, hR, hcR, f, hf, rfl⟩; exact (hcR.2 f (hJsub R hR hf)).1⟩
  have gsub : ∀ R, {f | ∃ R'' ∈ X0, Dominates R R'' ∧ f ∈ J R''} ⊆ (R : Set K) := by
    rintro R f ⟨R'', hR'', hd'', hf⟩; exact hd''.1 (hJsub R'' hR'' hf)
  have bddA : BddAbove {t | ∃ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X R ∧ ∃ f ∈ pullback X0 J R, t = X.seminorm f} := ⟨1, by
    rintro t ⟨R, hR, hcR, f, hf, rfl⟩; exact (hcR.2 f (SeparatedCenters.mem_of_mem_spanIn (gsub R) hf)).1⟩
  apply le_antisymm
  · refine Real.sSup_le ?_ (untiltIdealNorm_nonneg X0 J X)
    rintro t ⟨R, hR, hcR, f, hf, rfl⟩
    refine v_le_of_mem_span hCy hcR (gsub R) (untiltIdealNorm_nonneg X0 J X) ?_ hf
    rintro y ⟨R'', hR'', hd'', hy⟩
    exact le_csSup bddB ⟨R'', hR'', UntiltFieldNorm.isCenter_of_dominates hcR hd'', y, hy, rfl⟩
  · refine Real.sSup_le ?_ (untiltIdealNorm_nonneg V (pullback X0 J) X)
    rintro t ⟨R, hR, hcR, f, hf, rfl⟩
    obtain rfl := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy hsep X hR hRX hcR hcX
    exact le_csSup bddA ⟨R1, hR1, hc1, f, Submodule.subset_span ⟨R, hR, hd1, hf⟩, rfl⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.mem_monomials_of_dominates (hCy : UntiltFieldIsValued Vp) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (X : UntiltPoint Vp Λ K t) {R R' RX : Subalgebra Λ K}
    (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X R') (hd : Dominates R' R) (hRX : RX ∈ F.X) (hdX : Dominates R RX) {t : K}
    (ht : t ∈ boundaryMonoid (frameBoundaryIdeal F) R) : t ∈ boundaryMonoid (frameBoundaryIdeal F) R' := by
  refine ⟨hd.1 ht.1, ht.2.1, ?_⟩
  show spanIn R' {f | ∃ Rx ∈ F.X, Dominates R' Rx ∧ f ∈ F.π Rx} ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {t}
  apply SeparatedCenters.spanIn_subset_radicalIn (hd.1 ht.1)
  rintro f ⟨Rx, hRx, hdx, hf⟩
  have c1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X Rx := UntiltFieldNorm.isCenter_of_dominates hc hdx
  have c2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X RX := UntiltFieldNorm.isCenter_of_dominates (UntiltFieldNorm.isCenter_of_dominates hc hd) hdX
  obtain rfl := UntiltFieldNorm.eq_of_isCenter_of_isSeparated hCy (SeparatedCenters.isSeparated_of_subset_isNormalVariety F.var subset_rfl) X hRx hRX c1 c2
  have hfR : f ∈ frameBoundaryIdeal F R := Submodule.subset_span ⟨Rx, hRx, hdX, hf⟩
  obtain ⟨hfR', n, hn⟩ := ht.2.2 hfR
  exact ⟨hd.1 hfR', n, SeparatedCenters.spanIn_subset_spanIn_of_le hd.1 (fun y hy => Submodule.subset_span hy) hn⟩

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.toSupport (X : UntiltPoint Vp Λ K t) (x : K) : X.R := if h : x ∈ X.R then ⟨x, h⟩ else 0

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.coe_toR {X : UntiltPoint Vp Λ K t} {x : K} (h : x ∈ X.R) : (toSupport X x : K) = x := by simp [toSupport, h]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.toSupport_eq_mk {X : UntiltPoint Vp Λ K t} {x : K} (h : x ∈ X.R) : toSupport X x = ⟨x, h⟩ := Subtype.ext (coe_toR h)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.seminorm_eq_untiltFieldNorm_eval (X : UntiltPoint Vp Λ K t) {x : K} (h : x ∈ X.R) : X.seminorm x = untiltFieldNorm Vp X.ξ (X.η (toSupport X x)) := by
  unfold UntiltPoint.seminorm; rw [dif_pos h, toSupport_eq_mk h]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.eta_sum_mul (X : UntiltPoint Vp Λ K t) (T : Finset K) (a : K → K) (hT : ∀ t ∈ T, t ∈ X.R ∧ a t ∈ X.R) :
    X.η (toSupport X (∑ t ∈ T, a t * t)) = ∑ t ∈ T, X.η (toSupport X (a t)) * X.η (toSupport X t) := by
  have hgR : ∑ t ∈ T, a t * t ∈ X.R :=
    Subalgebra.sum_mem _ (fun t ht => Subalgebra.mul_mem _ (hT t ht).2 (hT t ht).1)
  have e : toSupport X (∑ t ∈ T, a t * t) = ∑ t ∈ T, toSupport X (a t) * toSupport X t := by
    apply Subtype.ext
    rw [coe_toR hgR]
    push_cast
    exact Finset.sum_congr rfl fun t ht => by rw [coe_toR (hT t ht).2, coe_toR (hT t ht).1]
  rw [e, map_sum]; simp only [map_mul]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialNormOnUnitBall.exists_wittVector_lift_of_le_one (hCy : UntiltFieldIsValued Vp) (X : UntiltPoint Vp Λ K t) {x : K} (hx : x ∈ X.R) (h1 : X.seminorm x ≤ 1) :
    ∃ α : WittVector p O, UntiltFieldNorm.wittToUntiltField Vp X.ξ α = X.η (toSupport X x) := by
  rw [seminorm_eq_untiltFieldNorm_eval X hx] at h1
  have h1' : untiltFieldNorm Vp X.ξ (X.η (toSupport X x)) ≤ 1 := by exact_mod_cast h1
  obtain ⟨y, hy⟩ := ((hCy X.ξ X.dist).2.2.2.2.2.2 _).1 h1'
  obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨α, hy⟩

end MonomialNormOnUnitBall
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
