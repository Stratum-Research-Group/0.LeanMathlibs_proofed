import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.UntiltNormBallBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TubePointLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CoordinateMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations end Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.BallSupNormPow

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal

universe u

open Classical in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.BallSupNormPow.ballSupNorm_pow_eq_iSup_seminorm {k : Type u} [CommRing k] (hBE : SupNormOnBallEqSupGenerators k) (hRE : UntiltIdealNormEqMonomialNorm.{u})
    {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {p : ℕ} [Fact p.Prime]
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → k) {l : ℕ}
    (F : EquivariantBoundaryVariety k K l) (V : PointSpace k K) (T I : IdealSheaf k K) (r₀ : ℕ)
    (hsc1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) (hAC : MonicPolynomialsHaveRoots Vp) (hmod : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W)
    (sepV : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V) (hTm : IsInvertibleMonomialIdeal F V T)
    (hTpi : ∀ R ∈ V, ∀ g, T R = spanIn R {g} → pullback F.X F.π R = spanIn R {g ^ r₀}) (hr : 0 < r₀)
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) V) (γ : Fin c.n → ℕ) (hγ : ∀ i, r₀ * γ i = c.C.α i)
    (H : Finset c.A) (lf : c.A → c.S) (hlf : ∀ a ∈ H, Ideal.Quotient.mk _ (lf a) = c.fch.ι a)
    (hIH : ∀ R ∈ spec c.A, I R = spanIn R ((fun a => ((a : c.A) : K)) '' (H : Set c.A)))
    (M : ℕ) (b : c.A → c.S) (hPow : (∏ i, c.C.coord i ^ c.C.α i) ^ M - ∑ a ∈ H, b a * lf a ∈ Ideal.span {c.C.definingEquation p})
    (d : ℕ) (TT : Finset c.S) (e : ℕ) (he : (∏ i, c.C.coord i ^ c.C.α i) ^ e ∈ TT) (aT : c.S → c.A) (yT : c.S → c.S)
    (hapx : ∀ s' ∈ TT, Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) s' - c.fch.ι (aT s') =
      Ideal.Quotient.mk _ (c.C.monomial ^ e * yT s'))
    (hSupNormOfDistinguished : ∀ (j : c.S →+* WittVector p O) (τ₀ : Fin c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C j τ₀ → IsDistinguished Vp (j (c.C.definingEquation p)) →
      (max ((H.image lf).sup fun h => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall Vp c.C j (untiltNorm Vp (j (c.C.definingEquation p)) (j (∏ i, c.C.coord i ^ γ i))) h)
          (untiltNorm Vp (j (c.C.definingEquation p)) (j (∏ i, c.C.coord i ^ c.C.α i)) ^ M)) ^ d =
        TT.sup fun s' => untiltNorm Vp (j (c.C.definingEquation p)) (j s'))
    (P : UntiltPoint Vp k K t) (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V) (R' : Subalgebra k K) (hR' : R' ∈ spec c.A)
    (hcP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm F V T I P ^ d = ⨆ f ∈ (TT.image (fun s' => ((aT s' : c.A) : K)) ∪
      {(((∏ i, c.xA i ^ c.C.α i) ^ e : c.A) : K)}), P.seminorm f := by
  classical
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨R₀, hR₀V, hc₀, -, hlift⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_isCenter_isChartLift_of_mem_untiltTube hAC F V hmod P hP.1
  have e0 : R₀ = R' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.center_unique hC sepV P hR₀V (c.sub hR') hc₀ hcP
  subst e0
  obtain ⟨j, τ, hL, -⟩ := hlift c hR'
  have hd : IsDistinguished Vp (j (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c.n c.S c.C j τ hL.2.1
  have hrad := hRE k K Vp t F V T r₀ hmod sepV hTm hTpi hr c γ hγ P j τ hL hd
  set r := untiltNorm Vp (j (c.C.definingEquation p)) (j (∏ i, c.C.coord i ^ γ i)) with hrdef
  have hrlt : r < 1 := UntiltNormBounds.untiltNorm_prod_coord_pow_lt_one Vp c.C hL.2.1 hd r₀ γ hγ
  have hball := hBE K Vp t F V hsc1 hAC hmod sepV c I H lf hlf hIH P j τ hL hd r hrlt
  have hsupT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm F V T I P = ((H.sup fun a => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall Vp c.C j r (lf a) : ℝ≥0) : ℝ) := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ballSupNorm; rw [hrad, Real.toNNReal_coe]; exact hball
  have himg : ((H.image lf).sup fun h => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall Vp c.C j r h) =
      H.sup fun a => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall Vp c.C j r (lf a) := by rw [Finset.sup_image]; rfl
  have hmax : max ((H.image lf).sup fun h => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall Vp c.C j r h)
      (untiltNorm Vp (j (c.C.definingEquation p)) (j (∏ i, c.C.coord i ^ c.C.α i)) ^ M) = H.sup fun a => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall Vp c.C j r (lf a) := by
    rw [himg]
    exact max_eq_left ((UntiltNormBounds.untiltNorm_prod_pow_pow_le_sup Vp c.C hd H lf M b hPow).trans
      (Finset.sup_mono_fun fun a _ => UntiltNormBounds.untiltNorm_le_supBall Vp c.C hL.2.1 hd r (lf a)))
  have hq := hSupNormOfDistinguished j τ hL.2.1 hd
  rw [hmax] at hq
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  obtain ⟨-, hmul, hadd, -, -, h1, -⟩ := hN _ hd
  have hv : ∀ (x : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι x →
      P.seminorm (x : K) = (untiltNorm Vp (j (c.C.definingEquation p)) (j s) : ℝ) := by
    intro x s hs
    have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.seminorm_eq_untiltNorm_lift hC hL x s hs
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_congr_of_span_eq Vp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hC hL)]
    simpa using h
  set xaA : c.A := ∏ i, c.xA i ^ c.C.α i with hxaA
  have hxmk : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (c.C.monomial ^ e) = c.fch.ι (xaA ^ e) := by
    simp only [hxaA, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_pow, map_prod, c.hx]
  have hsub : ∀ x y : WittVector p O, untiltNorm Vp (j (c.C.definingEquation p)) (x - y) ≤
      max (untiltNorm Vp (j (c.C.definingEquation p)) x) (untiltNorm Vp (j (c.C.definingEquation p)) y) := fun x y => by
    rw [sub_eq_add_neg]
    refine (hadd _ _).trans ?_
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_neg (V := Vp) hd]
  have hsmall : ∀ y : c.S, untiltNorm Vp (j (c.C.definingEquation p)) (j (c.C.monomial ^ e * y)) ≤ untiltNorm Vp (j (c.C.definingEquation p)) (j (c.C.monomial ^ e)) :=
    fun y => by rw [map_mul, hmul]; exact mul_le_of_le_one_right zero_le (h1 _)
  have hxe : untiltNorm Vp (j (c.C.definingEquation p)) (j (c.C.monomial ^ e)) ≤ TT.sup fun s' => untiltNorm Vp (j (c.C.definingEquation p)) (j s') :=
    Finset.le_sup (f := fun s' => untiltNorm Vp (j (c.C.definingEquation p)) (j s')) he
  have hs'' : ∀ s' ∈ TT, Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (s' - c.C.monomial ^ e * yT s') = c.fch.ι (aT s') :=
    fun s' hs' => by rw [map_sub, ← hapx s' hs']; ring
  have hval : ∀ s' ∈ TT, P.seminorm (aT s' : K) = (untiltNorm Vp (j (c.C.definingEquation p)) (j (s' - c.C.monomial ^ e * yT s')) : ℝ) :=
    fun s' hs' => hv _ _ (hs'' s' hs')
  rw [hsupT, ← NNReal.coe_pow, hq, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.biSup_eq_coe_finset_sup _ _ (fun f => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC P f)]
  congr 1
  refine le_antisymm (Finset.sup_le fun s' hs' => ?_) (Finset.sup_le fun f hf => ?_)
  · have e1 : j s' = j (s' - c.C.monomial ^ e * yT s') + j (c.C.monomial ^ e * yT s') := by rw [← map_add]; ring_nf
    rw [e1]
    refine (hadd _ _).trans (max_le ?_ ?_)
    · have hm := Finset.le_sup (f := fun f => (P.seminorm f).toNNReal)
        (Finset.mem_union_left {((xaA ^ e : c.A) : K)} (Finset.mem_image_of_mem (fun s' => ((aT s' : c.A) : K)) hs'))
      simp only [hval s' hs', Real.toNNReal_coe] at hm
      exact hm
    · refine (hsmall _).trans ?_
      have hm := Finset.le_sup (f := fun f => (P.seminorm f).toNNReal)
        (Finset.mem_union_right (TT.image fun s' => ((aT s' : c.A) : K)) (Finset.mem_singleton_self ((xaA ^ e : c.A) : K)))
      simp only [hv _ _ hxmk, Real.toNNReal_coe] at hm
      exact hm
  · rcases Finset.mem_union.1 hf with hf | hf
    · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hf
      simp only [hval s' hs', Real.toNNReal_coe, map_sub]
      exact (hsub _ _).trans (max_le (Finset.le_sup (f := fun s' => untiltNorm Vp (j (c.C.definingEquation p)) (j s')) hs')
        ((hsmall _).trans hxe))
    · rw [Finset.mem_singleton.1 hf]
      simp only [hv _ _ hxmk, Real.toNNReal_coe]
      exact hxe

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.BallSupNormPow
