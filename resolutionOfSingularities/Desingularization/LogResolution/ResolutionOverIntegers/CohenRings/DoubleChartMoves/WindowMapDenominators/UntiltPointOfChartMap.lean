import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.KernelIdealLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.ChartReadingBallPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.existsUntiltPointOfChartMap (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : ExistsUntiltPointOfChartMap Λ p κ red s t φ := by
  intro _ K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hStd cB A ξ θ hD hAc hAX hBA hπ
  obtain ⟨hgA, hθ0, hθ1⟩ := hπ
  have hC : UntiltFieldIsValued Vp := hStd.2.2.2.2.2
  have : IsDomain (UntiltRing Vp ξ) := (hC ξ hD).2.1
  obtain ⟨hN1, -, -, -, hN0, hN6, hN7⟩ := hC ξ hD
  have hadm : ∀ i, untiltRingNorm Vp ξ (θ (algebraMap Λ A (t i))) < 1 := by
    intro i
    let Q : UntiltPoint Vp Λ K' (Fin.elim0 : Fin 0 → Λ) := UntiltPointOfRingHom.untiltPointOfRingHom Vp A ξ θ hC hD _ (fun i => i.elim0)
    have hAQ : ∀ a ∈ A, a ∈ Q.R := fun a ha => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ ha
    have hvQ : ∀ a : A, Q.seminorm a = (untiltRingNorm Vp ξ (θ a) : ℝ) := by
      intro a; unfold UntiltPoint.seminorm; rw [dif_pos (hAQ a a.2)]
      show (untiltFieldNorm Vp ξ (UntiltPointOfRingHom.liftToUntiltField Vp A ξ θ ⟨a, hAQ a a.2⟩) : ℝ) = _
      rw [UntiltPointOfRingHom.liftToUntiltField_coe, hN6]
    have hA1 : ∀ a ∈ A, a ∈ Q.R ∧ Q.seminorm a ≤ 1 := fun a ha =>
      ⟨hAQ a ha, by rw [hvQ ⟨a, ha⟩]; exact_mod_cast Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.untiltNorm_le_one Vp _ _⟩
    have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isLocalRing_unitBall hC Q
    have hBB : ∀ x ∈ cB.A, algebraMap K K' x ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.unitBall hC Q := fun x hx => hA1 _ (hBA ⟨x, hx⟩)
    have hRBsp : localizationAt cB.A (UntiltPointOfRingHom.comapMaximalIdeal _ cB.A hBB) ∈ spec cB.A := ⟨_, UntiltPointOfRingHom.comapMaximalIdeal_isPrime _ _ _, rfl⟩
    have hdB := UntiltPointOfRingHom.dominates_comapBase_localizationAt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.unitBall hC Q) cB.A hBB
    have hf := F₀.algebraMap_mem_boundaryIdeal _ (cB.sub hRBsp) i
    rw [cB.pi _ hRBsp] at hf
    obtain ⟨r, hr0⟩ := Submodule.mem_span_singleton.1 hf
    have hr : algebraMap K K' (r : K) ∈ Q.R ∧ Q.seminorm (algebraMap K K' (r : K)) ≤ 1 :=
      UntiltPointOfRingHom.mem_comapBase.1 (hdB.1 r.2)
    have e : ((algebraMap Λ A (t i) : A) : K') = algebraMap K K' (r : K) *
        algebraMap K K' ((∏ i, cB.xA i ^ cB.C.α i : cB.A) : K) := by
      rw [← map_mul, ← smul_eq_mul, ← Subalgebra.smul_def, hr0, Subalgebra.coe_algebraMap,
        ← IsScalarTower.algebraMap_apply]
    have h2 := hvQ (algebraMap Λ A (t i))
    rw [e, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_mul hC Q hr.1 (hAQ _ hgA), hvQ ⟨_, hgA⟩] at h2
    have h3 : (untiltRingNorm Vp ξ (θ (algebraMap Λ A (t i))) : ℝ) < 1 := by
      rw [← h2]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (NNReal.coe_nonneg _) hr.2) (by exact_mod_cast hθ1)
    exact_mod_cast h3
  set Q : UntiltPoint Vp Λ K' t := UntiltPointOfRingHom.untiltPointOfRingHom Vp A ξ θ hC hD t hadm with hQ
  have hAQ : ∀ a ∈ A, a ∈ Q.R := fun a ha => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ ha
  have hηQ : ∀ a : A, Q.η ⟨a, hAQ a a.2⟩ = algebraMap (UntiltRing Vp ξ) (UntiltField Vp ξ) (θ a) :=
    fun a => UntiltPointOfRingHom.liftToUntiltField_coe Vp A ξ θ a
  have hvQ : ∀ a : A, Q.seminorm a = (untiltRingNorm Vp ξ (θ a) : ℝ) := by
    intro a; unfold UntiltPoint.seminorm; rw [dif_pos (hAQ a a.2)]
    show (untiltFieldNorm Vp ξ (Q.η ⟨a, hAQ a a.2⟩) : ℝ) = _
    rw [hηQ, hN6]
  have hnO : ∀ x : UntiltRing Vp ξ, untiltRingNorm Vp ξ x ≤ 1 := fun x => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.untiltNorm_le_one Vp _ _
  have hQX : Q.R ∈ X'.F.X := hAX ⟨_, inferInstance, rfl⟩
  have : IsLocalRing Q.R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isLocalRing_support hC Q
  have hBQ : ∀ x ∈ cB.A, algebraMap K K' x ∈ Q.R := fun x hx => hAQ _ (hBA ⟨x, hx⟩)
  set gB : K := ((∏ i, cB.xA i ^ cB.C.α i : cB.A) : K) with hgB
  have hgU : IsUnitIn Q.R (algebraMap K K' gB) := by
    have hn : (⟨_, hgA⟩ : A) ∉ UntiltPointOfRingHom.kernelIdeal Vp A ξ θ := fun h => hθ0 (RingHom.mem_ker.1 h)
    exact ⟨hAQ _ hgA, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hn,
      Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A _ hn⟩
  have h1 : (1 : K') ∈ X'.F.π Q.R := by
    rw [X'.piEq Q.R hQX]
    have hR₀sp : localizationAt cB.A (UntiltPointOfRingHom.comapMaximalIdeal Q.R cB.A hBQ) ∈ spec cB.A := ⟨_, UntiltPointOfRingHom.comapMaximalIdeal_isPrime _ _ _, rfl⟩
    have hgπ : gB ∈ F₀.π (localizationAt cB.A (UntiltPointOfRingHom.comapMaximalIdeal Q.R cB.A hBQ)) := by
      rw [cB.pi _ hR₀sp]; exact Submodule.subset_span rfl
    have hmem : algebraMap K K' gB ∈
        (algebraMap K K') '' {f | ∃ R ∈ F₀.X, Dominates (comapBase (K := K) Q.R) R ∧ f ∈ F₀.π R} :=
      ⟨gB, ⟨_, cB.sub hR₀sp, UntiltPointOfRingHom.dominates_comapBase_localizationAt Q.R cB.A hBQ, hgπ⟩, rfl⟩
    show (1 : K') ∈ (Submodule.span Q.R
      ((algebraMap K K') '' {f | ∃ R ∈ F₀.X, Dominates (comapBase (K := K) Q.R) R ∧ f ∈ F₀.π R}) : Set K')
    have := Submodule.smul_mem (Submodule.span Q.R _) (⟨(algebraMap K K' gB)⁻¹, hgU.2.2⟩ : Q.R)
      (Submodule.subset_span hmem)
    have e : ((⟨(algebraMap K K' gB)⁻¹, hgU.2.2⟩ : Q.R) : K') * algebraMap K K' gB = 1 :=
      inv_mul_cancel₀ hgU.2.1
    rwa [Subalgebra.smul_def, smul_eq_mul, e] at this
  have hA1 : ∀ a ∈ A, a ∈ Q.R ∧ Q.seminorm a ≤ 1 := fun a ha =>
    ⟨hAQ a ha, by rw [hvQ ⟨a, ha⟩]; exact_mod_cast hnO _⟩
  obtain ⟨Rc, hRc, hcc⟩ := UntiltPointOfRingHom.exists_isCenter_of_le hC Q A hA1
  have hRcX : Rc ∈ X'.F.X := hAX hRc
  have hgv : Q.seminorm (algebraMap K K' gB) = (untiltRingNorm Vp ξ (θ ⟨_, hgA⟩) : ℝ) := hvQ ⟨_, hgA⟩
  have hb1 : (untiltRingNorm Vp ξ (θ ⟨_, hgA⟩) : ℝ) < 1 := by exact_mod_cast hθ1
  have hb0 : (0 : ℝ) ≤ (untiltRingNorm Vp ξ (θ ⟨_, hgA⟩) : ℝ) := NNReal.coe_nonneg _
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isLocalRing_unitBall hC Q
  have hBB : ∀ x ∈ cB.A, algebraMap K K' x ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.unitBall hC Q := fun x hx => hA1 _ (hBA ⟨x, hx⟩)
  have := UntiltPointOfRingHom.isLocalRing_comapBase (K := K) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.unitBall hC Q)
  have hRBsp : localizationAt cB.A (UntiltPointOfRingHom.comapMaximalIdeal _ cB.A hBB) ∈ spec cB.A := ⟨_, UntiltPointOfRingHom.comapMaximalIdeal_isPrime _ _ _, rfl⟩
  have hdB := UntiltPointOfRingHom.dominates_comapBase_localizationAt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.unitBall hC Q) cB.A hBB
  have hdR : Dominates (comapBase (K := K) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.unitBall hC Q)) (comapBase (K := K) Rc) := by
    have hd := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.dominates_unitBall_of_isCenter hC Q hcc
    refine ⟨fun x hx => UntiltPointOfRingHom.mem_comapBase.2 (hd.1 (UntiltPointOfRingHom.mem_comapBase.1 hx)),
      fun x ⟨hx, hnU⟩ => ⟨UntiltPointOfRingHom.mem_comapBase.2 (hd.1 (UntiltPointOfRingHom.mem_comapBase.1 hx)), fun hU => ?_⟩⟩
    have h2 : ¬ IsUnitIn Rc (algebraMap K K' x) := fun h => hnU (UntiltPointOfRingHom.isUnitIn_comapBase_iff.2 h)
    exact (hd.2 ⟨UntiltPointOfRingHom.mem_comapBase.1 hx, h2⟩).2 (UntiltPointOfRingHom.isUnitIn_comapBase_iff.1 hU)
  have hgen : ∀ f ∈ {f | ∃ R ∈ F₀.X, Dominates (comapBase (K := K) Rc) R ∧ f ∈ F₀.π R},
      algebraMap K K' f ∈ Q.R ∧ Q.seminorm (algebraMap K K' f) ≤ (untiltRingNorm Vp ξ (θ ⟨_, hgA⟩) : ℝ) := by
    rintro f ⟨R₀', hR₀', hd', hf⟩
    have hd2 : Dominates (comapBase (K := K) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.unitBall hC Q)) R₀' :=
      ⟨hd'.1.trans hdR.1, hd'.2.trans hdR.2⟩
    have e := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.eq_of_dominates_of_mem F₀.var hR₀' (cB.sub hRBsp) hd2 hdB
    subst e
    rw [cB.pi _ hRBsp] at hf
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
    have hr : algebraMap K K' (r : K) ∈ Q.R ∧ Q.seminorm (algebraMap K K' (r : K)) ≤ 1 :=
      UntiltPointOfRingHom.mem_comapBase.1 (hdB.1 r.2)
    have hgQ : algebraMap K K' gB ∈ Q.R := hAQ _ hgA
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    refine ⟨mul_mem hr.1 hgQ, ?_⟩
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_mul hC Q hr.1 hgQ, hgv]
    exact mul_le_of_le_one_left hb0 hr.2
  refine ⟨Q, rfl, ⟨hQX, h1, ⟨Rc, hRcX, hcc⟩, ?_⟩, fun a w hw => ⟨hAQ a a.2, (hηQ a).trans (by rw [hw]; rfl)⟩⟩
  refine lt_of_le_of_lt (csSup_le ⟨_, Rc, hRcX, hcc, _, X'.F.pπ Rc hRcX, rfl⟩ ?_) hb1
  rintro y ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
  have e := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.eq_of_isCenter_of_isCenter hC X'.F.var Q hR₁ hRcX hc₁ hcc
  subst e
  rw [X'.piEq R₁ hR₁] at hf
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_le_of_mem_spanIn hC Q hc₁.1 (fun f hf => (hc₁.2 f hf).1)
    (by rintro _ ⟨f, hf, rfl⟩; exact (hgen f hf).1) hb0 (by rintro _ ⟨f, hf, rfl⟩; exact (hgen f hf).2) f hf

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
