import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallPointCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint
open scoped BigOperators NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveBallLocalization
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveBallLocalization.exists_localization_correspondsToBallPoint_of_moves [IsLocalRing k] (hMB : OpenMovesEqUnitBallPoints k) (hNP : ExistsPosNormOfCenter k) {κB : Type u} [Field κB] [CharP κB p] {red : k →+* κB} {eB mt : ℕ} {sB : Fin eB → k} {tB : Fin mt → k} {φB : k →+* k} (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κB red sB tB φB)
    (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p tB} {N? : Option ℕ} {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (hb : IsBase F₀.toEquivariantBoundaryVariety N?) {J : IdealSheaf k K'} {P : UntiltPoint V k K' tB} {R : Subalgebra k K'}
    (hJ : X'.F.IsAdmissibleIdeal X'.F.X J) (hPt : P ∈ untiltTube X'.F X'.F.X) (hR : R ∈ normalizedBlowup X'.F.X J) (hcR : IsCenter P R)
    (hconst : ∀ Q, IsMove N? X' P Q true → untiltIdealNorm X'.F.X J Q = untiltIdealNorm X'.F.X J P) :
    ∃ (A : Subalgebra k K') (𝔭 : Ideal A), 𝔭.IsPrime ∧ R = localizationAt A 𝔭 ∧
    ∃ (n : ℕ) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
      (κA : A →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}))
      (G : K' → MvPowerSeries (Fin n) (WittVector p O)), V.v π₀ < 1 ∧
      (∀ x (hx : x ∈ A), Ideal.Quotient.mk _ (G x) = κA ⟨x, hx⟩) ∧
      (∃ ψ₀, IsOpenUnitBallPoint V 0 ψ₀ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.CorrespondsToBallPoint π₀ h A G P ψ₀) ∧
      (∀ Q, IsMove N? X' P Q true → ∃ ε ψ, IsOpenUnitBallPoint V ε ψ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.CorrespondsToBallPoint π₀ h A G Q ψ) ∧
      (∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ∃ Q ∈ pointAndOpenMoves N? X' P, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.CorrespondsToBallPoint π₀ h A G Q ψ) := by
  classical
  obtain ⟨R₁, hR₁X, j, hjJ, hj0, A, hA, ⟨𝔭, h𝔭, rfl⟩, hdom⟩ := hR
  refine ⟨A, 𝔭, h𝔭, rfl, ?_⟩
  have hcP1 : IsCenter P R₁ := ⟨le_trans hdom.1 hcR.1, fun f hf => ⟨(hcR.2 f (hdom.1 hf)).1,
    fun hlt hu => (hcR.2 f (hdom.1 hf)).2.mp hlt ⟨hdom.1 hu.1, hu.2.1, hdom.1 hu.2.2⟩,
    fun hnu => (hcR.2 f (hdom.1 hf)).2.mpr (hdom.2 ⟨hf, hnu⟩).2⟩⟩
  obtain ⟨A₁, hA₁, hR₁A₁, hA₁X⟩ := TubeSupremum.exists_isNormalAffineChart_mem_spec_subset X'.F.var hR₁X
  obtain ⟨S, hSfin, hSA, -, hJS⟩ := hJ.1 A₁ hA₁ hA₁X
  have hJR₁ : J R₁ = spanIn R₁ S := hJS R₁ hR₁A₁
  obtain ⟨q, hq, hR₁eq⟩ := hR₁A₁
  have hA₁R₁ : A₁ ≤ R₁ := fun x hx => by rw [hR₁eq]; exact Algebra.subset_adjoin (Or.inl hx)
  have hN : ∀ x : K', IsIntegral R₁ x → x ∈ R₁ := by
    rw [hR₁eq]; exact NormalizedBlowupLocalization.mem_localizationAt_of_isIntegral hq hA₁.2.2
  have hIsub : J R₁ ⊆ R₁ := TubeSupremum.apply_subset_of_isCoherentIdeal X'.F.var hJ.1 hR₁X
  have hjR₁ : j ∈ R₁ := hIsub hjJ
  haveI : IsFractionRing R₁ K' := IsFractionRing.of_field _ _ (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hA₁.2.1 z
    exact ⟨⟨a, hA₁R₁ ha⟩, ⟨b, hA₁R₁ hb⟩, rfl⟩)
  haveI : IsIntegrallyClosed R₁ := (isIntegrallyClosed_iff K').2 (fun {x} hx => ⟨⟨x, hN x hx⟩, rfl⟩)
  obtain ⟨sF, hsF⟩ := hSfin.exists_finset_coe
  set m := sF.card
  let e0 : Fin m → R₁ := fun i => ⟨(sF.equivFin.symm i : K'),
    hA₁R₁ (hSA (by rw [← hsF]; exact (sF.equivFin.symm i).2))⟩
  let f : Fin (m + 1) → R₁ := Fin.cons ⟨j, hjR₁⟩ e0
  have hf0 : f 0 = ⟨j, hjR₁⟩ := rfl
  have hfS : ∀ s ∈ S, ∃ i, (f i : K') = s := fun s hs => by
    refine ⟨(sF.equivFin ⟨s, by rw [← hsF] at hs; exact hs⟩).succ, ?_⟩
    simp [f, e0]
  have hfJ : ∀ i, (f i : K') ∈ J R₁ := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hjJ
    · rw [hJR₁]
      exact Submodule.subset_span (by rw [← hsF]; exact (sF.equivFin.symm i).2)
  obtain ⟨w, hwR, hwv⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k tB K' p O V hCy P
  have hwc : ∀ R', IsCenter P R' → w.IsCentredAt R' := fun R' hc =>
    ⟨by rw [hwR]; exact hc.1, fun f hf => by rw [hwv]; exact hc.2 f hf⟩
  have hwt : w ∈ X'.F.tube X'.F.X := ⟨by rw [hwR]; exact hPt.1, by rw [hwR]; exact hPt.2.1, R₁, hR₁X, hwc R₁ hcP1⟩
  obtain ⟨f₁, hf₁J, hf₁pos⟩ := hNP K' l X'.F J hJ w hwt R₁ hR₁X (hwc R₁ hcP1)
  have hdivA : ∀ g ∈ J R₁, g / j ∈ A := fun g hg => by
    rw [hA]
    exact Algebra.subset_adjoin (isIntegral_algebraMap (R := Algebra.adjoin k ((R₁ : Set K') ∪ (fun f => f / j) '' J R₁))
      (x := ⟨g / j, Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)⟩))
  have hAR : A ≤ localizationAt A 𝔭 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hPvj : ∀ g ∈ J R₁, P.seminorm g ≤ P.seminorm j := fun g hg => by
    have h1 := hcR.2 (g / j) (hAR (hdivA g hg))
    have e : g = g / j * j := (div_mul_cancel₀ g hj0).symm
    rw [e, NormalizedBlowupCenterSeminorm.seminorm_mul hCy P (hcR.1 (hAR (hdivA g hg))) (hcP1.1 hjR₁)]
    exact mul_le_of_le_one_left (NormalizedBlowupCenterSeminorm.seminorm_nonneg P j) h1.1
  have hjpos : 0 < P.seminorm j := by
    by_contra hn; push Not at hn
    have := le_trans (hPvj f₁ hf₁J) hn
    rw [← hwv] at this; linarith
  have hPj1 : P.seminorm j ≤ 1 := (hcP1.2 j hjR₁).1
  obtain ⟨a, ha⟩ := V.exists_val ⟨P.seminorm j, hjpos.le⟩ hjpos (by exact_mod_cast hPj1)
  have ha' : (V.v a : ℝ) = P.seminorm j := by rw [ha]; rfl
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, map_zero] at ha'; simp at ha'; linarith
  obtain ⟨n, π₀, h, ι, hπ, ⟨ψ₀, hψ₀, hcP⟩, hmv, hball⟩ :=
    hMB K K' p O V κB red eB mt sB tB φB hFrobeniusLiftBase hAC hCy F₀ N? l X' hb P R₁ hPt hR₁X hcP1
  have hinP : untiltIdealNorm X'.F.X J P ≤ P.seminorm j := by
    unfold untiltIdealNorm
    refine csSup_le ⟨P.seminorm j, R₁, hR₁X, hcP1, j, hjJ, rfl⟩ ?_
    rintro t ⟨R', hR', hc', g, hg, rfl⟩
    have := ValuativePointProperties.eq_of_isCentredAt X'.F.var hR' hR₁X (hwc R' hc') (hwc R₁ hcP1)
    subst this; exact hPvj g hg
  have hbdQ : ∀ Q ∈ pointAndOpenMoves N? X' P, IsCenter Q R₁ → ∀ g ∈ J R₁, Q.seminorm g ≤ P.seminorm j := by
    intro Q hQ hcQ g hg
    have hle : Q.seminorm g ≤ untiltIdealNorm X'.F.X J Q := by
     unfold untiltIdealNorm
     exact le_csSup ⟨1, by
      rintro t ⟨R', hR', hc', g', hg', rfl⟩
      exact (hc'.2 g' (TubeSupremum.apply_subset_of_isCoherentIdeal X'.F.var hJ.1 hR' hg')).1⟩ ⟨R₁, hR₁X, hcQ, g, hg, rfl⟩
    have heq : untiltIdealNorm X'.F.X J Q = untiltIdealNorm X'.F.X J P := by
      rcases hQ with rfl | hmove
      · rfl
      · exact hconst Q hmove
    linarith
  have hbd : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ∀ r : R₁, (r : K') ∈ J R₁ → ∀ g, Ideal.Quotient.mk _ g = ι r →
      untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ g) ≤ V.v a := by
    intro ε ψ hψ r hr g hg
    obtain ⟨Q, hQB, hQc⟩ := hball ε ψ hψ
    have hcQ := isCenter_of_correspondsToBallPoint hCy hπ hψ₀ hψ hcP hQc hcP1
    have e := seminorm_eq_untiltNorm_of_eval_eq hCy (hQc.2.1 r.2) (hQc.2.2 r g hg (hQc.2.1 r.2)) hQc.1
    have := hbdQ Q hQB hcQ r hr
    rw [e, ← ha'] at this
    exact_mod_cast this
  have hjval : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ∀ g, Ideal.Quotient.mk _ g = ι ⟨j, hjR₁⟩ →
      untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ g) = V.v a := by
    intro ε ψ hψ g hg
    have hw := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.windowLemmaUnitBall V n π₀ h g a hπ ha0 (fun ε' ψ' h' => hbd ε' ψ' h' ⟨j, hjR₁⟩ hjJ g hg)
    obtain ⟨h₁, k₁, hk⟩ := Ideal.mem_span_pair.1 hw
    have hd0 : IsDistinguished V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) := by
      rw [← Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.apply_eq_constantCoeff_of_isOpenUnitBallPoint_zero V hψ₀]; exact OpenUnitBallEvaluation.isDistinguished_map_distinguishedPowerSeries V (isDistinguishedSubTeichmuller V) ψ₀ π₀ h hπ
    have UN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd0
    have hPj : untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (MvPowerSeries.constantCoeff g) = V.v a := by
      have e := seminorm_eq_untiltNorm_of_eval_eq hCy (hcP.2.1 hjR₁) (hcP.2.2 ⟨j, hjR₁⟩ g hg (hcP.2.1 hjR₁)) hcP.1
      rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.apply_eq_constantCoeff_of_isOpenUnitBallPoint_zero V hψ₀, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.apply_eq_constantCoeff_of_isOpenUnitBallPoint_zero V hψ₀, ← ha'] at e
      exact_mod_cast e.symm
    have hcc : MvPowerSeries.constantCoeff g = MvPowerSeries.constantCoeff h₁ * WittVector.teichmuller p a +
        MvPowerSeries.constantCoeff k₁ * MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h) := by
      rw [← hk]; simp [MvPowerSeries.algebraMap_apply]
    have h1 : untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (MvPowerSeries.constantCoeff h₁) = 1 := by
      have e1 := UN.2.2.2.2.2.2.1 (MvPowerSeries.constantCoeff g)
        (MvPowerSeries.constantCoeff h₁ * WittVector.teichmuller p a)
        (by rw [hcc, add_sub_cancel_left]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      rw [hPj, UN.2.1, UN.1] at e1
      have hva : V.v a ≠ 0 := fun h0 => ha0 (V.eq_zero a h0)
      have := mul_right_cancel₀ hva (e1.symm.trans (one_mul _).symm)
      exact this
    obtain ⟨w₁, k₂, hw₁, hk₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.powerSeriesQuotientDistinguishedIsLocal V n π₀ h h₁ hπ h1
    have hmem : g * 1 - algebraMap _ _ (WittVector.teichmuller p a) * w₁ ∈ Ideal.span {distinguishedPowerSeries π₀ h} :=
      Ideal.mem_span_singleton.2 ⟨k₂ * algebraMap _ _ (WittVector.teichmuller p a) + k₁, by rw [← hk, hk₂]; ring⟩
    have := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.divisorOfTeichmullerMulUnitNormConst V n π₀ a h g 1 w₁ hπ ha0 hw₁ hmem ε ψ hψ).1
    rw [this, hPj]
  have hf0ne : f 0 ≠ 0 := fun h0 => hj0 (by rw [hf0] at h0; exact congrArg Subtype.val h0)
  obtain ⟨κ, hκ⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.integralClosureLiftsToQuotient V n R₁ π₀ h ι m f a hπ ha0 hf0ne (fun ε ψ gg hψ hgg =>
    ⟨hjval ε ψ hψ (gg 0) (by rw [hgg 0, hf0]), fun i => hbd ε ψ hψ (f i) (hfJ i) (gg i) (hgg i)⟩)
  obtain ⟨eiso, -⟩ : ∃ e : FractionRing R₁ ≃ₐ[R₁] K', e = IsLocalization.algEquiv (nonZeroDivisors R₁) (FractionRing R₁) K' := ⟨_, rfl⟩
  have hxn : ∀ x ∈ A, x ∈ normalization (Algebra.adjoin k ((R₁ : Set K') ∪
      (fun g => g / (f 0 : K')) '' (Submodule.span R₁ S : Set K'))) := fun x hx => by
    have hf0c : ((f 0 : R₁) : K') = j := by rw [hf0]
    rw [hf0c]; rw [hA, hJR₁] at hx; exact hx
  have hint : ∀ x ∈ A, eiso.symm x ∈ integralClosure (Algebra.adjoin R₁ (Set.range fun i => algebraMap R₁ (FractionRing R₁) (f i) / algebraMap R₁ (FractionRing R₁) (f 0))) (FractionRing R₁) := fun x hx =>
    (mem_integralClosure_iff _ _).2 (isIntegral_symm_of_mem_normalization_adjoin_div eiso f hfS (hxn x hx))
  have hrmem : ∀ r : R₁, algebraMap R₁ (FractionRing R₁) r ∈ integralClosure (Algebra.adjoin R₁ (Set.range fun i => algebraMap R₁ (FractionRing R₁) (f i) / algebraMap R₁ (FractionRing R₁) (f 0))) (FractionRing R₁) := fun r => by
    exact Subalgebra.algebraMap_mem (integralClosure (Algebra.adjoin R₁ (Set.range fun i => algebraMap R₁ (FractionRing R₁) (f i) / algebraMap R₁ (FractionRing R₁) (f 0))) (FractionRing R₁)) (algebraMap R₁ (Algebra.adjoin R₁ (Set.range fun i => algebraMap R₁ (FractionRing R₁) (f i) / algebraMap R₁ (FractionRing R₁) (f 0))) r)
  have hcomm : ∀ r : R₁, eiso.symm (r : K') = algebraMap R₁ (FractionRing R₁) r := fun r => eiso.symm.commutes r
  obtain ⟨G, hGdef⟩ : ∃ G : K' → MvPowerSeries (Fin n) (WittVector p O), G = fun x =>
    if hx : x ∈ A then Function.surjInv Ideal.Quotient.mk_surjective (κ ⟨eiso.symm x, hint x hx⟩) else 0 :=
    ⟨_, rfl⟩
  have hGx : ∀ x (hx : x ∈ A), Ideal.Quotient.mk _ (G x) = κ ⟨eiso.symm x, hint x hx⟩ := fun x hx => by
    rw [hGdef]; simp only [dif_pos hx]; exact Function.surjInv_eq _ _
  have hG : ∀ x ∈ A, ∀ (m' : ℕ) (r : R₁), x * j ^ m' = r →
      Ideal.Quotient.mk _ (G x) * ι ⟨j, hjR₁⟩ ^ m' = ι r := by
    intro x hx m' r hr
    rw [hGx x hx, ← hκ ⟨j, hjR₁⟩ (hrmem _), ← hκ r (hrmem r), ← map_pow, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    rw [show algebraMap R₁ (FractionRing R₁) ⟨j, hjR₁⟩ = eiso.symm j from (hcomm ⟨j, hjR₁⟩).symm,
      ← hcomm r, ← map_pow, ← map_mul, hr]
  have hApow : ∀ x ∈ A, ∃ m' : ℕ, x * j ^ m' ∈ R₁ := fun x hx =>
    exists_mul_pow_mem_of_mem_normalization_adjoin_div hN hjR₁ hj0 hIsub (by rw [hA] at hx; exact hx)
  have hjQ : ∀ (Q : UntiltPoint V k K' tB) (ε : Fin n → O) ψ, IsOpenUnitBallPoint V ε ψ → (hQ : CorrespondsToBallPoint R₁ ι Q ψ) →
      Q.η ⟨j, hQ.2.1 hjR₁⟩ ≠ 0 := by
    intro Q ε ψ hψ hQ
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (ι ⟨j, hjR₁⟩)
    have e := seminorm_eq_untiltNorm_of_eval_eq hCy (hQ.2.1 hjR₁) (hQ.2.2 ⟨j, hjR₁⟩ g hg (hQ.2.1 hjR₁)) hQ.1
    refine eval_ne_zero_of_seminorm_pos hCy _ ?_
    rw [e, hjval ε ψ hψ g hg, ha']; exact hjpos
  let φ : A →+* integralClosure (Algebra.adjoin R₁ (Set.range fun i => algebraMap R₁ (FractionRing R₁) (f i) / algebraMap R₁ (FractionRing R₁) (f 0))) (FractionRing R₁) :=
    { toFun := fun x => ⟨eiso.symm x, hint x x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  refine ⟨n, π₀, h, κ.comp φ, G, hπ, fun x hx => hGx x hx, ?_, ?_, ?_⟩
  · refine ⟨ψ₀, hψ₀, ?_⟩
    have h0 := hjQ P 0 ψ₀ hψ₀ hcP
    exact correspondsToBallPoint_of_mul_pow_mem hCy hjR₁ hApow hG hcP h0
  · intro Q hQ
    obtain ⟨ε, ψ, hψ, hQc⟩ := hmv Q hQ
    exact ⟨ε, ψ, hψ, correspondsToBallPoint_of_mul_pow_mem hCy hjR₁ hApow hG hQc (hjQ Q ε ψ hψ hQc)⟩
  · intro ε ψ hψ
    obtain ⟨Q, hQB, hQc⟩ := hball ε ψ hψ
    exact ⟨Q, hQB, correspondsToBallPoint_of_mul_pow_mem hCy hjR₁ hApow hG hQc (hjQ Q ε ψ hψ hQc)⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveBallLocalization
