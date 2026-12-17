import Desingularization.FunctorialResolution.JetTubes.JetSetup.PointsOfCharts
import Desingularization.FunctorialResolution.FormalTubes.NewtonConditions
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

lemma level_constants_bounds : 1 ≤ m - S.fittingExponent ∧ 2 * S.fittingExponent + S.h₃ < m ∧ m ≤ S.tubeLevel ∧ 2 * m ≤ S.tubeLevel ∧ S.M ≤ m - S.fittingExponent ∧
    m ≠ 0 := by
  have h1 := S.consts
  have h2 := S.m_eq
  have h3 := S.tubeLevel_bound
  have h4 := S.innerBound_le
  unfold AdmissibleExponents at h1
  omega

theorem exists_lift_of_truncated_point (hE' : UniqueNearestFamilyArc.{u}) (T6 : S.TubeCover) {κ : Type u} [Field κ] [Algebra k κ]
    (hκ : IsAlgClosed κ) (t : HahnRing κ) (ht0 : t ≠ 0) (ht1 : hahnNorm t < 1) (σ' : powerSubalgebra k Q.baseIdeal q →ₐ[k] HahnRing κ)
    (x : Fin S.jetData.rank → HahnRing κ) (Pb : Q.FibrePoint (HahnRing κ ⧸ Ideal.span {t ^ m})) (hlev : Pb.LiesOnLevel m)
    (hbase : ∀ c, Pb.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (S.truncatedJetMap c))) = Ideal.Quotient.mk _ (σ' c))
    (hx : ∀ l, Pb.eval (Q.generator (S.isJetOf.1 l)) = Ideal.Quotient.mk _ (x l))
    (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
    (hu : IsUnit (Pb.eval (Q.generator (S.isJetOf.1 i)) * Pb.eval (Q.generator (S.isJetOf.1 j))))
    (hfl : Pb.eval (Q.generator (Q.piece_step 0 b' (hj ▸ S.isJetOf.1 j))) = Ideal.Quotient.mk _ t * Pb.eval (Q.generator (S.isJetOf.1 j))) :
    ∃ P' : Q.FibrePoint (HahnRing κ), P'.HasParameter t ∧
      (∀ c : k, P'.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) ∧
      (∀ l, P'.eval (Q.generator (S.isJetOf.1 l)) - x l ∈ Ideal.span {t ^ (m - S.fittingExponent)}) ∧
      ∀ c, P'.eval (algebraMap A Q.bigradedAlgebra (S.jetLift c)) - σ' c ∈ Ideal.span {t ^ (m - S.fittingExponent)} := by
  obtain ⟨-, hlt, hmN, h2mN, -, hm0⟩ := S.level_constants_bounds
  have gen_cast : ∀ {d d' : ℕ × ℕ} (e : d = d') {w : K} (h : w ∈ Q.piece d),
      Q.generator (e ▸ h) = Q.generator h := by
    intro d d' e w h
    subst e
    rfl
  obtain ⟨h₁, e₁⟩ : ∃ h : S.jetElements i ∈ Q.piece (a' + 1, 0),
      Q.generator h = Q.generator (S.isJetOf.1 i) := ⟨hi ▸ S.isJetOf.1 i, gen_cast hi _⟩
  obtain ⟨h₂, e₂, hfl'⟩ : ∃ h : S.jetElements j ∈ Q.piece (0, b' + 1),
      Q.generator h = Q.generator (S.isJetOf.1 j) ∧
      Pb.eval (Q.generator (Q.piece_step 0 b' h)) = Ideal.Quotient.mk _ t * Pb.eval (Q.generator h) :=
    ⟨hj ▸ S.isJetOf.1 j, gen_cast hj _, by rw [gen_cast hj]; exact hfl⟩
  have hxu : IsUnit (x i * x j) := by
    apply TruncatedLifts.isUnit_of_isUnit_mk ht1 hm0
    rw [map_mul, ← hx i, ← hx j]
    exact hu
  have hu' : IsUnit (Pb.eval (Q.generator h₁ * Q.generator h₂)) := by
    rw [map_mul, e₁, e₂]
    exact hu
  have C := T6.chart i j a' b' hi hj h₁ h₂
  obtain ⟨ev, hev⟩ : ∃ ev : S.TubeRing i j →ₐ[k] HahnRing κ, ∀ z,
      ev (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) _ z) =
        S.ambientEvaluation σ'.toRingHom t x z :=
    ⟨S.chartEvaluation i j σ' t x hxu, S.chartEvaluation_algebraMap i j σ' t x hxu⟩
  obtain ⟨φ, hφalg, hφmod⟩ : ∃ φ : Q.Chart h₁ h₂ →+* HahnRing κ ⧸ Ideal.span {t ^ m},
      (∀ s, φ (algebraMap _ (Q.Chart h₁ h₂) s) = Pb.eval s) ∧
      ∀ z, Ideal.Quotient.mk _ (S.ambientEvaluation σ'.toRingHom t x z) =
        φ (chartPolynomialEval Q S.jetLift.toRingHom S.jetElements S.jetData.degree S.isJetOf.1 h₁ h₂ z) :=
    ⟨Pb.toChart h₁ h₂ hu', fun s => IsLocalization.Away.lift_eq _ hu' s,
      S.ambientEvaluation_mod σ'.toRingHom t x _ Pb hlev hbase hx h₁ h₂ hu' hfl'⟩
  have hevT : ev C.embeddingData.parameter = t := by
    rw [C.embeddingData_parameter, hev]
    simp [ambientEvaluation]
  let y : HahnArc k κ (S.TubeRing i j) C.embeddingData.parameter :=
    ⟨ev, by rw [hevT]; exact ht0, by rw [hevT]; exact ht1⟩
  have hyT : y.toAlgHom C.embeddingData.parameter = t := hevT
  have hmod : ∀ w, Ideal.Quotient.mk (Ideal.span {t ^ m}) (ev w) = φ (C.embeddingData.restriction w) := by
    have : IsLocalization (Submonoid.powers ((MvPolynomial.X (some i) * MvPolynomial.X (some j) :
        ChartPolynomialRing k Q.baseIdeal q S.jetData.rank))) (S.TubeRing i j) :=
      Localization.isLocalization
    have hR : (Ideal.Quotient.mk (Ideal.span {t ^ m})).comp ev.toRingHom =
        φ.comp C.embeddingData.restriction.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers ((MvPolynomial.X (some i) * MvPolynomial.X (some j) :
          ChartPolynomialRing k Q.baseIdeal q S.jetData.rank)))
      refine RingHom.ext fun z => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hev, C.embeddingData_map]
      exact hφmod z
    exact fun w => RingHom.congr_fun hR w
  have hφpar : φ (Q.chartParameter h₁ h₂) = Ideal.Quotient.mk _ t := by
    have hunit : IsUnit (Pb.eval (Q.generator h₂)) := by
      rw [map_mul] at hu'
      exact isUnit_of_mul_isUnit_right hu'
    have key := congrArg φ (chartParameter_mul h₁ h₂)
    rw [map_mul, hφalg, hφalg, hfl'] at key
    exact hunit.mul_left_inj.mp key
  have hF : C.fiberData.fittingExponent = S.fittingExponent := C.fiberData_height
  have hsup : supNorm y (C.embeddingData.vanishingIdeal S.tubeLevel) ≤
      hahnNorm (y.toAlgHom C.embeddingData.parameter) ^ m := by
    rw [hyT]
    unfold supNorm
    refine csSup_le ⟨_, 0, Ideal.zero_mem _, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha' : C.embeddingData.restriction a ∈ Ideal.span {C.fiberData.parameter ^ S.tubeLevel} := ha
    rw [C.fiberData_parameter] at ha'
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ha'
    have hz : Ideal.Quotient.mk (Ideal.span {t ^ m}) (ev a) = 0 := by
      rw [hmod, ← hb, map_mul, map_pow, hφpar, ← map_pow,
        show t ^ S.tubeLevel = t ^ m * t ^ (S.tubeLevel - m) by rw [← pow_add]; congr 1; omega,
        map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul, mul_zero]
    have hdvd : t ^ m ∣ ev a := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    rw [← TruncatedLifts.norm_pow]
    exact (HahnNorm.dvd_iff_hahnNorm_le (pow_ne_zero _ ht0)).mp hdvd
  obtain ⟨⟨g, J, hg, hJ⟩, huniq⟩ := hE' k (Q.Chart h₁ h₂) (S.TubeRing i j) C.fiberData S.h₃
    C.bound_constant C.embeddingData κ y m S.tubeLevel hκ (by rw [hF]; exact hlt) hmN h2mN hsup
  obtain ⟨P, ⟨hPpar, -, hPdist⟩, -⟩ := huniq g J hg hJ
  have hPT : P.toAlgHom (Q.chartParameter h₁ h₂) = t := by
    rw [← C.fiberData_parameter, hPpar, hyT]
  have hpow : hahnNorm t ^ (m - S.fittingExponent) < 1 :=
    pow_lt_one₀ (HahnNorm.hahnNorm_nonneg _) ht1 (by omega)
  rw [hF, hyT] at hPdist
  have hSR : SameResidues ev (P.toAlgHom.comp C.embeddingData.restriction) := by
    by_contra hn
    rw [arcDist, if_neg hn] at hPdist
    linarith
  rw [arcDist, if_pos hSR] at hPdist
  have htm : t ^ (m - S.fittingExponent) ≠ 0 := pow_ne_zero _ ht0
  have hclose : ∀ {u : HahnRing κ}, hahnNorm u ≤ hahnNorm t ^ (m - S.fittingExponent) →
      u ∈ Ideal.span {t ^ (m - S.fittingExponent)} := by
    intro u hu0
    rw [Ideal.mem_span_singleton, HahnNorm.dvd_iff_hahnNorm_le htm, TruncatedLifts.norm_pow]
    exact hu0
  have hall := TruncatedLifts.congr_of_sameResidue C.embeddingData ev
    (P.toAlgHom.comp C.embeddingData.restriction) ht0 (m - S.fittingExponent)
    (by
      rw [AlgHom.comp_apply, C.embeddingData.restriction_parameter, hPpar, sub_self]
      exact Ideal.zero_mem _)
    (fun l => hclose ((le_ciSup (Finite.bddAbove_range _) l).trans hPdist)) hSR
  have hXe : ∀ l, chartPolynomialEval Q S.jetLift.toRingHom S.jetElements S.jetData.degree S.isJetOf.1 h₁ h₂
      (MvPolynomial.X (some l)) = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (S.isJetOf.1 l)) := by
    intro l
    simp only [chartPolynomialEval, MvPolynomial.eval₂Hom_X']
  have hCe : ∀ c, chartPolynomialEval Q S.jetLift.toRingHom S.jetElements S.jetData.degree S.isJetOf.1 h₁ h₂
      (MvPolynomial.C c) = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (algebraMap A Q.bigradedAlgebra (S.jetLift c)) := by
    intro c
    simp only [chartPolynomialEval, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact IsScalarTower.algebraMap_apply _ _ _ _
  refine ⟨pointOfChart h₁ h₂ P.toAlgHom.toRingHom, pointOfChart_isParameter h₁ h₂ _ t hPT, ?_, ?_, ?_⟩
  · intro c
    rw [pointOfChart_eval]
    exact (congrArg P.toAlgHom
      (IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂) (algebraMap k A c)).symm).trans
      (P.toAlgHom.commutes c)
  · intro l
    have hl := hall (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l)))
    rw [AlgHom.comp_apply, hev, C.embeddingData_map, hXe] at hl
    have hax : S.ambientEvaluation σ'.toRingHom t x (MvPolynomial.X (some l)) = x l := by
      simp only [ambientEvaluation, MvPolynomial.eval₂Hom_X']
    rw [hax] at hl
    rw [pointOfChart_eval, ← neg_sub, Ideal.neg_mem_iff]
    exact hl
  · intro c
    have hc := hall (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c))
    rw [AlgHom.comp_apply, hev, C.embeddingData_map, hCe] at hc
    have hac : S.ambientEvaluation σ'.toRingHom t x (MvPolynomial.C c) = σ' c := by
      simp only [ambientEvaluation, MvPolynomial.eval₂Hom_C]
      rfl
    rw [hac] at hc
    rw [pointOfChart_eval, ← neg_sub, Ideal.neg_mem_iff]
    exact hc

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
