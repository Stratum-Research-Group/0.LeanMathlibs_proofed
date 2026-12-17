import Desingularization.FunctorialResolution.FormalTubes.ArcNorms.LocalizedArcs
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes

open HahnNorm ArcApproximation ArcNorms

private lemma arcApprox_mul_pow_le {a d t : ℝ} (n : ℕ) (ha : a ≤ t ^ n) (hd : 0 ≤ d) :
    a * d ^ n ≤ (t * d) ^ n := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ha (pow_nonneg hd n)

private lemma arcApprox_jac_le {a d t : ℝ} (ha : a ≤ d) (ht : 0 ≤ t) : a * t ≤ (t * d) ^ 1 := by
  rw [pow_one, mul_comm t d]
  exact mul_le_mul_of_nonneg_right ha ht

private lemma arcApprox_newton_le {a d t : ℝ} (M : ℕ) (ha : a ≤ d * t ^ M) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    a * t * d ^ M ≤ (t * d) ^ (M + 1) := by
  have h : (t * d) ^ (M + 1) = d * t ^ M * t * d ^ M := by ring
  rw [h]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha ht) (pow_nonneg hd M)

private lemma arcApprox_newton_le_inv {a d t : ℝ} (M : ℕ) (h : a * t * d ^ M ≤ (t * d) ^ (M + 1))
    (ht : 0 < t) (hd : 0 < d) : a ≤ d * t ^ M := by
  have e1 : a * t * d ^ M = a * (t * d ^ M) := by ring
  have e2 : (t * d) ^ (M + 1) = d * t ^ M * (t * d ^ M) := by ring
  rw [e1, e2] at h
  exact le_of_mul_le_mul_right h (mul_pos ht (pow_pos hd M))

theorem arcApproximation_of_lemmas (hE' : UniqueNearestFamilyArc.{u}) (hFJ : FittingIdealEqJacobian.{u}) (_hOF : HahnNormProperties.{u}) (_hTay : TaylorExpansion.{u})
    {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}
    (h₃ : ℕ) (hh₃ : AnnihilatesH1Cotangent F h₃) (E : EtaleCoordinateChart F A) {M₄ M N : ℕ} (hc : AdmissibleExponents F.fittingExponent h₃ M₄ M N) :
    ArcApproximation E M₄ M N := by
  unfold AdmissibleExponents at hc
  obtain ⟨hc1, hc2, hc3⟩ := hc
  unfold ArcApproximation
  intro κ _ _ y hκ hI
  dsimp only
  have ht0 : 0 < hahnNorm (y.toAlgHom E.parameter) := ArcApproximation.norm_pos y.2
  have ht1 : hahnNorm (y.toAlgHom E.parameter) < 1 := y.3
  have hVN : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y ↑(E.vanishingIdeal N) ≤
      hahnNorm (y.toAlgHom E.parameter) ^ M₄ := by
    rw [ArcNorms.supNorm_eq_setSupNorm] at hI ⊢
    exact (ArcNorms.setSupNorm_mono _
      (fun _ hx => ArcNorms.vanishingIdeal_antitone E (by omega) hx)).trans hI
  have hψeq := ArcNorms.supNorm_jacobianIdeal_eq hFJ E y (N := N) (by omega) (by omega) hI
  have hψ1 : hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent ≤
      _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y ↑(E.jacobianIdeal N) := by
    rw [hψeq]
    exact ArcNorms.pow_le_setSupNorm_jacobianDets hFJ E y (by omega) (by omega) hI
  have hψpos := lt_of_lt_of_le (pow_pos ht0 F.fittingExponent) hψ1
  obtain ⟨g, J, hg, hδ⟩ := ArcNorms.supNorm_jacobianIdeal_attained hFJ E y (N := N) (by omega) (by omega) hI
  obtain ⟨-, huniq⟩ := hE' k B A F h₃ hh₃ E κ y M₄ N hκ (by omega) (by omega) (by omega) hVN
  obtain ⟨P, ⟨hPT, hPoff, hPd⟩, -⟩ := huniq g J hg (by rw [hδ]; exact hψ1)
  have hPf := hPd.trans_lt (pow_lt_pow_right_of_lt_one₀ ht0 ht1 (show F.fittingExponent < M₄ - F.fittingExponent by omega))
  have hPt := hPd.trans (pow_le_of_le_one ht0.le ht1.le (show M₄ - F.fittingExponent ≠ 0 by omega))
  have hMf := pow_lt_pow_right_of_lt_one₀ ht0 ht1 (show F.fittingExponent < M by omega)
  have hMt := pow_le_of_le_one ht0.le ht1.le (show M ≠ 0 by omega)
  have hge := ArcNorms.newton_norm_ge hFJ E y (M := M) (N := N) (by omega) (by omega) (by omega) hI g J hg hδ P hPT hPoff hPf hPt
  have hle := ArcNorms.newton_norm_le hFJ E y (M := M) (N := N) (by omega) (by omega) (by omega) hI P hPT hPf hPt
  refine ⟨hψ1, ?_, ⟨P, hPT, hPd, ?_, le_antisymm hle hge⟩, ?_⟩
  · intro P' hP'T hP'd
    exact ArcNorms.supNorm_fittingIdeal_eq_jacobianIdeal hFJ E y (by omega) (by omega) hI P' hP'T hP'd
  · intro P' hP'T
    by_cases hcase : arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) <
        hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent ∧
        arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) ≤ hahnNorm (y.toAlgHom E.parameter)
    · exact le_of_mul_le_mul_left (hge.trans (ArcNorms.newton_norm_le hFJ E y (M := M) (N := N) (by omega) (by omega)
        (by omega) hI P' hP'T hcase.1 hcase.2)) hψpos
    · apply le_max_of_le_left
      rw [not_and_or, not_lt, not_le] at hcase
      rcases hcase with h | h
      · exact max_le (hPf.le.trans h) (hMf.le.trans h)
      · exact max_le (hPt.trans h.le) (hMt.trans h.le)
  · constructor
    · rintro ⟨g', J', hg', hext⟩
      refine ⟨P, hPT, ?_⟩
      unfold EtaleCoordinateChart.ambientChartAt EtaleCoordinateChart.ambientChart at hext
      dsimp only at hext
      have hs : y.toAlgHom (E.parameter * E.jacobianDet g' J') ≠ 0 := hext.1
      have hδ'0 : y.toAlgHom (E.jacobianDet g' J') ≠ 0 := by
        intro h
        apply hs
        rw [map_mul, h, mul_zero]
      have hd' : 0 < hahnNorm (y.toAlgHom (E.jacobianDet g' J')) := ArcApproximation.norm_pos hδ'0
      have hδ'ψ : hahnNorm (y.toAlgHom (E.jacobianDet g' J')) ≤
          _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y ↑(E.jacobianIdeal N) :=
        ArcApproximation.norm_apply_le_sup y (ArcNorms.jacobianDets_subset_jacobianIdeal E N ⟨g', hg', J', rfl⟩)
      have hnew : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y ↑(E.newtonIdeal N) ≤
          _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y ↑(E.jacobianIdeal N) *
            hahnNorm (y.toAlgHom E.parameter) ^ M := by
        rw [ArcNorms.supNorm_eq_setSupNorm y ↑(E.newtonIdeal N)]
        refine ArcNorms.setSupNorm_le (fun n' hn' => ?_) (mul_nonneg hψpos.le (pow_nonneg ht0.le M))
        have hdvd := ArcNorms.pow_dvd_of_extendsOverSubalgebra y.toAlgHom _ hext
          (n' * E.parameter * E.jacobianDet g' J' ^ M) (M + 1) (Algebra.subset_adjoin (Or.inr ⟨n', hn', rfl⟩))
        have hn := (HahnNorm.dvd_iff_hahnNorm_le (pow_ne_zero _ hs)).1 hdvd
        simp only [map_mul, map_pow, HahnNorm.hahnNorm_mul, ArcApproximation.norm_pow] at hn
        exact (arcApprox_newton_le_inv M hn ht0 hd').trans (mul_le_mul_of_nonneg_right hδ'ψ (pow_nonneg ht0.le M))
      exact (le_max_left _ _).trans (le_of_mul_le_mul_left (hge.trans (max_eq_right hnew).le) hψpos)
    · rintro ⟨P', hP'T, hP'd⟩
      refine ⟨g, J, hg, ?_⟩
      have hδ0 : 0 < hahnNorm (y.toAlgHom (E.jacobianDet g J)) := hδ ▸ hψpos
      have hδne : y.toAlgHom (E.jacobianDet g J) ≠ 0 := fun h => by
        rw [h, HahnNorm.hahnNorm_zero] at hδ0
        exact lt_irrefl _ hδ0
      have hs : y.toAlgHom (E.parameter * E.jacobianDet g J) ≠ 0 := by
        rw [map_mul]
        exact mul_ne_zero y.2 hδne
      have hle' := ArcNorms.newton_norm_le hFJ E y (M := M) (N := N) (by omega) (by omega) (by omega) hI P' hP'T
        (hP'd.trans_lt hMf) (hP'd.trans hMt)
      have hnew := (le_max_left _ _).trans hle'
      rw [max_eq_right hP'd, ← hδ] at hnew
      unfold EtaleCoordinateChart.ambientChartAt EtaleCoordinateChart.ambientChart
      dsimp only
      refine ArcNorms.extendsOverSubalgebra_integralClosure y.toAlgHom hs _ ?_
      intro x hx
      refine ArcNorms.localizedArc_mem_range_of_mem_adjoin y.toAlgHom hs _ ?_ x hx
      rintro x ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨n', hn', rfl⟩)
      · apply ArcNorms.localizedArc_mem_range_of_hahnNorm_le
        simp only [map_mul, map_pow, HahnNorm.hahnNorm_mul, ArcApproximation.norm_pow]
        exact arcApprox_mul_pow_le M₄ ((ArcApproximation.norm_apply_le_sup y hi).trans hI) hδ0.le
      · have hj' := ArcNorms.localizedArc_mem_range_of_hahnNorm_le y.toAlgHom hs (j * E.parameter) 1 (by
          simp only [map_mul, map_pow, HahnNorm.hahnNorm_mul, ArcApproximation.norm_pow]
          exact arcApprox_jac_le ((ArcApproximation.norm_apply_le_sup y hj).trans hδ.symm.le) ht0.le)
        rwa [pow_one] at hj'
      · apply ArcNorms.localizedArc_mem_range_of_hahnNorm_le
        simp only [map_mul, map_pow, HahnNorm.hahnNorm_mul, ArcApproximation.norm_pow]
        exact arcApprox_newton_le M ((ArcApproximation.norm_apply_le_sup y hn').trans hnew) ht0.le hδ0.le

end Desingularization.FunctorialResolution.FormalTubes
