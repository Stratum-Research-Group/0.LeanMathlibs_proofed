import Desingularization.FunctorialResolution.FormalTubes.TaylorCharts.CompletedParameter
import Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.Approximants
universe u

namespace Desingularization.FunctorialResolution.FormalTubes
namespace TaylorCharts

variable {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}

lemma cramer_mem_span_jacobianDets (E : EtaleCoordinateChart F A) (N : ℕ) (g' : Fin E.codim → A) (hg' : ∀ i, g' i ∈ E.vanishingIdeal N)
    (J' : Fin E.codim ↪ Fin E.numCoords) (l : Fin E.numCoords) (i : Fin E.codim) :
    (E.jacobianMatrix g' J').cramer (fun j => E.derivation l (g' j)) i ∈ Ideal.span (E.jacobianDets N) := by
  rw [Matrix.cramer_apply]
  by_cases hl : ∃ m, m ≠ i ∧ J' m = l
  · obtain ⟨m, hmi, rfl⟩ := hl
    rw [Matrix.det_zero_of_column_eq hmi (fun r => by
      simp [Matrix.updateCol_apply, hmi, EtaleCoordinateChart.jacobianMatrix.eq_1])]
    exact Ideal.zero_mem _
  · have hinj : Function.Injective (Function.update (⇑J') i l) := by
      intro a b hab
      simp only [Function.update_apply] at hab
      split_ifs at hab with ha hb hb
      · exact ha.trans hb.symm
      · exact absurd ⟨b, hb, hab.symm⟩ hl
      · exact absurd ⟨a, ha, hab⟩ hl
      · exact J'.injective hab
    have hmem : ((E.jacobianMatrix g' J').updateCol i (fun j => E.derivation l (g' j))).det ∈ E.jacobianDets N := by
      rw [EtaleCoordinateChart.jacobianDets.eq_1]
      refine ⟨g', hg', ⟨_, hinj⟩, ?_⟩
      rw [EtaleCoordinateChart.jacobianDet.eq_1]
      congr 1
      ext r j
      by_cases hj : j = i
      · subst hj; simp [Matrix.updateCol_apply, EtaleCoordinateChart.jacobianMatrix.eq_1]
      · simp [Matrix.updateCol_apply, hj, EtaleCoordinateChart.jacobianMatrix.eq_1]
    exact Ideal.subset_span hmem

lemma cramer_self (E : EtaleCoordinateChart F A) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) (l i : Fin E.codim) :
    (E.jacobianMatrix g J).cramer (fun j => E.derivation (J l) (g j)) i = if l = i then E.jacobianDet g J else 0 := by
  rw [Matrix.cramer_row_self (E.jacobianMatrix g J) (fun j => E.derivation (J l) (g j)) l
      (fun j => by simp [EtaleCoordinateChart.jacobianMatrix.eq_1]),
    Pi.single_apply, EtaleCoordinateChart.jacobianDet.eq_1]
  by_cases h : l = i
  · subst h; simp
  · simp [h, Ne.symm h]

end TaylorCharts

open TaylorCharts

private lemma taylor_sub_mem_span_sq {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A]
    {F : GenericallySmoothFamily k B} (E : EtaleCoordinateChart F A) {S : Type u} [CommRing S] (y₀ Y : A →+* S)
    (hk : ∀ r : k, Y (algebraMap k A r) = y₀ (algebraMap k A r)) (t : S) (h0T : y₀ E.parameter = t)
    (hYT : Y E.parameter = t) (z : Fin E.numCoords → S) (m : ℕ) (hm : 0 < m) (hz : ∀ l, z l ∈ Ideal.span {t ^ m})
    (hYy : ∀ l, Y (E.coord l) = y₀ (E.coord l) + z l) (hmod : ∀ a, Y a - y₀ a ∈ Ideal.span {t}) (a : A) :
    Y a - y₀ a - ∑ l, z l * y₀ (E.derivation l a) ∈ Ideal.span {t ^ (2 * m)} := by
  letI : Algebra k S := (y₀.comp (algebraMap k A)).toAlgebra
  let y₀' : A →ₐ[k] S := { y₀ with commutes' := fun _ => rfl }
  let Y' : A →ₐ[k] S := { Y with commutes' := fun r => hk r }
  have hz1 : ∀ l, z l ∈ Ideal.span {t} := fun l =>
    Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self t hm.ne') (hz l)
  have h := TaylorCharts.taylor_expansion_etale E.parameter E.numCoords E.coord E.derivation E.etale_coordinates
    E.derivation_parameter E.derivation_coord y₀' Y' z t h0T hYT hYy hz1 hmod (2 * m) a
  have hle : Ideal.span (Set.range z) ^ 2 ≤ Ideal.span {t ^ (2 * m)} := by
    have h1 : Ideal.span (Set.range z) ≤ Ideal.span {t ^ m} :=
      Ideal.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hz l)
    rw [pow_two, two_mul, pow_add, ← Ideal.span_singleton_mul_span_singleton]
    exact Ideal.mul_mono h1 h1
  exact sup_le hle le_rfl h

set_option maxHeartbeats 1000000 in
theorem taylor_chart_divisibility : TaylorChartDivisibility.{u} := by
  intro k B _ _ _ F A _ _ E M₄ M N hM₄ heM hMN g J hg Y hYk hYT hYJ hYo hYmod
  set e := F.fittingExponent with he_def
  set ι := algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) with hι
  set t := ι (E.chartParameter g J) with ht
  obtain ⟨c, hc⟩ : ∃ c : A →+* E.completedChartPolynomials g J, c = ι.comp (E.constantMap g J) := ⟨_, rfl⟩
  have hcapp : ∀ a, c a = ι (E.constantMap g J a) := fun a => by rw [hc]; rfl
  have h0T : c E.parameter = t := by
    rw [hcapp, ht]
  have hMpos : 0 < M := by omega
  obtain ⟨z, hz_def⟩ : ∃ z : Fin E.numCoords → E.completedChartPolynomials g J,
      z = NewtonFamilies.extendByZero J (fun j => t ^ M * ι (MvPolynomial.X j)) := ⟨_, rfl⟩
  have hz : ∀ l, z l ∈ Ideal.span {t ^ M} := by
    rw [hz_def]
    exact NewtonFamilies.extendByZero_mem J _ _ (fun j => Ideal.mem_span_singleton.2 (dvd_mul_right _ _))
  have hYy : ∀ l, Y (E.coord l) = c (E.coord l) + z l := by
    intro l
    by_cases hl : l ∈ Set.range J
    · obtain ⟨j, rfl⟩ := hl
      rw [hYJ j, hz_def, NewtonFamilies.extendByZero_apply_embedding, hcapp]
    · rw [hYo l hl, hz_def, NewtonFamilies.extendByZero_apply_of_not_mem J _ hl, add_zero, hcapp]
  have hT2 : ∀ a, Y a - c a - ∑ l, z l * c (E.derivation l a) ∈ Ideal.span {t ^ (2 * M)} :=
    taylor_sub_mem_span_sq E c Y (fun r => by rw [hYk r, hcapp]) t h0T hYT z M hMpos hz hYy
      (fun a => Ideal.mem_span_singleton.2 (by rw [hcapp]; exact hYmod a))
  have hsumT : ∀ a, ∑ l, z l * c (E.derivation l a) ∈ Ideal.span {t ^ M} := fun a =>
    Ideal.sum_mem _ (fun l _ => Ideal.mul_mem_right _ _ (hz l))
  have h2M : Ideal.span {t ^ (2 * M)} ≤ Ideal.span {t ^ M} :=
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow t (by omega))
  have hTM : ∀ a, t ^ M ∣ Y a - c a := fun a => by
    have h := Ideal.add_mem _ (h2M (hT2 a)) (hsumT a)
    rwa [sub_add_cancel, Ideal.mem_span_singleton] at h
  have hvan : ∀ n a, a ∈ E.vanishingIdeal n → t ^ n ∣ c a := fun n a ha => by
    have h := TaylorCharts.completedConstantMap_mem_of_mem_vanishingIdeal E g J n a ha
    rw [Ideal.mem_span_singleton] at h
    rw [hcapp]
    exact h
  obtain ⟨q, hq⟩ := TaylorCharts.completedConstantMap_jacobianDet_dvd E g J
  replace hq : c (E.jacobianDet g J) * q = t ^ e := by rw [hcapp]; exact hq
  obtain ⟨u, hu⟩ := hTM (E.jacobianDet g J)
  have htM : t ^ M = t * t ^ (M - e - 1) * t ^ e := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  obtain ⟨v, hv⟩ := CompletionComparison.isUnit_one_add_mul
    (TaylorCharts.completedChartPolynomials_isAdicComplete E g J) (t ^ (M - e - 1) * q * u)
  replace hv : (v : E.completedChartPolynomials g J) = 1 + t * (t ^ (M - e - 1) * q * u) := hv
  have hYΔ : Y (E.jacobianDet g J) = c (E.jacobianDet g J) * v := by
    rw [hv]
    linear_combination hu + u * htM - (u * t * t ^ (M - e - 1)) * hq
  have hcΔ : c (E.jacobianDet g J) = Y (E.jacobianDet g J) * ↑v⁻¹ := by
    rw [hYΔ, mul_assoc, Units.mul_inv, mul_one]
  have hP : ∀ x, c (E.jacobianDet g J) ∣ x → Y (E.jacobianDet g J) ∣ x := fun x hx => by
    rw [hcΔ] at hx
    exact (dvd_mul_right _ _).trans hx
  have hte : ∀ n, e ≤ n → c (E.jacobianDet g J) ∣ t ^ n := fun n hn =>
    ⟨q * t ^ (n - e), by rw [← mul_assoc, hq, ← pow_add]; congr 1; omega⟩
  have hjd : ∀ x, x ∈ Ideal.span (E.jacobianDets N) → c (E.jacobianDet g J) ∣ c x := fun x hx => by
    have h := TaylorCharts.completedConstantMap_mem_of_mem_span_jacobianDets E g J N x hx
    have h' : c x ∈ Ideal.span {c (E.jacobianDet g J)} ⊔ Ideal.span {t ^ N} := by
      rw [hcapp, hcapp]; exact h
    rw [← Ideal.mem_span_singleton]
    exact sup_le le_rfl (Ideal.span_singleton_le_span_singleton.2 (hte N (by omega))) h'
  have hNewt : ∀ (g' : Fin E.codim → A), (∀ i, g' i ∈ E.vanishingIdeal N) → ∀ (J' : Fin E.codim ↪ Fin E.numCoords) i,
      Y (E.newtonVector g' J' i) - ∑ l, z l * c ((E.jacobianMatrix g' J').cramer (fun j => E.derivation l (g' j)) i) ∈
        Ideal.span {t ^ (2 * M)} := by
    intro g' hg' J' i
    have key : ∀ r, Y ((E.jacobianMatrix g' J').adjugate i r) * Y (g' r) -
        c ((E.jacobianMatrix g' J').adjugate i r) * ∑ l, z l * c (E.derivation l (g' r)) ∈ Ideal.span {t ^ (2 * M)} := by
      intro r
      have h1 : Y (g' r) - ∑ l, z l * c (E.derivation l (g' r)) ∈ Ideal.span {t ^ (2 * M)} := by
        have hcg : c (g' r) ∈ Ideal.span {t ^ (2 * M)} :=
          Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow t hMN) (Ideal.mem_span_singleton.2 (hvan N _ (hg' r)))
        have h := Ideal.add_mem _ (hT2 (g' r)) hcg
        convert h using 1
        ring
      have h2 : (Y ((E.jacobianMatrix g' J').adjugate i r) - c ((E.jacobianMatrix g' J').adjugate i r)) *
          ∑ l, z l * c (E.derivation l (g' r)) ∈ Ideal.span {t ^ (2 * M)} := by
        obtain ⟨a₁, ha₁⟩ := hTM ((E.jacobianMatrix g' J').adjugate i r)
        obtain ⟨a₂, ha₂⟩ := Ideal.mem_span_singleton.1 (hsumT (g' r))
        rw [Ideal.mem_span_singleton, ha₁, ha₂]
        exact ⟨a₁ * a₂, by ring⟩
      have h := Ideal.add_mem _ (Ideal.mul_mem_left _ (Y ((E.jacobianMatrix g' J').adjugate i r)) h1) h2
      convert h using 1
      ring
    have hsum := Ideal.sum_mem (Ideal.span {t ^ (2 * M)}) (fun r (_ : r ∈ Finset.univ) => key r)
    convert hsum using 1
    rw [Finset.sum_sub_distrib, EtaleCoordinateChart.newtonVector.eq_1]
    simp only [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    have : Y a = (Y a - c a) + c a := by ring
    rw [this]
    exact dvd_add ((pow_dvd_pow t hM₄).trans (hTM a)) (hvan M₄ a ha)
  · intro a ha
    rw [EtaleCoordinateChart.jacobianIdeal.eq_1] at ha
    have hle : E.vanishingIdeal N ⊔ Ideal.span (E.jacobianDets N) ⊔ Ideal.span {E.parameter ^ (e + 1)} ≤
        Ideal.comap c (Ideal.span {c (E.jacobianDet g J)}) := by
      refine sup_le (sup_le ?_ ?_) ?_
      · intro x hx
        rw [Ideal.mem_comap, Ideal.mem_span_singleton]
        exact (hte N (by omega)).trans (hvan N x hx)
      · intro x hx
        rw [Ideal.mem_comap, Ideal.mem_span_singleton]
        exact hjd x hx
      · rw [Ideal.span_le]
        rintro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx, SetLike.mem_coe, Ideal.mem_comap, map_pow, h0T, Ideal.mem_span_singleton]
        exact hte _ (by omega)
    have hca := hle ha
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hca
    have : Y a = (Y a - c a) + c a := by ring
    rw [this]
    exact hP _ (dvd_add ((hte M heM.le).trans (hTM a)) hca)
  · intro a ha
    rw [EtaleCoordinateChart.newtonIdeal.eq_1] at ha
    have hle : Ideal.span (E.newtonEntries N) ≤ Ideal.comap Y (Ideal.span {t ^ M * Y (E.jacobianDet g J)}) := by
      rw [Ideal.span_le]
      intro x hx
      rw [EtaleCoordinateChart.newtonEntries.eq_1] at hx
      obtain ⟨g', hg', J', i, rfl⟩ := hx
      rw [SetLike.mem_coe, Ideal.mem_comap]
      have h1 := hNewt g' hg' J' i
      have h2 : Ideal.span {t ^ (2 * M)} ≤ Ideal.span {t ^ M * Y (E.jacobianDet g J)} := by
        rw [Ideal.span_singleton_le_span_singleton, two_mul, pow_add]
        exact mul_dvd_mul_left _ (hP _ (hte M heM.le))
      have h3 : ∑ l, z l * c ((E.jacobianMatrix g' J').cramer (fun j => E.derivation l (g' j)) i) ∈
          Ideal.span {t ^ M * Y (E.jacobianDet g J)} := by
        refine Ideal.sum_mem _ (fun l _ => ?_)
        rw [Ideal.mem_span_singleton]
        exact mul_dvd_mul (Ideal.mem_span_singleton.1 (hz l))
          (hP _ (hjd _ (TaylorCharts.cramer_mem_span_jacobianDets E N g' hg' J' l i)))
      have h := Ideal.add_mem _ (h2 h1) h3
      rwa [sub_add_cancel] at h
    have hYa := hle ha
    rwa [Ideal.mem_comap, Ideal.mem_span_singleton] at hYa
  · intro i
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (hNewt g hg J i)
    have hsum : ∑ l, z l * c ((E.jacobianMatrix g J).cramer (fun j => E.derivation l (g j)) i) =
        t ^ M * ι (MvPolynomial.X i) * c (E.jacobianDet g J) := by
      rw [hz_def, NewtonFamilies.sum_extendByZero_mul]
      simp only [TaylorCharts.cramer_self]
      simp [apply_ite c, Finset.sum_ite_eq']
    have ht2M : t ^ (2 * M) = t ^ M * t ^ (M - e) * t ^ e := by
      rw [mul_assoc, ← pow_add, ← pow_add]
      congr 1
      omega
    have htT : t ^ (M - e) = t * t ^ (M - e - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hvV : (v : E.completedChartPolynomials g J) * ↑v⁻¹ = 1 := Units.mul_inv v
    refine ⟨↑v⁻¹ * (q * r - q * u * ι (MvPolynomial.X i)), ?_⟩
    have hN : Y (E.newtonVector g J i) = c (E.jacobianDet g J) * t ^ M * (ι (MvPolynomial.X i) + t ^ (M - e) * (q * r)) := by
      linear_combination hr + hsum + r * ht2M - (r * t ^ M * t ^ (M - e)) * hq
    rw [hN, hcΔ]
    linear_combination (Y (E.jacobianDet g J) * t ^ M * ι (MvPolynomial.X i)) * hvV -
      (Y (E.jacobianDet g J) * t ^ M * ι (MvPolynomial.X i) * ↑v⁻¹) * hv +
      (Y (E.jacobianDet g J) * t ^ M * ι (MvPolynomial.X i) * ↑v⁻¹ * q * u) * htT

end Desingularization.FunctorialResolution.FormalTubes
