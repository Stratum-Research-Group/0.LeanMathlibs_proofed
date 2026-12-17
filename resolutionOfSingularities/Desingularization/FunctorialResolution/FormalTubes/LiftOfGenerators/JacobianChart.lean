import Desingularization.FunctorialResolution.FormalTubes.AmbientChartConditions
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes
namespace LiftOfGenerators

variable {R : Type u} [CommRing R]

lemma mem_range_of_isIntegral {t : R} (ht : t ∈ nonZeroDivisors R) (hic : IntegrallyClosedAtParameter t)
    (z : Localization.Away t) (hz : IsIntegral R z) :
    z ∈ (algebraMap R (Localization.Away t)).range := by
  have hinj : Function.Injective (algebraMap R (Localization.Away t)) :=
    IsLocalization.injective (Localization.Away t) (Submonoid.powers_le.mpr ht)
  obtain ⟨j, b, hb⟩ := IsLocalization.Away.surj t z
  obtain ⟨p, hp, hpz⟩ := hz
  have h1 : Polynomial.eval₂ (algebraMap R (Localization.Away t)) (algebraMap R _ b) (p.scaleRoots (t ^ j)) = 0 := by
    have := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap R (Localization.Away t)) (s := t ^ j) hpz
    rwa [map_pow, mul_comm _ z, hb] at this
  have h2 : (p.scaleRoots (t ^ j)).eval b = 0 :=
    hinj (by rw [map_zero, ← Polynomial.eval₂_hom]; exact h1)
  have e1 : ∑ i : Fin p.natDegree, p.coeff (p.natDegree - 1 - i.1) * t ^ (j * (i.1 + 1)) * b ^ (p.natDegree - 1 - i.1)
      = ∑ i ∈ Finset.range p.natDegree, p.coeff i * (t ^ j) ^ (p.natDegree - i) * b ^ i := by
    rw [← Finset.sum_range_reflect, ← Fin.sum_univ_eq_sum_range
      (fun i => p.coeff (p.natDegree - 1 - i) * (t ^ j) ^ (p.natDegree - (p.natDegree - 1 - i)) * b ^ (p.natDegree - 1 - i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hi := i.isLt
    have he : p.natDegree - (p.natDegree - 1 - i.1) = i.1 + 1 := by omega
    rw [he, ← pow_mul]
  have key : b ^ p.natDegree + ∑ i : Fin p.natDegree,
      p.coeff (p.natDegree - 1 - i.1) * t ^ (j * (i.1 + 1)) * b ^ (p.natDegree - 1 - i.1) = 0 := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ] at h2
    simp only [Polynomial.coeff_scaleRoots, Nat.sub_self, pow_zero, mul_one, hp.coeff_natDegree, one_mul] at h2
    rw [e1, add_comm]
    exact h2
  obtain ⟨r, hr⟩ := hic b j p.natDegree (fun i => p.coeff (p.natDegree - 1 - i.1)) key
  refine ⟨r, ?_⟩
  have hu : IsUnit (algebraMap R (Localization.Away t) t ^ j) := (IsLocalization.Away.algebraMap_isUnit t).pow j
  apply hu.mul_right_cancel
  rw [hb, hr, map_mul, map_pow, mul_comm]

variable {A : Type u} [CommRing A]

lemma isUnit_image_of_dvd (y : A →+* R) (s : A) {t : R} {m : ℕ} (hst : y s ∣ t ^ m) :
    IsUnit ((algebraMap R (Localization.Away t)).comp y s) := by
  obtain ⟨c, hc⟩ := hst
  have hu : IsUnit (algebraMap R (Localization.Away t) (t ^ m)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit t).pow m
  refine isUnit_of_dvd_unit ⟨algebraMap R _ c, ?_⟩ hu
  rw [hc, map_mul]
  rfl

noncomputable def awayLift (y : A →+* R) (s : A) {t : R} {m : ℕ} (hst : y s ∣ t ^ m) :
    Localization.Away s →+* Localization.Away t :=
  IsLocalization.Away.lift s (isUnit_image_of_dvd y s hst)

lemma awayLift_algebraMap (y : A →+* R) (s : A) {t : R} {m : ℕ} (hst : y s ∣ t ^ m) (a : A) :
    awayLift y s hst (algebraMap A _ a) = algebraMap R (Localization.Away t) (y a) := by
  exact IsLocalization.Away.lift_eq s (isUnit_image_of_dvd y s hst) a

lemma awayLift_generator_mem_range (y : A →+* R) (s : A) {t : R} {m : ℕ} (hst : y s ∣ t ^ m) (a : A) (n : ℕ) (hd : y s ^ n ∣ y a) :
    awayLift y s hst (algebraMap A _ a * IsLocalization.Away.invSelf s ^ n) ∈
      (algebraMap R (Localization.Away t)).range := by
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, ?_⟩
  have hinv : awayLift y s hst (IsLocalization.Away.invSelf s) * algebraMap R (Localization.Away t) (y s) = 1 := by
    rw [← awayLift_algebraMap y s hst s, ← map_mul, mul_comm _ (algebraMap A _ s), IsLocalization.Away.mul_invSelf, map_one]
  rw [map_mul, map_pow, awayLift_algebraMap, hc, map_mul, map_pow]
  calc algebraMap R (Localization.Away t) c
      = algebraMap R (Localization.Away t) c *
          (awayLift y s hst (IsLocalization.Away.invSelf s) * algebraMap R (Localization.Away t) (y s)) ^ n := by
        rw [hinv, one_pow, mul_one]
    _ = _ := by ring

private noncomputable def rangeEquiv {t : R} (ht : t ∈ nonZeroDivisors R) :
    R ≃+* (algebraMap R (Localization.Away t)).range :=
  RingEquiv.ofBijective (algebraMap R (Localization.Away t)).rangeRestrict
    ⟨fun a b h => IsLocalization.injective (Localization.Away t) (Submonoid.powers_le.mpr ht) (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

private noncomputable def liftOfRange {X : Type*} [CommRing X] {t : R} (ht : t ∈ nonZeroDivisors R)
    (f : X →+* Localization.Away t) (hf : ∀ x, f x ∈ (algebraMap R (Localization.Away t)).range) : X →+* R :=
  (rangeEquiv ht).symm.toRingHom.comp (f.codRestrict _ hf)

private theorem algebraMap_liftOfRange {X : Type*} [CommRing X] {t : R} (ht : t ∈ nonZeroDivisors R)
    (f : X →+* Localization.Away t) (hf : ∀ x, f x ∈ (algebraMap R (Localization.Away t)).range) (x : X) :
    algebraMap R (Localization.Away t) (liftOfRange ht f hf x) = f x :=
  congrArg Subtype.val ((rangeEquiv ht).apply_symm_apply (f.codRestrict _ hf x))

theorem exists_lift_integralClosure (y : A →+* R) (s : A) {t : R} (ht : t ∈ nonZeroDivisors R) (hic : IntegrallyClosedAtParameter t) {m : ℕ}
    (hst : y s ∣ t ^ m) (G : Set (Localization.Away s))
    (hG : ∀ x ∈ G, ∃ (a : A) (n : ℕ), x = algebraMap A _ a * IsLocalization.Away.invSelf s ^ n ∧ y s ^ n ∣ y a) :
    ∃ β : (integralClosure (Algebra.adjoin A G) (Localization.Away s)).restrictScalars A →+* R,
      β.comp (algebraMap A _) = y := by
  have hinj : Function.Injective (algebraMap R (Localization.Away t)) :=
    IsLocalization.injective (Localization.Away t) (Submonoid.powers_le.mpr ht)
  have hS : ∀ x ∈ Algebra.adjoin A G, awayLift y s hst x ∈ (algebraMap R (Localization.Away t)).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, n, rfl, hd⟩ := hG x hx
      exact awayLift_generator_mem_range y s hst a n hd
    | algebraMap a => exact ⟨y a, (awayLift_algebraMap y s hst a).symm⟩
    | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
    | mul x z _ _ hx hz => rw [map_mul]; exact mul_mem hx hz
  let φ : Algebra.adjoin A G →+* R :=
    liftOfRange ht ((awayLift y s hst).comp (Algebra.adjoin A G).val.toRingHom) (fun x => hS x.1 x.2)
  have hφ : (algebraMap R (Localization.Away t)).comp φ =
      (awayLift y s hst).comp (algebraMap (Algebra.adjoin A G) (Localization.Away s)) :=
    RingHom.ext fun x => algebraMap_liftOfRange ht _ _ x
  have hC : ∀ x ∈ integralClosure (Algebra.adjoin A G) (Localization.Away s),
      awayLift y s hst x ∈ (algebraMap R (Localization.Away t)).range :=
    fun x hx => mem_range_of_isIntegral ht hic _ (IsIntegral.map_of_comp_eq φ (awayLift y s hst) hφ hx)
  refine ⟨liftOfRange ht ((awayLift y s hst).comp
    ((integralClosure (Algebra.adjoin A G) (Localization.Away s)).restrictScalars A).val.toRingHom)
    (fun x => hC x.1 ((Subalgebra.mem_restrictScalars _).mp x.2)), ?_⟩
  refine RingHom.ext fun a => hinj ?_
  exact (algebraMap_liftOfRange ht _ _ _).trans (awayLift_algebraMap y s hst a)

end LiftOfGenerators

theorem jacobianChartLift : AmbientChartLifting.{u} := by
  intro k B _ _ _ F A _ _ E N M₄ M δ R _ y hT hic hV hJ hN
  have hpow : E.parameter ^ (F.fittingExponent + 1) ∈ E.jacobianIdeal N := by
    unfold EtaleCoordinateChart.jacobianIdeal
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  obtain ⟨c, hc⟩ := hJ _ hpow
  unfold EtaleCoordinateChart.ambientChart
  dsimp only
  refine LiftOfGenerators.exists_lift_integralClosure y (E.parameter * δ) hT hic (m := F.fittingExponent + 1 + 1)
    ⟨c, ?_⟩ _ ?_
  · rw [map_mul, pow_succ, ← map_pow, hc]
    ring
  · intro x hx
    rcases hx with (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨n', hn, rfl⟩
    · refine ⟨i * δ ^ M₄, M₄, rfl, ?_⟩
      obtain ⟨d, hd⟩ := hV i hi
      exact ⟨d, by simp only [map_mul, map_pow, hd]; ring⟩
    · refine ⟨j * E.parameter, 1, by rw [pow_one], ?_⟩
      obtain ⟨d, hd⟩ := hJ j hj
      exact ⟨d, by simp only [map_mul, pow_one, hd]; ring⟩
    · refine ⟨n' * E.parameter * δ ^ M, M + 1, rfl, ?_⟩
      obtain ⟨d, hd⟩ := hN n' hn
      exact ⟨d, by simp only [map_mul, map_pow, hd]; ring⟩

theorem fittingChartLift : FittingChartLifting.{u} := by
  intro k B _ _ _ F A _ _ E δ R _ β hT hic hF
  obtain ⟨c, hc⟩ := hF _ F.parameter_pow_mem_fittingIdeal
  unfold EtaleCoordinateChart.fittingChart
  dsimp only
  refine LiftOfGenerators.exists_lift_integralClosure β (F.parameter * E.restriction δ) hT hic
    (m := F.fittingExponent + 1) ⟨c, ?_⟩ _ ?_
  · rw [map_mul, pow_succ, ← map_pow, hc]
    ring
  · rintro x ⟨f, hf, rfl⟩
    refine ⟨f * F.parameter, 1, by rw [pow_one], ?_⟩
    obtain ⟨d, hd⟩ := hF f hf
    exact ⟨d, by simp only [map_mul, pow_one, hd]; ring⟩

end Desingularization.FunctorialResolution.FormalTubes
