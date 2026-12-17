import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Foundations.SeparablePoint

noncomputable section

namespace LargeCharacteristic

namespace LaurentDescent

open Polynomial

variable {p : ℕ} {k k₁ : Type*} [Field k] [Field k₁]

theorem mem_range_of_eval₂_eq_zero [Fact p.Prime] [CharP k p] [CharP k₁ p] [IsSepClosed k]
    {j : k →+* k₁} (hj : IsPSeparable p j) {a : k₁} {P : k[X]} (hP : P ≠ 0)
    (h : P.eval₂ j a = 0) : a ∈ j.range := by
  let _ : Algebra k k₁ := j.toAlgebra
  have halg : IsAlgebraic k a := ⟨P, hP, by rw [aeval_def]; exact h⟩
  have : Algebra.IsAlgebraic k (IntermediateField.adjoin k {a}) :=
    IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  obtain ⟨m, y, hy⟩ := IsPurelyInseparable.pow_mem k p
    (⟨a, IntermediateField.mem_adjoin_simple_self k a⟩ : IntermediateField.adjoin k {a})
  have hy' : j y = a ^ p ^ m := congrArg Subtype.val hy
  exact hj.mem_range_of_pow_mem ⟨y, hy'⟩

theorem exists_eval₂_constantCoeff_eq_zero {j : k →+* k₁} {g : PowerSeries k₁}
    {Q : (PowerSeries k)[X]} (hQ : Q ≠ 0) (h : Q.eval₂ (PowerSeries.map j) g = 0) :
    ∃ P : k[X], P ≠ 0 ∧ P.eval₂ j (PowerSeries.constantCoeff (R := k₁) g) = 0 := by
  classical
  have hne : Q.support.Nonempty := Polynomial.support_nonempty.2 hQ
  set Sd : Finset ℕ := Q.support.image fun i => (Q.coeff i).order.toNat with hSd
  have hSne : Sd.Nonempty := hne.image _
  set d := Sd.min' hSne with hd
  obtain ⟨i₀, hi₀, hi₀d⟩ := Finset.mem_image.1 (Finset.min'_mem _ hSne)
  have hdvd : ∀ i, (PowerSeries.X : PowerSeries k) ^ d ∣ Q.coeff i := by
    intro i
    by_cases hi : i ∈ Q.support
    · rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      have hle : d ≤ (Q.coeff i).order.toNat :=
        Finset.min'_le Sd _ (Finset.mem_image.2 ⟨i, hi, rfl⟩)
      have hne0 : Q.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
      refine PowerSeries.coeff_of_lt_order m ?_
      have hfin := PowerSeries.order_finite_iff_ne_zero.2 hne0
      rw [← ENat.natCast_toNat hfin.ne]
      exact_mod_cast lt_of_lt_of_le hm hle
    · rw [Polynomial.notMem_support_iff.1 hi]
      exact dvd_zero _
  obtain ⟨Q', hQ'⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ Q).2 hdvd
  have hX : (PowerSeries.X : PowerSeries k₁) ^ d ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have h' : Q'.eval₂ (PowerSeries.map j) g = 0 := by
    rw [hQ', Polynomial.eval₂_mul, Polynomial.eval₂_C, map_pow, PowerSeries.map_X] at h
    exact (mul_eq_zero.1 h).resolve_left hX
  have hc : PowerSeries.constantCoeff (R := k) (Q'.coeff i₀) ≠ 0 := by
    have hne0 : Q.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.1 hi₀
    have h1 := PowerSeries.coeff_order hne0
    rw [hi₀d, hQ', Polynomial.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos le_rfl,
      Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    exact h1
  refine ⟨Q'.map (PowerSeries.constantCoeff (R := k)), fun h0 => hc ?_, ?_⟩
  · have := congrArg (fun P => Polynomial.coeff P i₀) h0
    simpa using this
  · have h2 := congrArg (PowerSeries.constantCoeff (R := k₁)) h'
    rw [Polynomial.hom_eval₂, map_zero] at h2
    rw [Polynomial.eval₂_map]
    have e : (PowerSeries.constantCoeff (R := k₁)).comp (PowerSeries.map j) =
        j.comp (PowerSeries.constantCoeff (R := k)) := by
      ext a
      simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_map]
    rw [← e]
    exact h2

variable [Algebra (LaurentSeries k) (LaurentSeries k₁)]

theorem constantCoeff_mem_range [Fact p.Prime] [CharP k p] [CharP k₁ p] [IsSepClosed k]
    {j : k →+* k₁} (hj : IsPSeparable p j)
    (hK : ∀ a : PowerSeries k, algebraMap (LaurentSeries k) (LaurentSeries k₁)
      (HahnSeries.ofPowerSeries ℤ k a) = HahnSeries.ofPowerSeries ℤ k₁ (PowerSeries.map j a))
    {g : PowerSeries k₁} (hg : IsIntegral (LaurentSeries k) (HahnSeries.ofPowerSeries ℤ k₁ g)) :
    PowerSeries.constantCoeff (R := k₁) g ∈ j.range := by
  obtain ⟨P, hPm, hP⟩ := hg
  set Q := IsLocalization.integerNormalization (nonZeroDivisors (PowerSeries k)) P with hQdef
  have hQ : Q ≠ 0 := by
    rw [hQdef, Ne, IsFractionRing.integerNormalization_eq_zero_iff]
    exact hPm.ne_zero
  have h1 := IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors (PowerSeries k))
    (algebraMap (LaurentSeries k) (LaurentSeries k₁)) P hP
  have e : (algebraMap (LaurentSeries k) (LaurentSeries k₁)).comp
      (algebraMap (PowerSeries k) (LaurentSeries k)) =
      (HahnSeries.ofPowerSeries ℤ k₁).comp (PowerSeries.map j) := by
    ext1 a
    rw [RingHom.comp_apply, LaurentSeries.coe_algebraMap, hK]
    rfl
  rw [e, ← Polynomial.hom_eval₂] at h1
  have h2 : Q.eval₂ (PowerSeries.map j) g = 0 :=
    HahnSeries.ofPowerSeries_injective (by rw [h1, map_zero])
  obtain ⟨P', hP'0, hP'⟩ := exists_eval₂_constantCoeff_eq_zero hQ h2
  exact mem_range_of_eval₂_eq_zero hj hP'0 hP'

theorem coeff_mem_range [Fact p.Prime] [CharP k p] [CharP k₁ p] [IsSepClosed k]
    {j : k →+* k₁} (hj : IsPSeparable p j)
    (hK : ∀ a : PowerSeries k, algebraMap (LaurentSeries k) (LaurentSeries k₁)
      (HahnSeries.ofPowerSeries ℤ k a) = HahnSeries.ofPowerSeries ℤ k₁ (PowerSeries.map j a))
    (m : ℕ) : ∀ g : PowerSeries k₁,
      IsIntegral (LaurentSeries k) (HahnSeries.ofPowerSeries ℤ k₁ g) →
        PowerSeries.coeff m g ∈ j.range := by
  induction m with
  | zero =>
    intro g hg
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_mem_range hj hK hg
  | succ m ih =>
    intro g hg
    obtain ⟨y, hy⟩ := constantCoeff_mem_range hj hK hg
    set g' : PowerSeries k₁ := PowerSeries.mk fun i => PowerSeries.coeff (i + 1) g with hg'
    have hsplit := PowerSeries.eq_shift_mul_X_add_const g
    rw [← hg'] at hsplit
    set t : LaurentSeries k := HahnSeries.ofPowerSeries ℤ k PowerSeries.X with ht
    have ht1 : algebraMap (LaurentSeries k) (LaurentSeries k₁) t =
        HahnSeries.ofPowerSeries ℤ k₁ PowerSeries.X := by
      rw [ht, hK, PowerSeries.map_X]
    have hX0 : HahnSeries.ofPowerSeries ℤ k₁ (PowerSeries.X : PowerSeries k₁) ≠ 0 := by
      rw [Ne, ← map_zero (HahnSeries.ofPowerSeries ℤ k₁)]
      exact fun h => PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective h)
    have hc : HahnSeries.ofPowerSeries ℤ k₁ (PowerSeries.C (PowerSeries.constantCoeff g)) =
        algebraMap (LaurentSeries k) (LaurentSeries k₁)
          (HahnSeries.ofPowerSeries ℤ k (PowerSeries.C y)) := by
      rw [hK, PowerSeries.map_C, hy]
    have key : HahnSeries.ofPowerSeries ℤ k₁ g' =
        (HahnSeries.ofPowerSeries ℤ k₁ g - algebraMap (LaurentSeries k) (LaurentSeries k₁)
          (HahnSeries.ofPowerSeries ℤ k (PowerSeries.C y))) *
            algebraMap (LaurentSeries k) (LaurentSeries k₁) t⁻¹ := by
      have hsum : HahnSeries.ofPowerSeries ℤ k₁ g = HahnSeries.ofPowerSeries ℤ k₁ g' *
          HahnSeries.ofPowerSeries ℤ k₁ PowerSeries.X +
            HahnSeries.ofPowerSeries ℤ k₁ (PowerSeries.C (PowerSeries.constantCoeff g)) := by
        conv_lhs => rw [hsplit]
        rw [map_add, map_mul]
      rw [map_inv₀, ht1, ← hc, hsum, add_sub_cancel_right, mul_inv_cancel_right₀ hX0]
    have hint : IsIntegral (LaurentSeries k) (HahnSeries.ofPowerSeries ℤ k₁ g') := by
      rw [key]
      exact (hg.sub isIntegral_algebraMap).mul isIntegral_algebraMap
    have h3 := ih g' hint
    rwa [hg', PowerSeries.coeff_mk] at h3

theorem algebraMap_single {j : k →+* k₁}
    (hK : ∀ a : PowerSeries k, algebraMap (LaurentSeries k) (LaurentSeries k₁)
      (HahnSeries.ofPowerSeries ℤ k a) = HahnSeries.ofPowerSeries ℤ k₁ (PowerSeries.map j a))
    (m : ℤ) : algebraMap (LaurentSeries k) (LaurentSeries k₁) (HahnSeries.single m (1 : k)) =
      HahnSeries.single m (1 : k₁) := by
  have hnat : ∀ n : ℕ, algebraMap (LaurentSeries k) (LaurentSeries k₁)
      (HahnSeries.single (n : ℤ) (1 : k)) = HahnSeries.single (n : ℤ) (1 : k₁) := by
    intro n
    rw [← HahnSeries.ofPowerSeries_X_pow, hK, map_pow, PowerSeries.map_X,
      HahnSeries.ofPowerSeries_X_pow]
  have hinv0 : ∀ a : ℤ,
      (HahnSeries.single (-a) (1 : k) : LaurentSeries k) = (HahnSeries.single a (1 : k))⁻¹ := by
    intro a
    refine eq_inv_of_mul_eq_one_left ?_
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
    rfl
  have hinv1 : ∀ a : ℤ,
      (HahnSeries.single (-a) (1 : k₁) : LaurentSeries k₁) = (HahnSeries.single a (1 : k₁))⁻¹ := by
    intro a
    refine eq_inv_of_mul_eq_one_left ?_
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
    rfl
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact hnat n
  · rw [hinv0, hinv1, map_inv₀, hnat]

theorem mem_range_of_isIntegral [Fact p.Prime] [CharP k p] [CharP k₁ p] [IsSepClosed k]
    {j : k →+* k₁} (hj : IsPSeparable p j)
    (hK : ∀ a : PowerSeries k, algebraMap (LaurentSeries k) (LaurentSeries k₁)
      (HahnSeries.ofPowerSeries ℤ k a) = HahnSeries.ofPowerSeries ℤ k₁ (PowerSeries.map j a))
    {x : LaurentSeries k₁} (hx : IsIntegral (LaurentSeries k) x) :
    x ∈ (algebraMap (LaurentSeries k) (LaurentSeries k₁)).range := by
  classical
  have hg : HahnSeries.ofPowerSeries ℤ k₁ x.powerSeriesPart =
      algebraMap (LaurentSeries k) (LaurentSeries k₁) (HahnSeries.single (-x.order) 1) * x := by
    rw [LaurentSeries.ofPowerSeries_powerSeriesPart, algebraMap_single hK]
  have hgi : IsIntegral (LaurentSeries k) (HahnSeries.ofPowerSeries ℤ k₁ x.powerSeriesPart) := by
    rw [hg]
    exact isIntegral_algebraMap.mul hx
  have hc := fun m => coeff_mem_range hj hK m x.powerSeriesPart hgi
  choose y hy using hc
  have hG : PowerSeries.map j (PowerSeries.mk y) = x.powerSeriesPart := by
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hy]
  refine ⟨HahnSeries.single x.order 1 * HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk y), ?_⟩
  rw [map_mul, algebraMap_single hK, hK, hG]
  exact LaurentSeries.single_order_mul_powerSeriesPart x

theorem irreducible_map [Fact p.Prime] [CharP k p] [CharP k₁ p] [IsSepClosed k]
    {j : k →+* k₁} (hj : IsPSeparable p j)
    (hK : ∀ a : PowerSeries k, algebraMap (LaurentSeries k) (LaurentSeries k₁)
      (HahnSeries.ofPowerSeries ℤ k a) = HahnSeries.ofPowerSeries ℤ k₁ (PowerSeries.map j a))
    {f : (LaurentSeries k)[X]} (hf : Irreducible f) (hm : f.Monic) :
    Irreducible (f.map (algebraMap (LaurentSeries k) (LaurentSeries k₁))) := by
  have hmap := hm.map (algebraMap (LaurentSeries k) (LaurentSeries k₁))
  have hlift : ∀ a : (LaurentSeries k₁)[X], a.Monic →
      a ∣ f.map (algebraMap (LaurentSeries k) (LaurentSeries k₁)) →
      ∃ A : (LaurentSeries k)[X], A.map (algebraMap (LaurentSeries k) (LaurentSeries k₁)) = a ∧
        A.natDegree = a.natDegree := by
    intro a ha hdvd
    have hl : a ∈ Polynomial.lifts (algebraMap (LaurentSeries k) (LaurentSeries k₁)) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      obtain ⟨c, hc⟩ := mem_range_of_isIntegral hj hK
        (Polynomial.isIntegral_coeff_of_dvd f a hm ha hdvd i)
      exact ⟨c, hc⟩
    obtain ⟨A, hA, hAdeg, -⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ha
    exact ⟨A, hA, hAdeg⟩
  rw [hmap.irreducible_iff_natDegree]
  refine ⟨fun h1 => ?_, fun a b ha hb hab => ?_⟩
  · have h2 : f = 1 := Polynomial.map_injective _
      (algebraMap (LaurentSeries k) (LaurentSeries k₁)).injective (by rw [h1, Polynomial.map_one])
    exact hf.not_isUnit (h2 ▸ isUnit_one)
  · obtain ⟨A, hA, hAd⟩ := hlift a ha ⟨b, hab.symm⟩
    obtain ⟨B, hB, hBd⟩ := hlift b hb ⟨a, by rw [← hab, mul_comm]⟩
    have hAB : A * B = f := Polynomial.map_injective _
      (algebraMap (LaurentSeries k) (LaurentSeries k₁)).injective
      (by rw [Polynomial.map_mul, hA, hB, hab])
    rcases hf.isUnit_or_isUnit hAB.symm with hu | hu
    · left
      rw [← hAd]
      exact Polynomial.natDegree_eq_zero_of_isUnit hu
    · right
      rw [← hBd]
      exact Polynomial.natDegree_eq_zero_of_isUnit hu

end LaurentDescent

end LargeCharacteristic

end
