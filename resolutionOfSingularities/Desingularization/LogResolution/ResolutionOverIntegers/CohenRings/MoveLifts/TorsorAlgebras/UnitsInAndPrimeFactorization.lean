import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.MonomialPullbackConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltProductDataExistence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalityOfNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
namespace MonomialPullback

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension 

section
variable {D : Type*} [CommRing D] [IsDomain D]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.exists_eq_pow_mul_of_dvd_pow_mul {q y z : D} (hq : Prime q) : ∀ n : ℕ, y ∣ q ^ n * z → ∃ (k : ℕ) (y' : D), y = q ^ k * y' ∧ y' ∣ z
  | 0, h => ⟨0, y, by simp, by simpa using h⟩
  | n + 1, h => by
    by_cases hd : q ∣ y
    · obtain ⟨y₁, rfl⟩ := hd
      have h' : y₁ ∣ q ^ n * z := by
        rw [pow_succ', mul_assoc] at h
        exact (mul_dvd_mul_iff_left hq.ne_zero).1 h
      obtain ⟨k, y', e, hy'⟩ := exists_eq_pow_mul_of_dvd_pow_mul hq n h'
      exact ⟨k + 1, y', by rw [e, pow_succ', mul_assoc], hy'⟩
    · obtain ⟨w, hw⟩ := h
      have hqw : q ∣ y * w := ⟨q ^ n * z, by rw [← hw, pow_succ', mul_assoc]⟩
      obtain ⟨w', rfl⟩ := (hq.dvd_or_dvd hqw).resolve_left hd
      have h' : y ∣ q ^ n * z := ⟨w', by
        have : q * (q ^ n * z) = q * (y * w') := by rw [← mul_assoc, ← pow_succ', hw]; ring
        exact mul_left_cancel₀ hq.ne_zero this⟩
      exact exists_eq_pow_mul_of_dvd_pow_mul hq n h'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.exists_eq_unit_mul_prod_pow_of_dvd_prod_pow {r : ℕ} (x : Fin r → D) (hx : ∀ i, Prime (x i) ∨ IsUnit (x i)) (n : Fin r → ℕ)
    (s : Finset (Fin r)) : ∀ y : D, y ∣ ∏ i ∈ s, x i ^ n i →
      ∃ (u : D) (c : Fin r → ℕ), IsUnit u ∧ y = u * ∏ i ∈ s, x i ^ c i := by
  induction s using Finset.induction_on with
  | empty => intro y hy; exact ⟨y, 0, isUnit_of_dvd_one (by simpa using hy), by simp⟩
  | insert a s ha ih =>
    intro y hy
    rw [Finset.prod_insert ha] at hy
    have hrest : ∀ (c : Fin r → ℕ) (k : ℕ),
        ∏ i ∈ insert a s, x i ^ Function.update c a k i = x a ^ k * ∏ i ∈ s, x i ^ c i := by
      intro c k
      rw [Finset.prod_insert ha, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
    rcases hx a with hp | hu
    · obtain ⟨k, y', rfl, hy'⟩ := exists_eq_pow_mul_of_dvd_pow_mul hp (n a) hy
      obtain ⟨u, c, hu, rfl⟩ := ih y' hy'
      exact ⟨u, Function.update c a k, hu, by rw [hrest]; ring⟩
    · have : y ∣ ∏ i ∈ s, x i ^ n i := ((hu.pow (n a)).dvd_mul_left).1 hy
      obtain ⟨u, c, hu2, rfl⟩ := ih y this
      exact ⟨u, Function.update c a 0, hu2, by rw [hrest]; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.exists_eq_pow_mul_not_dvd [IsNoetherianRing D] {q : D} (hq : Prime q) {a : D} (ha : a ≠ 0) :
    ∃ (n : ℕ) (a' : D), a = q ^ n * a' ∧ ¬ q ∣ a' := by
  classical
  have hI : Ideal.span {q} ≠ ⊤ := by rw [Ne, Ideal.span_singleton_eq_top]; exact hq.not_isUnit
  have hinf := Ideal.iInf_pow_eq_bot_of_isDomain _ hI
  have hex : ∃ n, ¬ q ^ (n + 1) ∣ a := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply ha
    have : a ∈ ⨅ i : ℕ, (Ideal.span {q}) ^ i := by
      rw [Ideal.mem_iInf]
      intro i
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      cases i with
      | zero => simp
      | succ i => exact h i
    rw [hinf] at this
    simpa using this
  have hn : ¬ q ^ (Nat.find hex + 1) ∣ a := Nat.find_spec hex
  have hn' : q ^ Nat.find hex ∣ a := by
    rcases hk : Nat.find hex with _ | m
    · simp
    · have := Nat.find_min hex (show m < Nat.find hex by omega)
      exact not_not.1 this
  obtain ⟨a', ha'⟩ := hn'
  refine ⟨Nat.find hex, a', ha', fun hd => hn ?_⟩
  obtain ⟨c, rfl⟩ := hd
  exact ⟨c, by rw [pow_succ, mul_assoc]; exact ha'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.dvd_of_prime_dvd_prime {p q : D} (hp : Prime p) (hq : Prime q) (h : p ∣ q) : q ∣ p := by
  obtain ⟨c, rfl⟩ := h
  rcases hq.dvd_or_dvd (dvd_refl (p * c)) with h1 | h1
  · exact h1
  · obtain ⟨d, hd⟩ := h1
    exfalso
    apply hp.not_isUnit
    have : p * c * 1 = p * c * (p * d) := by
      conv_lhs => rw [mul_one]
      conv_lhs => rw [hd]
      ring
    have h2 := mul_left_cancel₀ hq.ne_zero this
    exact IsUnit.of_mul_eq_one d h2.symm
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.prod_pow_comp_eq_prod_pow_sum_fiber {r : ℕ} {M : Type*} [CommMonoid M] (f : Fin r → M) (ρ : Fin r → Fin r) (c : Fin r → ℕ) :
    ∏ i, f (ρ i) ^ c i = ∏ e, f e ^ (∑ i ∈ Finset.univ.filter (fun i => ρ i = e), c i) := by
  rw [← Finset.prod_fiberwise Finset.univ ρ]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

end MonomialPullback
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
namespace MonomialPullback

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart 

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) :=
  ⟨pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact pow_mem ha.2.2 n⟩
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {a : K} (ha : IsUnitIn R a) : IsUnitIn R' a := ⟨h ha.1, ha.2.1, h ha.2.2⟩
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsUnitIn R) (fun _ _ => isUnitIn_mul) (isUnitIn_one R) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnit_of_isUnitIn {R : Subalgebra k K} {x : R} (h : IsUnitIn R (x : K)) : IsUnit x :=
  ⟨⟨x, ⟨(x : K)⁻¹, h.2.2⟩, Subtype.ext (mul_inv_cancel₀ h.2.1), Subtype.ext (inv_mul_cancel₀ h.2.1)⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_of_isUnit {R : Subalgebra k K} {x : R} (h : IsUnit x) : IsUnitIn R (x : K) := by
  obtain ⟨v, rfl⟩ := h
  have e : ((v : R) : K) * (((v⁻¹ : Rˣ) : R) : K) = 1 := by
    exact congrArg (fun z : R => (z : K)) (Units.mul_inv v)
  have h0 : ((v : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
  refine ⟨(v : R).2, h0, ?_⟩
  rw [inv_eq_of_mul_eq_one_right e]
  exact ((v⁻¹ : Rˣ) : R).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_of_pow {R : Subalgebra k K} {X : K} (hX : X ∈ R) {n : ℕ} (hn : 0 < n) (h : IsUnitIn R (X ^ n)) : IsUnitIn R X := by
  have hX0 : X ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_pow hn.ne'])
  refine ⟨hX, hX0, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : X⁻¹ = X ^ m * (X ^ (m + 1))⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hX0), one_mul]
  rw [e]
  exact mul_mem (pow_mem hX m) h.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.eq_of_pow_mul_eq_pow_mul {R : Subalgebra k K} {X : K} (hX : X ∈ nonUnitsIn R) (hX0 : X ≠ 0) :
    ∀ {a b : ℕ} {w w' : K}, IsUnitIn R w → IsUnitIn R w' → X ^ a * w = X ^ b * w' → a = b := by
  have key : ∀ {a b : ℕ} {w w' : K}, IsUnitIn R w → IsUnitIn R w' → X ^ a * w = X ^ b * w' → a < b → False := by
    intro a b w w' hw hw' h hab
    obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
    have e : X ^ (d + 1) = w * w'⁻¹ := by
      rw [pow_add, mul_assoc] at h
      have h2 := mul_left_cancel₀ (pow_ne_zero a hX0) h
      rw [h2, mul_assoc, mul_inv_cancel₀ hw'.2.1, mul_one]
    exact hX.2 (isUnitIn_of_pow hX.1 (Nat.succ_pos d) (e ▸ isUnitIn_mul hw (isUnitIn_inv hw')))
  intro a b w w' hw hw' h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (key hw hw' h hab).elim
  · exact hab
  · exact (key hw' hw h.symm hab).elim

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.localizationAt_anti {A : Subalgebra k K} {p q : Ideal A} (h : q ≤ p) : localizationAt A p ≤ localizationAt A q := by
  unfold localizationAt
  apply Algebra.adjoin_mono
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨b, fun h' => hb (h h'), rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.prime_or_isUnit_localizationAt {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) {a : A} (ha : Prime a) :
    Prime (⟨(a : K), Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt A P a.2⟩ : localizationAt A P) ∨ IsUnit (⟨(a : K), Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt A P a.2⟩ : localizationAt A P) := by
  by_cases haP : a ∈ P
  · left
    have ha0 : (a : K) ≠ 0 := fun h => ha.ne_zero (Subtype.ext h)
    refine ⟨fun h => ha0 (congrArg Subtype.val h), fun hu => ((isUnitIn_localizationAt_iff hP a).1 (isUnitIn_of_isUnit hu)) haP, ?_⟩
    rintro x y ⟨z, hz⟩
    obtain ⟨x₁, s, hs, hx⟩ := (mem_localizationAt_iff hP).1 x.2
    obtain ⟨y₁, t, ht, hy⟩ := (mem_localizationAt_iff hP).1 y.2
    obtain ⟨z₁, w, hw, hzz⟩ := (mem_localizationAt_iff hP).1 z.2
    have hK : (x : K) * y = a * z := congrArg Subtype.val hz
    have hs0 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hs
    have ht0 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem ht
    have hw0 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hw
    have e : x₁ * y₁ * w = a * (z₁ * s * t) := by
      apply Subtype.ext
      rw [hx, hy, hzz] at hK
      push_cast
      field_simp at hK
      linear_combination hK
    rcases ha.dvd_or_dvd (⟨_, e⟩ : a ∣ x₁ * y₁ * w) with h1 | h1
    · rcases ha.dvd_or_dvd h1 with h2 | h2
      · left
        obtain ⟨c, hc⟩ := h2
        refine ⟨⟨(c : K) / s, (mem_localizationAt_iff hP).2 ⟨c, s, hs, rfl⟩⟩, Subtype.ext ?_⟩
        show (x : K) = a * (c / s)
        rw [hx, hc]; push_cast; ring
      · right
        obtain ⟨c, hc⟩ := h2
        refine ⟨⟨(c : K) / t, (mem_localizationAt_iff hP).2 ⟨c, t, ht, rfl⟩⟩, Subtype.ext ?_⟩
        show (y : K) = a * (c / t)
        rw [hy, hc]; push_cast; ring
    · obtain ⟨d, hd⟩ := h1
      exact absurd (hd ▸ P.mul_mem_right d haP) hw
  · right
    exact isUnit_of_isUnitIn (isUnitIn_localizationAt_of_not_mem haP)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.mem_localizationAt_span_or_inv_mem {A : Subalgebra k K} [IsNoetherianRing A] (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b)
    {q : A} (hq : Prime q) : ∀ x : K, x ∈ localizationAt A (Ideal.span {q}) ∨ x⁻¹ ∈ localizationAt A (Ideal.span {q}) := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
  by_cases ha0 : a = 0
  · left; rw [ha0, zero_div]; exact zero_mem _
  have ha0' : (⟨a, ha⟩ : A) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have hb0' : (⟨b, hb⟩ : A) ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
  obtain ⟨s, a', hs, ha'⟩ := exists_eq_pow_mul_not_dvd hq ha0'
  obtain ⟨t, b', ht, hb'⟩ := exists_eq_pow_mul_not_dvd hq hb0'
  have hna : a' ∉ Ideal.span {q} := by rwa [Ideal.mem_span_singleton]
  have hnb : b' ∉ Ideal.span {q} := by rwa [Ideal.mem_span_singleton]
  have eA : a = (q : K) ^ s * a' := by have := congrArg Subtype.val hs; simpa using this
  have eB : b = (q : K) ^ t * b' := by have := congrArg Subtype.val ht; simpa using this
  have hq0 : (q : K) ≠ 0 := fun h => hq.ne_zero (Subtype.ext h)
  have ha'0 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hna
  have hb'0 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hnb
  have hqm : (q : K) ∈ localizationAt A (Ideal.span {q}) := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt _ _ q.2
  rcases le_total t s with hts | hst
  · left
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
    have e : a / b = (q : K) ^ d * a' * (b' : K)⁻¹ := by rw [eA, eB, pow_add]; field_simp
    rw [e]
    exact mul_mem (mul_mem (pow_mem hqm d) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt _ _ a'.2)) (isUnitIn_localizationAt_of_not_mem hnb).2.2
  · right
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    have e : (a / b)⁻¹ = (q : K) ^ d * b' * (a' : K)⁻¹ := by rw [eA, eB, pow_add]; field_simp
    rw [e]
    exact mul_mem (mul_mem (pow_mem hqm d) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt _ _ b'.2)) (isUnitIn_localizationAt_of_not_mem hna).2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.exists_pow_eq_mul_of_mem_spanIn {R : Subalgebra k K} {T : Set K} {y : K} (hy : y ∈ R)
    (hT : ∀ g ∈ T, g ∈ R ∧ ∃ n : ℕ, ∃ c ∈ R, g ^ n = c * y) :
    ∀ z ∈ spanIn R T, ∃ n : ℕ, ∃ c ∈ R, z ^ n = c * y := by
  let I : Ideal R := Ideal.span {⟨y, hy⟩}
  have key : ∀ z ∈ spanIn R T, ∃ hz : z ∈ R, (⟨z, hz⟩ : R) ∈ I.radical := by
    intro z hz
    unfold spanIn at hz
    induction hz using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨hgR, n, c, hc, e⟩ := hT g hg
      exact ⟨hgR, n, Ideal.mem_span_singleton'.2 ⟨⟨c, hc⟩, Subtype.ext (by simp [e])⟩⟩
    | zero => exact ⟨zero_mem _, I.radical.zero_mem⟩
    | add a b _ _ ha hb =>
      obtain ⟨ha1, ha2⟩ := ha
      obtain ⟨hb1, hb2⟩ := hb
      exact ⟨add_mem ha1 hb1, I.radical.add_mem ha2 hb2⟩
    | smul r a _ ha =>
      obtain ⟨ha1, ha2⟩ := ha
      exact ⟨mul_mem r.2 ha1, I.radical.mul_mem_left r ha2⟩
  intro z hz
  obtain ⟨hzR, n, hn⟩ := key z hz
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
  exact ⟨n, c, c.2, by have := congrArg Subtype.val hc; simpa using this.symm⟩

end

end MonomialPullback
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
