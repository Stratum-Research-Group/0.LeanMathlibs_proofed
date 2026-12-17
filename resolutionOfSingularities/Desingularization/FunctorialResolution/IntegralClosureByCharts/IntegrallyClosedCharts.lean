import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosureIdeal
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralOverIdeal
import Mathlib.RingTheory.Valuation.LocalSubring
namespace Desingularization.FunctorialResolution.IntegralClosureByCharts.IntegrallyClosedCharts
open Polynomial

universe u

section

variable {A : Type u} [CommRing A] [IsDomain A]

private noncomputable def reesEvaluation (L : Ideal A) (ξ : FractionRing A) : reesAlgebra L →+* FractionRing A :=
  (Polynomial.eval₂RingHom (algebraMap A (FractionRing A)) ξ⁻¹).comp (reesAlgebra L).val.toRingHom

private theorem reesEvaluation_apply (L : Ideal A) (ξ : FractionRing A) (p : reesAlgebra L) :
    reesEvaluation L ξ p = (p : A[X]).eval₂ (algebraMap A (FractionRing A)) ξ⁻¹ := rfl

private theorem integralClosure_eq_of_rees_polynomial (L : Ideal A) (x : A) (p : A[X]) (hp : p ∈ reesAlgebra L) (h0 : p.coeff 0 = 0)
    (he : p.eval₂ (algebraMap A (FractionRing A)) (algebraMap A (FractionRing A) x)⁻¹ = 1) (hx : x ≠ 0) :
    _root_.Desingularization.FunctorialResolution.IntegralClosurePowers.IsIntegralOverIdeal L x := by
  set ξ := algebraMap A (FractionRing A) x with hξdef
  have hξ : ξ ≠ 0 := by
    rw [hξdef, Ne, ← map_zero (algebraMap A (FractionRing A))]
    exact fun h => hx (IsFractionRing.injective A (FractionRing A) h)
  set N := p.natDegree
  have hsum : ξ ^ N = ∑ k ∈ Finset.range (N + 1),
      algebraMap A (FractionRing A) (p.coeff k) * ξ ^ (N - k) := by
    have h1 := congrArg (· * ξ ^ N) he
    simp only [one_mul] at h1
    rw [← h1, eval₂_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [pow_sub₀ ξ hξ hk', inv_pow]; ring
  refine ⟨N, fun i => -p.coeff i, fun i => neg_mem ((mem_reesAlgebra_iff L p).mp hp i), ?_⟩
  apply IsFractionRing.injective A (FractionRing A)
  simp only [map_add, map_sum, map_mul, map_pow, map_neg, map_zero]
  have hr : ∑ i ∈ Finset.range N, -algebraMap A (FractionRing A) (p.coeff (N - i)) * ξ ^ i
      = -∑ k ∈ Finset.range N, algebraMap A (FractionRing A) (p.coeff (k + 1)) * ξ ^ (N - (k + 1)) := by
    rw [← Finset.sum_range_reflect
      (fun k => algebraMap A (FractionRing A) (p.coeff (k + 1)) * ξ ^ (N - (k + 1))) N,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show N - 1 - i + 1 = N - i by omega, show N - (N - i) = i by omega]; ring
  rw [hr, hsum, Finset.sum_range_succ', h0, map_zero, zero_mul, add_zero, add_neg_cancel]

private theorem mem_valuationSubring_of_mem_chart (V : ValuationSubring (FractionRing A))
    (hA : ∀ a : A, algebraMap A (FractionRing A) a ∈ V) (𝔞 : Ideal A) (f : A)
    (hf : algebraMap A (FractionRing A) f ≠ 0)
    (h𝔞 : ∀ g ∈ 𝔞, algebraMap A (FractionRing A) g * (algebraMap A (FractionRing A) f)⁻¹ ∈ V)
    (z : Localization.Away (algebraMap A (FractionRing A) f))
    (hz : z ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f) :
    IsLocalization.Away.lift (algebraMap A (FractionRing A) f) (g := RingHom.id (FractionRing A))
      (isUnit_iff_ne_zero.mpr hf) z ∈ V := by
  set ψ := IsLocalization.Away.lift (algebraMap A (FractionRing A) f)
    (S := Localization.Away (algebraMap A (FractionRing A) f)) (g := RingHom.id (FractionRing A))
    (isUnit_iff_ne_zero.mpr hf) with hψdef
  have hψK : ∀ y : FractionRing A, ψ (algebraMap (FractionRing A) (Localization.Away (algebraMap A (FractionRing A) f)) y) = y := fun y =>
    IsLocalization.Away.lift_eq (algebraMap A (FractionRing A) f) _ y
  have hψA : ∀ a : A, ψ (algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) a) = algebraMap A (FractionRing A) a := fun a => by
    rw [IsScalarTower.algebraMap_apply A (FractionRing A) (Localization.Away (algebraMap A (FractionRing A) f)) a, hψK]
  have hψinv : ψ (IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f)) = (algebraMap A (FractionRing A) f)⁻¹ := by
    have h := congrArg ψ (IsLocalization.Away.mul_invSelf (S := (Localization.Away (algebraMap A (FractionRing A) f))) (algebraMap A (FractionRing A) f))
    rw [map_mul, map_one, hψK] at h
    exact (eq_inv_of_mul_eq_one_right h)
  let W : Subalgebra A (Localization.Away (algebraMap A (FractionRing A) f)) :=
    { (V.toSubring.comap ψ).toSubsemiring with
      algebraMap_mem' := fun a => by
        show ψ (algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) a) ∈ V
        rw [hψA]; exact hA a }
  have hAd : Algebra.adjoin A {y | ∃ g ∈ 𝔞, y = algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) g * IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f)} ≤ W := by
    refine Algebra.adjoin_le ?_
    rintro y ⟨g, hg, rfl⟩
    show ψ (algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) g * IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f)) ∈ V
    rw [map_mul, hψA, hψinv]; exact h𝔞 g hg
  set Ad := Algebra.adjoin A {y | ∃ g ∈ 𝔞, y = algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) g * IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f)}
  have hz' : IsIntegral Ad z := hz
  let ρ : Ad →+* V := (ψ.comp (Ad.val : Ad →ₐ[A] (Localization.Away (algebraMap A (FractionRing A) f))).toRingHom).codRestrict V (fun a => hAd a.2)
  have hint : IsIntegral V (ψ z) := by
    obtain ⟨p, hpm, hpe⟩ := hz'
    refine ⟨p.map ρ, hpm.map ρ, ?_⟩
    rw [eval₂_map]
    have hc : (algebraMap V (FractionRing A)).comp ρ = ψ.comp (algebraMap Ad (Localization.Away (algebraMap A (FractionRing A) f))) := by
      ext a; rfl
    rw [hc, ← hom_eval₂, hpe, map_zero]
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hint
  rw [← hy]; exact y.2

private theorem exists_generator_dividing_all (V : ValuationSubring (FractionRing A))
    (hA : ∀ a : A, algebraMap A (FractionRing A) a ∈ V) (𝔞 : Ideal A) {n : ℕ} (c : Fin n → A)
    (hc : Ideal.span (Set.range c) = 𝔞) (h𝔞 : 𝔞 ≠ ⊥) :
    ∃ i, algebraMap A (FractionRing A) (c i) ≠ 0 ∧
      ∀ g ∈ 𝔞, algebraMap A (FractionRing A) g * (algebraMap A (FractionRing A) (c i))⁻¹ ∈ V := by
  classical
  have hinj := IsFractionRing.injective A (FractionRing A)
  have hne : (Finset.univ.filter fun i => c i ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply h𝔞
    rw [← hc, Ideal.span_eq_bot]
    rintro _ ⟨i, rfl⟩
    exact not_not.mp (h (Finset.mem_univ i))
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _
    (fun i => V.valuation (algebraMap A (FractionRing A) (c i))) hne
  have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hγ : algebraMap A (FractionRing A) (c i) ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap A (FractionRing A))]; exact fun h => hci (hinj h)
  refine ⟨i, hγ, ?_⟩
  have hj : ∀ j, algebraMap A (FractionRing A) (c j) * (algebraMap A (FractionRing A) (c i))⁻¹ ∈ V := by
    intro j
    by_cases hcj : c j = 0
    · rw [hcj, map_zero, zero_mul]; exact V.zero_mem
    · rw [← V.valuation_le_one_iff, ← div_eq_mul_inv, map_div₀]
      have hpos : 0 < V.valuation (algebraMap A (FractionRing A) (c i)) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hγ)
      rw [div_le_one₀ hpos]
      exact hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
  intro g hg
  rw [← hc] at hg
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hg
  simp only [smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
  refine sum_mem fun j _ => ?_
  rw [mul_assoc]
  exact mul_mem (hA _) (hj j)

end

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.mem_integralClosure_of_forall_chart : _root_.Desingularization.FunctorialResolution.GoodSetups.IntegralClosureDetectedByCharts.{u} := by
  intro A _ _ 𝔞 L n c hc h𝔞 x hx
  by_cases hx0 : x = 0
  · rw [hx0]
    exact _root_.Desingularization.FunctorialResolution.IntegralClosurePowers.mem_integralClosureSet_of_integral L 0 (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.IsIntegralOverIdeal.of_mem L.zero_mem)
  have hinj := IsFractionRing.injective A (FractionRing A)
  set ξ := algebraMap A (FractionRing A) x with hξdef
  have hξ : ξ ≠ 0 := by
    rw [hξdef, Ne, ← map_zero (algebraMap A (FractionRing A))]; exact fun h => hx0 (hinj h)
  let J : Ideal (reesAlgebra L) :=
    RingHom.ker (Polynomial.constantCoeff.comp (reesAlgebra L).val.toRingHom)
  let I : Ideal (reesEvaluation L ξ).range := J.map (reesEvaluation L ξ).rangeRestrict
  by_cases hI : I = ⊤
  · have h1 : (1 : (reesEvaluation L ξ).range) ∈ I := hI ▸ Submodule.mem_top
    obtain ⟨p, hpJ, hp1⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (reesEvaluation L ξ).rangeRestrict_surjective).mp h1
    have h0 : (p : A[X]).coeff 0 = 0 := by
      have := RingHom.mem_ker.mp hpJ
      simpa [Polynomial.constantCoeff_apply] using this
    have he : (p : A[X]).eval₂ (algebraMap A (FractionRing A)) ξ⁻¹ = 1 := by
      rw [← reesEvaluation_apply]; exact congrArg Subtype.val hp1
    exact _root_.Desingularization.FunctorialResolution.IntegralClosurePowers.mem_integralClosureSet_of_integral L x (integralClosure_eq_of_rees_polynomial L x p p.2 h0 he hx0)
  exfalso
  obtain ⟨V, hSV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hA : ∀ a : A, algebraMap A (FractionRing A) a ∈ V := by
    intro a
    apply hSV
    refine ⟨algebraMap A (reesAlgebra L) a, ?_⟩
    show (algebraMap A A[X] a).eval₂ _ _ = _
    rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, eval₂_C]
  have hT : ∀ l ∈ L, ∃ m ∈ IsLocalRing.maximalIdeal V,
      (m : FractionRing A) = algebraMap A (FractionRing A) l * ξ⁻¹ := by
    intro l hl
    let q : reesAlgebra L := ⟨monomial 1 l, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hl)⟩
    have hqJ : q ∈ J := by
      rw [RingHom.mem_ker]
      show Polynomial.constantCoeff (monomial 1 l) = 0
      simp [Polynomial.constantCoeff_apply, Polynomial.coeff_monomial_apply]
    have hmem := hIV ⟨_, Ideal.mem_map_of_mem _ hqJ, rfl⟩
    rw [← V.image_maximalIdeal] at hmem
    obtain ⟨m, hm, hmeq⟩ := hmem
    refine ⟨m, hm, ?_⟩
    rw [hmeq]
    show (monomial 1 l).eval₂ _ _ = _
    rw [eval₂_monomial, pow_one]
  obtain ⟨i, hγ, hgen⟩ := exists_generator_dividing_all V hA 𝔞 c hc h𝔞
  set B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 (c i)
  set ψ := IsLocalization.Away.lift (algebraMap A (FractionRing A) (c i))
    (S := Localization.Away (algebraMap A (FractionRing A) (c i)))
    (g := RingHom.id (FractionRing A)) (isUnit_iff_ne_zero.mpr hγ)
  let Φ : B →+* V := (ψ.comp (B.val.toRingHom)).codRestrict V
    (fun z => mem_valuationSubring_of_mem_chart V hA 𝔞 (c i) hγ hgen z z.2)
  have hΦ : ∀ a : A, (Φ (algebraMap A B a) : FractionRing A) = algebraMap A (FractionRing A) a := by
    intro a
    show ψ (algebraMap A (Localization.Away (algebraMap A (FractionRing A) (c i))) a) = _
    rw [IsScalarTower.algebraMap_apply A (FractionRing A)
      (Localization.Away (algebraMap A (FractionRing A) (c i))) a]
    exact IsLocalization.Away.lift_eq _ _ _
  let ξV : V := ⟨ξ, hA x⟩
  have hle : L.map (Φ.comp (algebraMap A B)) ≤ Ideal.span {ξV} * IsLocalRing.maximalIdeal V := by
    rw [Ideal.map_le_iff_le_comap]
    intro l hl
    obtain ⟨m, hm, hmeq⟩ := hT l hl
    rw [Ideal.mem_comap]
    have : Φ.comp (algebraMap A B) l = ξV * m := by
      apply Subtype.ext
      rw [RingHom.comp_apply, hΦ]
      show _ = ξ * (m : FractionRing A)
      rw [hmeq, mul_comm (algebraMap A (FractionRing A) l), ← mul_assoc, mul_inv_cancel₀ hξ, one_mul]
    rw [this]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self ξV) hm
  have hxV : ξV ∈ Ideal.span {ξV} * IsLocalRing.maximalIdeal V := by
    apply hle
    rw [← Ideal.map_map]
    have h := Ideal.mem_map_of_mem Φ (hx i)
    have e : Φ (algebraMap A B x) = ξV := Subtype.ext (hΦ x)
    rw [e] at h; exact h
  obtain ⟨m, hm, hme⟩ := Ideal.mem_span_singleton_mul.mp hxV
  have hξV : ξV ≠ 0 := fun h => hξ (congrArg Subtype.val h)
  have hm1 : m = 1 := mul_left_cancel₀ hξV (hme.trans (mul_one ξV).symm)
  rw [hm1] at hm
  exact (IsLocalRing.maximalIdeal.isMaximal V).ne_top ((Ideal.eq_top_iff_one _).mpr hm)

end Desingularization.FunctorialResolution.IntegralClosureByCharts.IntegrallyClosedCharts
