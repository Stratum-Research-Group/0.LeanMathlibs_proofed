import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees AddMonoidAlgebra Polynomial TensorProduct
open scoped nonZeroDivisors

section

lemma isIntegral_of_monic_equation {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {x : S} {n : ℕ} (c : ℕ → R)
    (h : x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap R S (c (i + 1)) * x ^ (n - i) = 0) :
    IsIntegral R x := by
  classical
  refine ⟨X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), C (c (i + 1)) * X ^ (n - i), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    have : n - i < n + 1 := by have := Finset.mem_range.1 hi; omega
    exact_mod_cast this
  · simpa [Polynomial.eval₂_finsetSum] using h

lemma integral_equation_scale {K : Type*} [CommRing K] (d x : K) (n : ℕ) (c : ℕ → K) :
    (d * x) ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), d ^ (i + 1) * c (i + 1) * (d * x) ^ (n - i) =
      d ^ (n + 1) * (x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), c (i + 1) * x ^ (n - i)) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hd : d ^ (n + 1) = d ^ (i + 1) * d ^ (n - i) := by
      rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega
    rw [hd, mul_pow]
    ring

end

section

lemma integralOverIdeal_self_iff {R : Type u} [CommRing R] (I : Ideal R) (r : R) :
    IsIntegralOverIdeal (K := R) I r ↔ r ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet I := by
  constructor
  · rintro ⟨n, a, ha, h⟩
    have hmem : ∀ i, monomial i (a i) ∈ reesAlgebra I := fun i => by
      rw [mem_reesAlgebra_iff]
      intro j
      rw [Polynomial.coeff_monomial_apply]
      split_ifs with hij
      · subst hij; exact ha _
      · exact zero_mem _
    show IsIntegral (reesAlgebra I) (monomial 1 r : R[X])
    refine isIntegral_of_monic_equation (n := n) (fun i => (⟨monomial i (a i), hmem i⟩ : reesAlgebra I)) ?_
    show (monomial 1 r : R[X]) ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), monomial (i + 1) (a (i + 1)) * (monomial 1 r) ^ (n - i) = 0
    simp only [Polynomial.monomial_pow, one_mul, Polynomial.monomial_mul_monomial]
    have hs : ∀ i ∈ Finset.range (n + 1), monomial (i + 1 + (n - i)) (a (i + 1) * r ^ (n - i)) =
        monomial (n + 1) (a (i + 1) * r ^ (n - i)) := fun i hi => by
      rw [show i + 1 + (n - i) = n + 1 by have := Finset.mem_range.1 hi; omega]
    rw [Finset.sum_congr rfl hs, ← map_sum, ← map_add]
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [h, map_zero]
  · intro hr
    obtain ⟨p, hp, hpr⟩ := hr
    set m := p.natDegree with hm
    have hcoef : ∑ j ∈ Finset.range (m + 1), ((p.coeff j : reesAlgebra I) : R[X]).coeff (m - j) * r ^ j = 0 := by
      have h := congrArg (fun q : R[X] => q.coeff m) hpr
      simp only [Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [Polynomial.monomial_pow, one_mul, ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc,
        Polynomial.coeff_mul_X_pow', if_pos (by omega), Polynomial.coeff_mul_C]
      rfl
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp h0
      rw [hp1, Polynomial.eval₂_one] at hpr
      have h10 : (1 : R) = 0 := by simpa using congrArg (fun q : R[X] => q.coeff 0) hpr
      haveI : Subsingleton R := subsingleton_of_zero_eq_one h10.symm
      exact ⟨0, 0, fun _ => zero_mem _, Subsingleton.elim _ _⟩
    · obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      refine ⟨n, fun i => ((p.coeff (n + 1 - i) : reesAlgebra I) : R[X]).coeff i,
        fun i => (mem_reesAlgebra_iff I _).1 (p.coeff (n + 1 - i)).2 i, ?_⟩
      have htop : p.coeff (n + 1) = 1 := by rw [← hn, hm]; exact hp.coeff_natDegree
      rw [hn, Finset.sum_range_succ, ← Finset.sum_range_reflect, htop, Nat.sub_self] at hcoef
      simp only [OneMemClass.coe_one, Polynomial.coeff_one_zero, one_mul] at hcoef
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [← hcoef, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [show n + 1 - 1 - i = n - i by omega, show n + 1 - (n - i) = i + 1 by omega,
        show n + 1 - (i + 1) = n - i by omega]

lemma integralOverIdeal_scale_up {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (hinj : Function.Injective (algebraMap A K)) {I : Ideal A} {x : K} (hx : IsIntegralOverIdeal I x) {δ e : A}
    (he : algebraMap A K δ * x = algebraMap A K e) : IsIntegralOverIdeal (K := A) (Ideal.span {δ} * I) e := by
  obtain ⟨n, a, ha, hx⟩ := hx
  refine ⟨n, fun i => δ ^ i * a i, fun i => ?_, ?_⟩
  · rw [mul_pow]
    exact Ideal.mul_mem_mul (by rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _) (ha i)
  · apply hinj
    have key := integral_equation_scale (algebraMap A K δ) x n (fun i => algebraMap A K (a i))
    rw [hx, mul_zero, he] at key
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, Algebra.algebraMap_self, RingHom.id_apply]
    linear_combination key

lemma integralOverIdeal_scale_down {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {I : Ideal A} {δ e : A}
    (he : IsIntegralOverIdeal (K := A) (Ideal.span {δ} * I) e) (hδ : IsUnit (algebraMap A K δ)) {x : K}
    (hx : algebraMap A K δ * x = algebraMap A K e) : IsIntegralOverIdeal I x := by
  obtain ⟨n, a, ha, he⟩ := he
  have hb : ∀ i, ∃ b ∈ I ^ i, δ ^ i * b = a i := fun i => by
    have h := ha i
    rw [mul_pow, Ideal.span_singleton_pow, Ideal.mem_span_singleton_mul] at h
    exact h
  choose b hbI hb using hb
  refine ⟨n, b, hbI, ?_⟩
  have key := integral_equation_scale (algebraMap A K δ) x n (fun i => algebraMap A K (b i))
  rw [hx] at key
  have he' := congrArg (algebraMap A K) he
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, Algebra.algebraMap_self, RingHom.id_apply, ← hb] at he'
  have h0 : algebraMap A K δ ^ (n + 1) * (x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap A K (b (i + 1)) * x ^ (n - i)) = 0 := by
    rw [← key]; linear_combination he'
  exact (hδ.pow _).mul_right_eq_zero.1 h0

lemma integralOverIdeal_map {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB]
    [Algebra B KB] [Algebra A B] (φK : K →+* KB)
    (hφ : φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) {I : Ideal A} {x : K}
    (hx : IsIntegralOverIdeal I x) : IsIntegralOverIdeal (I.map (algebraMap A B)) (φK x) := by
  obtain ⟨n, a, ha, hx⟩ := hx
  refine ⟨n, fun i => algebraMap A B (a i), fun i => ?_, ?_⟩
  · rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ (ha i)
  · have h := congrArg φK hx
    have hc : ∀ r, φK (algebraMap A K r) = algebraMap B KB (algebraMap A B r) := fun r => by
      simpa using RingHom.congr_fun hφ r
    simpa [hc] using h

end

section

private lemma one_tmul_algebraMap_mul_tmul_one {A B L : Type u} [CommRing A] [CommRing B] [Algebra A B] [CommRing L]
    [Algebra A L] (s : A) (b : B) :
    ((1 : B) ⊗ₜ[A] algebraMap A L s) * (b ⊗ₜ[A] (1 : L)) = (s • b) ⊗ₜ[A] (1 : L) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']

lemma tensor_localization_clear_denominator {A B L : Type u} [CommRing A] [CommRing B] [Algebra A B] [CommRing L] [Algebra A L]
    [IsLocalization (nonZeroDivisors A) L] (t : B ⊗[A] L) :
    ∃ s ∈ nonZeroDivisors A, ∃ b : B, ((1 : B) ⊗ₜ[A] algebraMap A L s) * t = b ⊗ₜ[A] (1 : L) := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, one_mem _, 0, by simp⟩
  | tmul b l =>
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) l
    refine ⟨s, s.2, a • b, ?_⟩
    simp only at hs
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm, hs, Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨s₁, hs₁, b₁, e₁⟩ := h₁
    obtain ⟨s₂, hs₂, b₂, e₂⟩ := h₂
    refine ⟨s₁ * s₂, mul_mem hs₁ hs₂, s₂ • b₁ + s₁ • b₂, ?_⟩
    have hu : ((1 : B) ⊗ₜ[A] algebraMap A L (s₁ * s₂)) =
        ((1 : B) ⊗ₜ[A] algebraMap A L s₁) * ((1 : B) ⊗ₜ[A] algebraMap A L s₂) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul]
    calc _ = ((1 : B) ⊗ₜ[A] algebraMap A L s₂) * (((1 : B) ⊗ₜ[A] algebraMap A L s₁) * t₁) +
          ((1 : B) ⊗ₜ[A] algebraMap A L s₁) * (((1 : B) ⊗ₜ[A] algebraMap A L s₂) * t₂) := by rw [hu]; ring
      _ = _ := by
        rw [e₁, e₂, one_tmul_algebraMap_mul_tmul_one, one_tmul_algebraMap_mul_tmul_one, TensorProduct.add_tmul]

lemma tensor_localization_hom_injective {A B L KB : Type u} [CommRing A] [CommRing B] [Algebra A B] [CommRing L]
    [Algebra A L] [IsLocalization (nonZeroDivisors A) L] [CommRing KB] [Algebra B KB]
    (hB : Function.Injective (algebraMap B KB)) (ψ : B ⊗[A] L →ₐ[B] KB) : Function.Injective ψ := by
  refine (injective_iff_map_eq_zero ψ).2 fun t ht => ?_
  obtain ⟨s, hs, b, hb⟩ := tensor_localization_clear_denominator (A := A) (B := B) (L := L) t
  have e1 : ψ (b ⊗ₜ[A] (1 : L)) = algebraMap B KB b := by simpa using ψ.commutes b
  have hb0 : b = 0 := by
    apply hB
    have h := congrArg ψ hb
    rw [map_mul, ht, mul_zero, e1] at h
    rw [← h, map_zero]
  rw [hb0, TensorProduct.zero_tmul] at hb
  have hu : IsUnit ((1 : B) ⊗ₜ[A] algebraMap A L s) := by
    have := (IsLocalization.map_units L (⟨s, hs⟩ : nonZeroDivisors A)).map
      (Algebra.TensorProduct.includeRight : L →ₐ[A] B ⊗[A] L)
    exact this
  exact hu.mul_right_eq_zero.1 hb

lemma isUnit_of_mem_nonZeroDivisors_totalRing {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB]
    [IsLocalization (nonZeroDivisors B) KB] {x : KB} (hx : x ∈ nonZeroDivisors KB) : IsUnit x := by
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj (nonZeroDivisors B) x
  simp only at hbs
  have hb : b ∈ nonZeroDivisors B := by
    refine mem_nonZeroDivisors_iff_right.2 fun z hz => ?_
    apply IsLocalization.injective KB (le_refl _)
    rw [map_zero]
    have h1 : (algebraMap B KB z * algebraMap B KB s) * x = 0 := by
      rw [mul_assoc, mul_comm (algebraMap B KB s), hbs, ← map_mul, hz, map_zero]
    have h2 := (mul_right_mem_nonZeroDivisors_eq_zero_iff hx).1 h1
    exact (IsLocalization.map_units KB s).mul_left_eq_zero.1 h2
  exact isUnit_of_mul_isUnit_left (hbs ▸ IsLocalization.map_units KB (⟨b, hb⟩ : nonZeroDivisors B))

end

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  [Algebra A B] [IsLocalization (nonZeroDivisors A) K] [IsLocalization (nonZeroDivisors B) KB]
  [Module.Flat A B] [Algebra A KB] [IsScalarTower A B KB]

lemma algebraMap_smooth_totalRing_injective : Function.Injective (algebraMap B KB) := by
  exact IsLocalization.injective KB (le_refl _)

lemma exists_nonZeroDivisor_mul_mem_of_isIntegral [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B]
    (hNorm : Desingularization.FunctorialResolution.Ingredients.NormalizationSmoothBaseChange.{u}) (φ : K →ₐ[A] KB) {y : KB} (hy : IsIntegral B y) :
    ∃ δ ∈ nonZeroDivisors A, ∃ e : B, algebraMap B KB (algebraMap A B δ) * y = algebraMap B KB e := by
  classical
  haveI hR : IsIntegrallyClosed (B ⊗[A] integralClosure A (FractionRing A)) := hNorm A B
  let eK : FractionRing A ≃ₐ[A] K := IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) K
  let g : FractionRing A →ₐ[A] KB := φ.comp eK.toAlgHom
  let ψ : B ⊗[A] FractionRing A →ₐ[B] KB :=
    Algebra.TensorProduct.lift (Algebra.ofId B KB) g (fun _ _ => Commute.all _ _)
  have hψ : Function.Injective ψ :=
    tensor_localization_hom_injective (IsLocalization.injective KB (le_refl _)) ψ
  let ι : B ⊗[A] integralClosure A (FractionRing A) →ₐ[B] B ⊗[A] FractionRing A :=
    Algebra.TensorProduct.map (AlgHom.id B B) (integralClosure A (FractionRing A)).val
  have hι : Function.Injective ι := by
    have hl := Module.Flat.lTensor_preserves_injective_linearMap (M := B)
      ((integralClosure A (FractionRing A)).val.toLinearMap) Subtype.val_injective
    have he : ∀ t, ι t = LinearMap.lTensor B ((integralClosure A (FractionRing A)).val.toLinearMap) t := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul b a => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro s t hst
    apply hl
    rw [← he, ← he, hst]
  let χ : B ⊗[A] integralClosure A (FractionRing A) →ₐ[B] KB := ψ.comp ι
  have hχ : Function.Injective χ := hψ.comp hι
  letI : Algebra (B ⊗[A] integralClosure A (FractionRing A)) KB := χ.toRingHom.toAlgebra
  haveI : IsScalarTower B (B ⊗[A] integralClosure A (FractionRing A)) KB :=
    IsScalarTower.of_algebraMap_eq fun b => (χ.commutes b).symm
  haveI : IsFractionRing (B ⊗[A] integralClosure A (FractionRing A)) KB := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨r, hr⟩
      show IsUnit (χ r)
      apply isUnit_of_mem_nonZeroDivisors_totalRing (B := B)
      refine mem_nonZeroDivisors_iff_right.2 fun w hw => ?_
      obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj (nonZeroDivisors B) w
      simp only at hbs
      have h1 : χ (algebraMap B _ b * r) = 0 := by
        rw [map_mul, χ.commutes, ← hbs, mul_right_comm, hw, zero_mul]
      have h2 : algebraMap B (B ⊗[A] integralClosure A (FractionRing A)) b * r = 0 :=
        hχ (by rw [h1, map_zero])
      have h3 : algebraMap B (B ⊗[A] integralClosure A (FractionRing A)) b = 0 :=
        (mul_right_mem_nonZeroDivisors_eq_zero_iff hr).1 h2
      have h4 : algebraMap B KB b = 0 := by rw [← χ.commutes, h3, map_zero]
      rw [h4] at hbs
      exact (IsLocalization.map_units KB s).mul_left_eq_zero.1 hbs
    · intro z
      obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj (nonZeroDivisors B) z
      simp only at hbs
      have hs : algebraMap B (B ⊗[A] integralClosure A (FractionRing A)) s ∈
          nonZeroDivisors (B ⊗[A] integralClosure A (FractionRing A)) := by
        refine mem_nonZeroDivisors_iff_right.2 fun r hr => hχ ?_
        have h := congrArg χ hr
        rw [map_mul, χ.commutes, map_zero] at h
        rw [(IsLocalization.map_units KB s).mul_left_eq_zero.1 h, map_zero]
      refine ⟨⟨algebraMap B _ b, ⟨_, hs⟩⟩, ?_⟩
      show z * χ (algebraMap B _ s) = χ (algebraMap B _ b)
      rw [χ.commutes, χ.commutes]
      exact hbs
    · intro x y h
      exact ⟨1, by rw [hχ h]⟩
  have hyR : IsIntegral (B ⊗[A] integralClosure A (FractionRing A)) y := hy.tower_top
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff KB).1 hR hyR
  obtain ⟨s, hs, b, hb⟩ := tensor_localization_clear_denominator (L := FractionRing A) (ι r)
  refine ⟨s, hs, b, ?_⟩
  have h := congrArg ψ hb
  rw [map_mul] at h
  have e1 : ψ ((1 : B) ⊗ₜ[A] algebraMap A (FractionRing A) s) = algebraMap B KB (algebraMap A B s) := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.commutes, IsScalarTower.algebraMap_apply A B KB]
  have e2 : ψ (b ⊗ₜ[A] (1 : FractionRing A)) = algebraMap B KB b := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
  rw [e1, e2] at h
  rw [← hr]
  exact h

lemma tensor_monoidAlgebra_injective {A B K KB : Type u} [CommRing A] [CommRing B] [Algebra A B] [CommRing K]
    [Algebra A K] [CommRing KB] (ψ : B ⊗[A] K →+ KB) (hψ : Function.Injective ψ)
    (ρ : B ⊗[A] AddMonoidAlgebra K (ℕ × ℕ) →+ AddMonoidAlgebra KB (ℕ × ℕ))
    (hρ : ∀ (b : B) (f : AddMonoidAlgebra K (ℕ × ℕ)) (ν : ℕ × ℕ),
      (ρ (b ⊗ₜ f)).coeff ν = ψ (b ⊗ₜ f.coeff ν)) :
    Function.Injective ρ := by
  classical
  let E : B ⊗[A] AddMonoidAlgebra K (ℕ × ℕ) ≃ₗ[A] (ℕ × ℕ →₀ B ⊗[A] K) :=
    (TensorProduct.congr (LinearEquiv.refl A B) (AddMonoidAlgebra.coeffLinearEquiv A)).trans
      (TensorProduct.finsuppRight A A B K (ℕ × ℕ))
  have hE : ∀ t ν, (ρ t).coeff ν = ψ (E t ν) := by
    intro t ν
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b f =>
      rw [hρ]
      simp [E, TensorProduct.finsuppRight_apply_tmul_apply]
    | add x y hx hy =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply, map_add]
  refine (injective_iff_map_eq_zero ρ).2 fun t ht => ?_
  apply E.injective
  rw [map_zero]
  ext ν
  apply hψ
  rw [← hE, ht]
  simp

theorem exists_rees_baseChange_equiv [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B]
    (hIcl : Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u}) (hNorm : Desingularization.FunctorialResolution.Ingredients.NormalizationSmoothBaseChange.{u}) (φ : K →ₐ[A] KB)
    (𝔠 IS : Ideal A) (Q : BigradedData A K) (QB : BigradedData B KB) (hQ : IsReesData Q 𝔠 IS)
    (hQB : IsReesData QB (𝔠.map (algebraMap A B)) (IS.map (algebraMap A B))) :
    ∃ Φ : TensorProduct A B Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra,
      ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
        ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
          AddMonoidAlgebra.single ν (algebraMap B KB b * φ x) := by
  classical
  let mφ : AddMonoidAlgebra K (ℕ × ℕ) →ₐ[A] AddMonoidAlgebra KB (ℕ × ℕ) := AddMonoidAlgebra.mapAlgHom (ℕ × ℕ) φ
  have hφc : ∀ a : A, φ (algebraMap A K a) = algebraMap B KB (algebraMap A B a) := fun a => by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A B KB]
  have hφ : φ.toRingHom.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B) := by
    ext a; exact hφc a
  have hmapI : ∀ ν : ℕ × ℕ, (𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2).map (algebraMap A B) =
      (𝔠.map (algebraMap A B)) ^ (ν.1 + ν.2) * (IS.map (algebraMap A B)) ^ ν.2 := fun ν => by
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow]
  have hpiece : ∀ {ν : ℕ × ℕ} {x : K}, x ∈ Q.piece ν ↔ IsIntegralOverIdeal (𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2) x :=
    fun {ν x} => by rw [← SetLike.mem_coe, hQ.2 ν]; rfl
  have hpieceB : ∀ {ν : ℕ × ℕ} {y : KB}, y ∈ QB.piece ν ↔
      IsIntegralOverIdeal ((𝔠.map (algebraMap A B)) ^ (ν.1 + ν.2) * (IS.map (algebraMap A B)) ^ ν.2) y :=
    fun {ν y} => by rw [← SetLike.mem_coe, hQB.2 ν]; rfl
  have hφpiece : ∀ {ν : ℕ × ℕ} {x : K}, x ∈ Q.piece ν → φ x ∈ QB.piece ν := fun {ν x} hx => by
    rw [hpieceB, ← hmapI]
    exact integralOverIdeal_map φ.toRingHom hφ (hpiece.1 hx)
  have hmap_le : ∀ q : Q.bigradedAlgebra, mφ q ∈ QB.bigradedAlgebra := by
    intro q
    have hle : Q.bigradedAlgebra.map mφ ≤ QB.bigradedAlgebra.restrictScalars A := by
      rw [show Q.bigradedAlgebra = Algebra.adjoin A {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ f = bigradedMonomial ν x}
        from rfl, AlgHom.map_adjoin]
      apply Algebra.adjoin_le
      rintro _ ⟨f, ⟨ν, x, hx, rfl⟩, rfl⟩
      have e : mφ (bigradedMonomial ν x) = bigradedMonomial ν (φ x) := AddMonoidAlgebra.mapAlgHom_single _ _ _
      show mφ (bigradedMonomial ν x) ∈ QB.bigradedAlgebra
      rw [e]
      exact QB.bigradedMonomial_mem (hφpiece hx)
    exact hle (Subalgebra.mem_map.2 ⟨q, q.2, rfl⟩)
  let ρ : B ⊗[A] AddMonoidAlgebra K (ℕ × ℕ) →ₐ[B] AddMonoidAlgebra KB (ℕ × ℕ) :=
    Algebra.TensorProduct.lift (Algebra.ofId B _) mφ (fun _ _ => Commute.all _ _)
  let ιQ : B ⊗[A] Q.bigradedAlgebra →ₐ[B] B ⊗[A] AddMonoidAlgebra K (ℕ × ℕ) :=
    Algebra.TensorProduct.map (AlgHom.id B B) Q.bigradedAlgebra.val
  let Θ : B ⊗[A] Q.bigradedAlgebra →ₐ[B] AddMonoidAlgebra KB (ℕ × ℕ) := ρ.comp ιQ
  have hΘ_tmul : ∀ (b : B) (q : Q.bigradedAlgebra), Θ (b ⊗ₜ q) = algebraMap B _ b * mφ q := fun b q => by
    simp only [Θ, ρ, ιQ, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Subalgebra.coe_val]
  have hΘmem : ∀ t, Θ t ∈ QB.bigradedAlgebra := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul b q =>
      rw [hΘ_tmul]
      exact QB.bigradedAlgebra.mul_mem (QB.bigradedAlgebra.algebraMap_mem b) (hmap_le q)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  
  let ψ : B ⊗[A] K →ₐ[B] KB := Algebra.TensorProduct.lift (Algebra.ofId B KB) φ (fun _ _ => Commute.all _ _)
  have hψinj : Function.Injective ψ :=
    tensor_localization_hom_injective (IsLocalization.injective KB (le_refl _)) ψ
  have hρ : ∀ (b : B) (f : AddMonoidAlgebra K (ℕ × ℕ)) (ν : ℕ × ℕ),
      ((ρ : B ⊗[A] AddMonoidAlgebra K (ℕ × ℕ) →+ AddMonoidAlgebra KB (ℕ × ℕ)) (b ⊗ₜ f)).coeff ν =
        (ψ : B ⊗[A] K →+ KB) (b ⊗ₜ f.coeff ν) := by
    intro b f ν
    simp only [AddMonoidHom.coe_coe, ρ, ψ, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, mφ]
    rw [← Algebra.smul_def, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_mapAlgHom, Algebra.smul_def]
  have hρinj : Function.Injective ρ :=
    tensor_monoidAlgebra_injective (ψ : B ⊗[A] K →+ KB) hψinj
      (ρ : B ⊗[A] AddMonoidAlgebra K (ℕ × ℕ) →+ AddMonoidAlgebra KB (ℕ × ℕ)) hρ
  have hιQ : Function.Injective ιQ := by
    have hl := Module.Flat.lTensor_preserves_injective_linearMap (M := B)
      (Q.bigradedAlgebra.val.toLinearMap) Subtype.val_injective
    have he : ∀ t, ιQ t = LinearMap.lTensor B (Q.bigradedAlgebra.val.toLinearMap) t := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul b a => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro s t hst
    apply hl
    rw [← he, ← he, hst]
  have hΘinj : Function.Injective Θ := hρinj.comp hιQ
  
  have hsurj_le : QB.bigradedAlgebra ≤ Θ.range := by
    change Algebra.adjoin B {f | ∃ (ν : ℕ × ℕ) (y : KB), y ∈ QB.piece ν ∧ f = bigradedMonomial ν y} ≤ Θ.range
    apply Algebra.adjoin_le
    rintro _ ⟨ν, y, hy, rfl⟩
    have hyI := hpieceB.1 hy
    rw [← hmapI] at hyI
    obtain ⟨n, a, -, heq⟩ := id hyI
    have hyint : IsIntegral B y := isIntegral_of_monic_equation (n := n) a heq
    obtain ⟨δ, hδ, e, he⟩ := exists_nonZeroDivisor_mul_mem_of_isIntegral (K := K) hNorm φ hyint
    have heI := integralOverIdeal_scale_up (IsLocalization.injective KB (le_refl _)) hyI he
    have hspan : Ideal.span {algebraMap A B δ} * (𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2).map (algebraMap A B) =
        (Ideal.span {δ} * (𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2)).map (algebraMap A B) := by
      rw [Ideal.map_mul (algebraMap A B) (Ideal.span {δ}), Ideal.map_span, Set.image_singleton]
    rw [hspan, integralOverIdeal_self_iff] at heI
    have he' : e ∈ (Ideal.span (algebraMap A B ''
        Desingularization.FunctorialResolution.Ingredients.integralClosureSet
          (Ideal.span {δ} * (𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2))) : Set B) := by
      rw [hIcl A B (Ideal.span {δ} * (𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2))]
      exact heI
    have hδK : IsUnit (algebraMap A K δ) := IsLocalization.map_units K (⟨δ, hδ⟩ : nonZeroDivisors A)
    have hu : IsUnit (algebraMap B KB (algebraMap A B δ)) := by rw [← hφc]; exact hδK.map φ
    obtain ⟨u, hu'⟩ := hu
    have hy_eq : y = ↑u⁻¹ * algebraMap B KB e := by rw [← he, ← hu', Units.inv_mul_cancel_left]
    have key : ∀ e' ∈ Ideal.span (algebraMap A B ''
        Desingularization.FunctorialResolution.Ingredients.integralClosureSet
          (Ideal.span {δ} * (𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2))),
        AddMonoidAlgebra.single ν (↑u⁻¹ * algebraMap B KB e') ∈ Θ.range := by
      intro e' hmem
      induction hmem using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨w, hw, rfl⟩ := hz
        have hwI : IsIntegralOverIdeal (K := A) (Ideal.span {δ} * (𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2)) w :=
          (integralOverIdeal_self_iff _ _).2 hw
        have hxe : algebraMap A K δ * (↑hδK.unit⁻¹ * algebraMap A K w) = algebraMap A K w := by
          rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
        have hx : ↑hδK.unit⁻¹ * algebraMap A K w ∈ Q.piece ν :=
          hpiece.2 (integralOverIdeal_scale_down hwI hδK hxe)
        have hφx : φ (↑hδK.unit⁻¹ * algebraMap A K w) = ↑u⁻¹ * algebraMap B KB (algebraMap A B w) := by
          have h1 : ↑u * φ (↑hδK.unit⁻¹ * algebraMap A K w) = algebraMap B KB (algebraMap A B w) := by
            rw [hu', ← hφc, ← map_mul, hxe, hφc]
          rw [← h1, Units.inv_mul_cancel_left]
        refine (AlgHom.mem_range _).2 ⟨(1 : B) ⊗ₜ Q.generator hx, ?_⟩
        rw [hΘ_tmul, map_one, one_mul, ← hφx]
        simp [mφ, BigradedData.generator, bigradedMonomial]
      | zero =>
        rw [map_zero, mul_zero, AddMonoidAlgebra.single_zero]
        exact zero_mem _
      | add z w _ _ hz hw =>
        rw [map_add, mul_add, AddMonoidAlgebra.single_add]
        exact add_mem hz hw
      | smul b z _ hz =>
        have : AddMonoidAlgebra.single ν (↑u⁻¹ * algebraMap B KB (b • z)) =
            b • AddMonoidAlgebra.single ν (↑u⁻¹ * algebraMap B KB z) := by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, map_mul, Algebra.smul_def]
          ring_nf
        rw [this]
        exact Subalgebra.smul_mem _ hz b
    rw [show bigradedMonomial ν y = AddMonoidAlgebra.single ν y from rfl, hy_eq]
    exact key e he'
  let Θ' := Θ.codRestrict QB.bigradedAlgebra hΘmem
  have hbij : Function.Bijective Θ' := by
    refine ⟨fun s t h => hΘinj (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨t, ht⟩ := (AlgHom.mem_range _).1 (hsurj_le z.2)
    exact ⟨t, Subtype.ext ht⟩
  refine ⟨AlgEquiv.ofBijective Θ' hbij, fun ν x hx b => ?_⟩
  show Θ (b ⊗ₜ Q.generator hx) = _
  rw [hΘ_tmul, ← Algebra.smul_def]
  simp [mφ, BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.smul_single, Algebra.smul_def]

end

theorem rees_baseChange_of_normality :
    Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u} → Desingularization.FunctorialResolution.Ingredients.NormalizationSmoothBaseChange.{u} → Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesCommutesWithBaseChange.{u} := by
  intro hIcl hNorm
  unfold Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesCommutesWithBaseChange
  intro k _ A K B KB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φK hφK 𝔠 IS Q QB hQ hQB
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  letI : Algebra A KB := ((algebraMap B KB).comp (algebraMap A B)).toAlgebra
  haveI : IsScalarTower A B KB := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : K →ₐ[A] KB := { φK with commutes' := fun a => RingHom.congr_fun hφK a }
  obtain ⟨Φ, hΦ⟩ := exists_rees_baseChange_equiv hIcl hNorm φ 𝔠 IS Q QB hQ hQB
  exact ⟨Φ, hΦ⟩

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
