import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FrobeniusConditions.FrobeniusExpansion
open Algebra MvPolynomial
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction

section
variable {p : ℕ} {O V : Type u} [CommRing O] [CommRing V] [Algebra O V]

noncomputable abbrev eval (O V : Type u) [CommRing O] [CommRing V] [Algebra O V] : MvPolynomial V O →ₐ[O] V := aeval _root_.id

theorem aeval_mk (J : Ideal V) (x : MvPolynomial V O) :
    aeval (fun v : V => (Ideal.Quotient.mk J v : V ⧸ J)) x = Ideal.Quotient.mk J (eval O V x) := by
  have : (aeval (fun v : V => (Ideal.Quotient.mk J v : V ⧸ J)) : MvPolynomial V O →ₐ[O] V ⧸ J) =
      (Ideal.Quotient.mkₐ O J).comp (eval O V) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [this]; rfl

noncomputable def generator (J : Ideal V) : Generators O (V ⧸ J) V :=
  Generators.ofSurjective (fun v : V => (Ideal.Quotient.mk J v : V ⧸ J)) (fun b => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨X v, by simp⟩)

theorem aeval_generator (J : Ideal V) (x : MvPolynomial V O) :
    aeval (generator (O := O) J).val x = Ideal.Quotient.mk J (eval O V x) := aeval_mk J x

theorem aeval_generator_eq_zero {a : V} (x : MvPolynomial V O) :
    aeval (generator (O := O) (Ideal.span {a})).val x = 0 ↔ a ∣ eval O V x := by
  rw [aeval_generator, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem ker_aeval_generator_le (a : ℕ) :
    (generator (O := O) (Ideal.span {(a : V)})).ker ≤ RingHom.ker (eval O V) ⊔ Ideal.span {(a : MvPolynomial V O)} := by
  intro x hx
  rw [Generators.ker_eq_ker_aeval_val, RingHom.mem_ker, aeval_generator_eq_zero] at hx
  obtain ⟨y, hy⟩ := hx
  have h1 : x - (a : MvPolynomial V O) * X y ∈ RingHom.ker (eval O V) := by
    rw [RingHom.mem_ker, map_sub, map_mul, hy]; simp
  have h2 : (a : MvPolynomial V O) * X y ∈ Ideal.span {(a : MvPolynomial V O)} :=
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have := Ideal.add_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)
  simpa using this

theorem sq_le_ker {R : Type*} [CommRing R] {K I : Ideal R} {a : R} (h : K ≤ I ⊔ Ideal.span {a}) :
    K ^ 2 ≤ I ^ 2 ⊔ Ideal.span {a} := by
  rw [sq, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨i, hi, s, hs, rfl⟩ := Submodule.mem_sup.1 (h hx)
  obtain ⟨i', hi', s', hs', rfl⟩ := Submodule.mem_sup.1 (h hy)
  have e : (i + s) * (i' + s') = i * i' + (s * (i' + s') + s' * i) := by ring
  rw [e]
  refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
  · rw [sq]; exact Ideal.mul_mem_mul hi hi'
  · exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hs) (Ideal.mul_mem_right _ _ hs')

theorem ker_aeval_generator_sq_le (a : ℕ) :
    (generator (O := O) (Ideal.span {(a : V)})).ker ^ 2 ≤ RingHom.ker (eval O V) ^ 2 ⊔ Ideal.span {(a : MvPolynomial V O)} :=
  sq_le_ker (ker_aeval_generator_le a)

theorem ker_condition (hp : p.Prime) (hO : ∀ a : O, ∃ b c : O, a = b ^ p + p * c) (hV : ∀ a : V, ∃ b c : V, a = b ^ p + p * c)
    (ϖ : O) (hϖ : (p : O) ∣ ϖ ^ p) (hk : ∀ x : V, (p : V) ∣ x ^ p → algebraMap O V ϖ ∣ x)
    (f : MvPolynomial V O) (hf : (p : V) ∣ eval O V f) (hd : ∀ v, (p : V) ∣ eval O V (pderiv v f)) :
    f ∈ RingHom.ker (eval O V) ^ 2 ⊔ Ideal.span {(p : MvPolynomial V O)} := by
  choose r c hr using hV
  set Q := generator (O := O) (Ideal.span {(p : V)}) with hQ
  let θ : Q.Hom Q := ⟨fun v => X (r v) ^ p, fun v => by
    rw [aeval_generator, map_pow, map_pow]
    simp only [aeval_X, id_eq, Algebra.algebraMap_self, RingHom.id_apply]
    change _ = Ideal.Quotient.mk _ v
    rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-c v, by linear_combination -(hr v)⟩⟩
  have hθ : θ.toAlgHom f = expand p (rename r f) := by
    have : (θ.toAlgHom : MvPolynomial V O →ₐ[O] MvPolynomial V O) = (expand p).comp (rename r) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [θ, Generators.Hom.toAlgHom]
    rw [this]; rfl
  have h1 : θ.toAlgHom f - f ∈ RingHom.ker (eval O V) ^ 2 ⊔ Ideal.span {(p : MvPolynomial V O)} :=
    ker_aeval_generator_sq_le p (sub_mem_ker_sq Q θ f fun v => (aeval_generator_eq_zero _).2 (hd v))
  have h2 : (p : V) ∣ eval O V (θ.toAlgHom f) := by
    rw [← aeval_generator_eq_zero, ← hQ, Generators.Hom.algebraMap_toAlgHom, (aeval_generator_eq_zero f).2 hf, map_zero]
  obtain ⟨G, q, hG⟩ := exists_pow_expand hp hO (rename r f)
  rw [← hθ] at hG
  have h3 : (p : V) ∣ eval O V G ^ p := by
    have : eval O V G ^ p = eval O V (θ.toAlgHom f) - p * eval O V q := by
      have h := congrArg (eval O V) hG
      simp only [map_sub, map_mul, map_pow, map_natCast] at h
      linear_combination -h
    rw [this]
    exact dvd_sub h2 (dvd_mul_right _ _)
  obtain ⟨c', hc'⟩ := hk _ h3
  have hj : G - C ϖ * X c' ∈ RingHom.ker (eval O V) := by
    rw [RingHom.mem_ker, map_sub, hc']; simp
  obtain ⟨s, hs⟩ := exists_add_pow_prime_eq hp (C ϖ * X c') (G - C ϖ * X c')
  obtain ⟨e, he⟩ := hϖ
  have h4 : θ.toAlgHom f = (G - C ϖ * X c') ^ p +
      (p : MvPolynomial V O) * (q + C e * X c' ^ p + C ϖ * X c' * (G - C ϖ * X c') * s) := by
    have h5 : (C ϖ : MvPolynomial V O) ^ p = (p : MvPolynomial V O) * C e := by rw [← map_pow, he]; simp
    have h6 : G ^ p = (C ϖ * X c' + (G - C ϖ * X c')) ^ p := by congr 1; ring
    rw [hs, mul_pow, h5] at h6
    linear_combination hG + h6
  have h7 : θ.toAlgHom f ∈ RingHom.ker (eval O V) ^ 2 ⊔ Ideal.span {(p : MvPolynomial V O)} := by
    rw [h4]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow hj p)))
      (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  have := Ideal.sub_mem _ h7 h1
  simpa using this

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction
