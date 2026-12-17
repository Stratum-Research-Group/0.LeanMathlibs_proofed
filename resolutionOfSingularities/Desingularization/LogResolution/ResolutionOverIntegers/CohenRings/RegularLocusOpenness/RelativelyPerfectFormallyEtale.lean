import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
namespace RelativelyPerfectUnramified

open TensorProduct Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

variable {p : ℕ} [hp : Fact p.Prime]

theorem D_eq_zero_of_isRelativelyPerfect {A : Type*} {B : Type*} [CommRing A] [CommRing B] [Algebra A B] [CharP A p] [CharP B p]
    (h : IsRelativelyPerfect p A B) (b : B) : KaehlerDifferential.D A B b = 0 := by
  obtain ⟨ρ, hρ, hbij⟩ := h
  obtain ⟨x, rfl⟩ := hbij.2 b
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b' a =>
    have key : ∀ a : A, KaehlerDifferential.D A B (ρ (b' ⊗ₜ[A] (a : FrobeniusTwist p A))) = 0 := by
      intro a
      rw [hρ b' a, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, zero_add, Derivation.leibniz_pow]
      have : ∀ m : Ω[B⁄A], p • m = 0 := fun m => by
        rw [← Nat.cast_smul_eq_nsmul B, CharP.cast_eq_zero, zero_smul]
      rw [this, smul_zero]
    exact key a
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

theorem formallyUnramified_of_isRelativelyPerfect {A : Type*} {B : Type*} [CommRing A] [CommRing B] [Algebra A B] [CharP A p] [CharP B p]
    (h : IsRelativelyPerfect p A B) : Algebra.FormallyUnramified A B := by
  constructor
  refine subsingleton_of_forall_eq 0 (fun m => ?_)
  have hm : m ∈ Submodule.span B (Set.range (KaehlerDifferential.D A B)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  have hle : Submodule.span B (Set.range (KaehlerDifferential.D A B)) ≤ ⊥ := by
    rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; simp [D_eq_zero_of_isRelativelyPerfect h b]
  simpa using hle hm

theorem exists_lift_of_sq_eq_bot {A : Type*} {B : Type*} [CommRing A] [CommRing B] [Algebra A B] [CharP A p] [CharP B p]
    (h : IsRelativelyPerfect p A B) {C : Type*} [CommRing C] [Algebra A C] (J : Ideal C) (hJ : J ^ 2 = ⊥)
    (f : B →ₐ[A] C ⧸ J) : ∃ g : B →ₐ[A] C, (Ideal.Quotient.mkₐ A J).comp g = f := by
  obtain ⟨ρ, hρ, hbij⟩ := h
  rcases subsingleton_or_nontrivial C with hC | hC
  · have hQ : Subsingleton (C ⧸ J) := Ideal.Quotient.mk_surjective.subsingleton
    let g0 : B →ₐ[A] C :=
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _ }
    refine ⟨g0, ?_⟩
    ext x
    exact Subsingleton.elim _ _
  have hpC : (p : C) = 0 := by rw [← map_natCast (algebraMap A C), CharP.cast_eq_zero, map_zero]
  have : CharP C p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpC
  have hJp : ∀ x ∈ J, x ^ p = 0 := by
    intro x hx
    have h2 : x ^ 2 = 0 := by
      have : x ^ 2 ∈ J ^ 2 := Ideal.pow_mem_pow hx 2
      rw [hJ] at this; exact this
    rw [← Nat.sub_add_cancel hp.out.two_le, pow_add, h2, mul_zero]
  let θ : C ⧸ J →+* C := Ideal.Quotient.lift J (frobenius C p) (fun x hx => by rw [frobenius_def]; exact hJp x hx)
  have hθ : ∀ c : C, θ (Ideal.Quotient.mk J c) = c ^ p := fun c => by
    simp only [θ, Ideal.Quotient.lift_mk, frobenius_def]
  have hmkθ : ∀ y : C ⧸ J, Ideal.Quotient.mk J (θ y) = y ^ p := by
    intro y; obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y; rw [hθ, map_pow]
  let φ₁ : B →ₐ[A] FrobeniusTwist p C :=
    { toRingHom := (θ.comp f.toRingHom : B →+* C)
      commutes' := fun a => by
        change θ (f (algebraMap A B a)) = frobenius C p (algebraMap A C a)
        rw [f.commutes, ← Ideal.Quotient.mk_algebraMap, hθ, frobenius_def] }
  let φ₂ : FrobeniusTwist p A →ₐ[A] FrobeniusTwist p C :=
    { toRingHom := (algebraMap A C : A →+* C)
      commutes' := fun a => by
        change algebraMap A C (frobenius A p a) = frobenius C p (algebraMap A C a)
        rw [frobenius_def, frobenius_def, map_pow] }
  let Ψ : B ⊗[A] FrobeniusTwist p A →ₐ[A] FrobeniusTwist p C := Algebra.TensorProduct.lift φ₁ φ₂ (fun _ _ => Commute.all _ _)
  let Ψ' : B ⊗[A] FrobeniusTwist p A →+* C := (Ψ.toRingHom : B ⊗[A] FrobeniusTwist p A →+* FrobeniusTwist p C)
  have hΨ : ∀ (b : B) (a : A), Ψ' (b ⊗ₜ[A] (a : FrobeniusTwist p A)) = θ (f b) * algebraMap A C a := fun b a => by
    exact Algebra.TensorProduct.lift_tmul φ₁ φ₂ _ b a
  let e := RingEquiv.ofBijective ρ hbij
  let g₀ : B →+* C := Ψ'.comp e.symm.toRingHom
  have hmk : ∀ x : B ⊗[A] FrobeniusTwist p A, Ideal.Quotient.mk J (Ψ' x) = f (ρ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | tmul b a =>
      have key : ∀ a : A, Ideal.Quotient.mk J (Ψ' (b ⊗ₜ[A] (a : FrobeniusTwist p A))) =
          f (ρ (b ⊗ₜ[A] (a : FrobeniusTwist p A))) := by
        intro a
        rw [hρ b a, hΨ b a, map_mul, hmkθ, map_mul, map_pow, f.commutes, Ideal.Quotient.mk_algebraMap]
      exact key a
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have he1 : ∀ a : A, e.symm (algebraMap A B a) = (1 : B) ⊗ₜ[A] (show FrobeniusTwist p A from a) := by
    intro a
    rw [RingEquiv.symm_apply_eq]
    change algebraMap A B a = ρ ((1 : B) ⊗ₜ[A] (show FrobeniusTwist p A from a))
    rw [hρ, one_pow, one_mul]
  refine ⟨{ toRingHom := g₀, commutes' := fun a => ?_ }, ?_⟩
  · change Ψ' (e.symm (algebraMap A B a)) = algebraMap A C a
    rw [he1, hΨ, map_one, map_one, one_mul]
  · ext b
    change Ideal.Quotient.mk J (Ψ' (e.symm b)) = f b
    rw [hmk]
    congr 1
    exact e.apply_symm_apply b

end RelativelyPerfectUnramified

universe u v

theorem formallyEtaleOfRelativelyPerfect (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FormallyEtaleOfRelativelyPerfect.{u, v} p := by
  intro A B _ _ _ _ _ _ _ h
  have : Algebra.FormallyUnramified A B := RelativelyPerfectUnramified.formallyUnramified_of_isRelativelyPerfect h
  have : Algebra.FormallySmooth A B :=
    Algebra.FormallySmooth.of_comp_surjective (fun C _ _ J hJ f => RelativelyPerfectUnramified.exists_lift_of_sq_eq_bot h J hJ f)
  exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
