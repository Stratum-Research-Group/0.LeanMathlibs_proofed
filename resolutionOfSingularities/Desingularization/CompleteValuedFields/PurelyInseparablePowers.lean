import Desingularization.CompleteValuedFields.LinearDisjointGalois

open Polynomial IntermediateField
open scoped TensorProduct

namespace Desingularization.NonarchimedeanAnalysis.LinearDisjointness

theorem exists_isSeparable_pow_prime_pow {K A : Type*} [Field K] [Field A] [Algebra K A] (p : ℕ) [Fact p.Prime] [CharP K p]
    (e : A) (he : IsAlgebraic K e) : ∃ n : ℕ, IsSeparable K (e ^ p ^ n) := by
  have hf : Irreducible (minpoly K e) := minpoly.irreducible he.isIntegral
  obtain ⟨n, g, hg, hgf⟩ := exists_separable_of_irreducible p hf (Fact.out : p.Prime).ne_zero
  refine ⟨n, ?_⟩
  have hroot : Polynomial.aeval (e ^ p ^ n) g = 0 := by
    rw [← Polynomial.expand_aeval, hgf, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd K _ hroot)

theorem eq_of_pow_prime_pow_eq {S : Type*} [Field S] (p : ℕ) [Fact p.Prime] [CharP S p] (n : ℕ) {a b : S}
    (h : a ^ p ^ n = b ^ p ^ n) : a = b := by
  have : (a - b) ^ p ^ n = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero) |>.mp this)

theorem exists_ringHom_extend_eq_on_isAlgebraic {C N E S : Type*} [Field C] [Field N] [Field E] [Field S] [IsAlgClosed E]
    [IsAlgClosed S] [Algebra C N] [Algebra N E] [Algebra.IsAlgebraic N E] (p : ℕ) [Fact p.Prime]
    [CharP C p] (f₁ : E →+* S) (τ₀ : N →+* S)
    (hsep : ∀ a : N, IsSeparable C a → f₁ (algebraMap N E a) = τ₀ a) :
    ∃ ρ : E →+* S, (∀ a : N, ρ (algebraMap N E a) = τ₀ a) ∧
      ∀ e : E, (letI := ((algebraMap N E).comp (algebraMap C N)).toAlgebra; IsAlgebraic C e) →
        ρ e = f₁ e := by
  let F := separableClosure C N
  letI : Algebra F S := (τ₀.comp (algebraMap F N)).toAlgebra
  let M := separableClosure F E
  let B := (IsScalarTower.toAlgHom F N E).fieldRange
  have hMB : M ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    rintro e ⟨hM, ⟨a, rfl⟩⟩
    have h1 : IsSeparable F ((IsScalarTower.toAlgHom F N E) a) := mem_separableClosure_iff.mp hM
    have h2 : IsSeparable F a := IsSeparable.of_algHom _ _ h1
    have h3 : IsSeparable C a := IsSeparable.of_algebra_isSeparable_of_isSeparable C h2
    exact IntermediateField.mem_bot.mpr ⟨⟨a, mem_separableClosure_iff.mpr h3⟩, rfl⟩
  let eqv := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F N E)
  let τA : N →ₐ[F] S := { τ₀ with commutes' := fun _ => rfl }
  let τ : B →ₐ[F] S := τA.comp eqv.symm.toAlgHom
  let σ : M →ₐ[F] S :=
    { f₁.comp (algebraMap M E) with
      commutes' := fun c => by
        show f₁ (algebraMap N E (algebraMap F N c)) = τ₀ (algebraMap F N c)
        exact hsep _ (mem_separableClosure_iff.mp c.2) }
  have halg : ∀ e : E, IsAlgebraic B e := by
    intro e
    obtain ⟨q, hq0, hqe⟩ := Algebra.IsAlgebraic.isAlgebraic (R := N) e
    let g : N →+* B := eqv.toRingEquiv.toRingHom
    refine ⟨q.map g, (Polynomial.map_ne_zero_iff g.injective).mpr hq0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap B E).comp g = algebraMap N E := by ext; rfl
    rw [hc, ← Polynomial.aeval_def, hqe]
  obtain ⟨ρ, hρM, hρB⟩ := exists_ringHom_extend_of_inf_eq_bot M B hMB halg σ τ
  refine ⟨ρ, fun a => ?_, fun e he => ?_⟩
  · have := hρB (eqv a)
    have e1 : ((eqv a : B) : E) = algebraMap N E a := rfl
    have e2 : τ (eqv a) = τ₀ a := by
      show τA (eqv.symm (eqv a)) = τ₀ a
      rw [AlgEquiv.symm_apply_apply]; rfl
    rw [e1, e2] at this
    exact this
  · letI : Algebra C E := ((algebraMap N E).comp (algebraMap C N)).toAlgebra
    have : IsScalarTower C F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hCharP : CharP E p := charP_of_injective_algebraMap (algebraMap C E).injective p
    have hCS : CharP S p := charP_of_injective_ringHom f₁.injective p
    obtain ⟨n, hn⟩ := exists_isSeparable_pow_prime_pow p e he
    have hnF : IsSeparable F (e ^ p ^ n) := IsSeparable.tower_top F hn
    have := hρM ⟨e ^ p ^ n, mem_separableClosure_iff.mpr hnF⟩
    have h2 : (σ ⟨e ^ p ^ n, mem_separableClosure_iff.mpr hnF⟩ : S) = f₁ e ^ p ^ n := by
      show f₁ (e ^ p ^ n) = _
      rw [map_pow]
    rw [h2] at this
    simp only [map_pow] at this
    exact eq_of_pow_prime_pow_eq p n this

end Desingularization.NonarchimedeanAnalysis.LinearDisjointness
