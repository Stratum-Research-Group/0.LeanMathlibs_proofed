import Desingularization.SemistableReduction.SameTranscendenceDegree.CoeffSubringSubstitution
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.NewtonHenselSystems
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {ι : Type}

theorem exists_specializeCoeffs_eval_of_mem_adjoin {s : ι → Ω} {θ x : Ω} (hx : x ∈ Algebra.adjoin k (insert θ (Set.range s))) :
    ∃ H : (MvPolynomial ι k)[X], x = (specializeCoeffs H s).eval θ := by
  let ev : (MvPolynomial ι k)[X] →ₐ[k] Ω :=
    Polynomial.eval₂AlgHom (MvPolynomial.aeval s) θ (fun _ => Commute.all _ _)
  have hle : Algebra.adjoin k (insert θ (Set.range s)) ≤ ev.range := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact ⟨Polynomial.X, by simp [ev]⟩
    · exact ⟨Polynomial.C (MvPolynomial.X j), by simp [ev]⟩
  obtain ⟨H, hH⟩ := hle hx
  refine ⟨H, ?_⟩
  rw [← hH]
  simp [ev, specializeCoeffs, Polynomial.eval_map]

noncomputable def evalInSubalgebra {R : Subalgebra k Ω} (sR : ι → R) (θR : R) : (MvPolynomial ι k)[X] →+* R :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (algebraMap k R) sR) θR

theorem coe_evalInSubalgebra {R : Subalgebra k Ω} (sR : ι → R) (θR : R) (H : (MvPolynomial ι k)[X]) :
    ((evalInSubalgebra sR θR H : R) : Ω) = (specializeCoeffs H (fun j => (sR j : Ω))).eval (θR : Ω) := by
  have h1 : (algebraMap R Ω).comp (MvPolynomial.eval₂Hom (algebraMap k R) sR) =
      (MvPolynomial.aeval (fun j => (sR j : Ω))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [MvPolynomial.aeval_C]
    · intro j; simp
  change algebraMap R Ω (evalInSubalgebra sR θR H) = _
  simp only [evalInSubalgebra, Polynomial.coe_eval₂RingHom, specializeCoeffs, Polynomial.eval_map]
  rw [Polynomial.hom_eval₂, h1]; rfl

theorem algHom_evalInSubalgebra {R : Subalgebra k Ω} (σ : R →ₐ[k] Ω) (sR : ι → R) (θR : R) (s' : ι → Ω) (θ' : Ω)
    (hs : ∀ j, σ (sR j) = s' j) (hθ : σ θR = θ') (H : (MvPolynomial ι k)[X]) :
    σ (evalInSubalgebra sR θR H) = (specializeCoeffs H s').eval θ' := by
  have : σ.toRingHom.comp (evalInSubalgebra sR θR) =
      Polynomial.eval₂RingHom (MvPolynomial.aeval s').toRingHom θ' := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, evalInSubalgebra, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change σ (MvPolynomial.eval₂Hom (algebraMap k R) sR c) = _
      induction c using MvPolynomial.induction_on with
      | C a => simp [MvPolynomial.aeval_C]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X, hs,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; simp [Polynomial.eval₂_mul]
    · simp [evalInSubalgebra, hθ]
  have h2 := congrArg (fun F => F H) this
  simp only [RingHom.comp_apply] at h2
  change σ (evalInSubalgebra sR θR H) = _ at h2
  rw [h2]
  simp [specializeCoeffs, Polynomial.eval_map]

theorem exists_ne_zero_mul_coeff_mem_adjoin (s : Set Ω) (f : Polynomial Ω) (hf : ∀ n, f.coeff n ∈ IntermediateField.adjoin k s) :
    ∃ D ∈ Algebra.adjoin k s, D ≠ 0 ∧ ∀ n, D * f.coeff n ∈ Algebra.adjoin k s := by
  classical
  have key : ∀ t : Finset ℕ, ∃ D ∈ Algebra.adjoin k s, D ≠ 0 ∧ ∀ n ∈ t, D * f.coeff n ∈ Algebra.adjoin k s := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    | insert n t _ ih =>
      obtain ⟨D, hD, hD0, hDt⟩ := ih
      obtain ⟨r, hr, q, hq, he⟩ := IntermediateField.mem_adjoin_iff_div.1 (hf n)
      by_cases hq0 : q = 0
      · refine ⟨D, hD, hD0, ?_⟩
        intro m hm
        rcases Finset.mem_insert.1 hm with rfl | hm
        · rw [he, hq0, div_zero, mul_zero]; exact zero_mem _
        · exact hDt m hm
      · refine ⟨q * D, mul_mem hq hD, mul_ne_zero hq0 hD0, ?_⟩
        intro m hm
        rcases Finset.mem_insert.1 hm with rfl | hm
        · have : q * D * f.coeff m = D * r := by rw [he]; field_simp
          rw [this]; exact mul_mem hD hr
        · rw [mul_assoc]; exact mul_mem hq (hDt m hm)
  obtain ⟨D, hD, hD0, hDt⟩ := key f.support
  refine ⟨D, hD, hD0, fun n => ?_⟩
  by_cases hn : n ∈ f.support
  · exact hDt n hn
  · rw [Polynomial.notMem_support_iff.1 hn, mul_zero]; exact zero_mem _

theorem isIsolatedSimpleRoot_C_mul {w : Valuation Ω ℝ≥0} {f : Polynomial Ω} {a : Ω} {ρ : ℝ≥0} (h : IsIsolatedSimpleRoot w f a ρ)
    {D : Ω} (hD : D ≠ 0) : IsIsolatedSimpleRoot w (Polynomial.C D * f) a ρ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [Polynomial.derivative_C_mul, h2, hD], fun i hi => ?_⟩
  have e : ∀ g : Polynomial Ω, Polynomial.C D * g = D • g := fun g => (Polynomial.smul_eq_C_mul D).symm
  rw [e, map_smul, Polynomial.eval_smul, smul_eq_mul, ← e, Polynomial.derivative_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C, map_mul, map_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h3 i hi) zero_le

theorem sup_adjoin_simple_eq_adjoin_insert (s : Set Ω) (c : Ω) :
    IntermediateField.adjoin k s ⊔ k⟮c⟯ = IntermediateField.adjoin k (insert c s) := by
  rw [Set.insert_eq, IntermediateField.adjoin_union, sup_comm]

end Desingularization.SemistableReduction.GoodCharts.NewtonHenselSystems
