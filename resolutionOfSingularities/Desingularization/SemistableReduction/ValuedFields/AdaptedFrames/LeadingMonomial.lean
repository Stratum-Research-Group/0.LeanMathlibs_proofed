import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MonomialReduction
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation

section
variable {σ : Type} {κ E : Type u} [Field κ] [Field E] (I : Ideal (MvPolynomial σ κ)) (φ : κ →+* E)

lemma exists_polynomial_function {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → (σ →₀ ℕ))
    (li : LinearIndependent κ fun i => (I.restrictScalars κ).mkQ (monomial (e i) (1 : κ))) (i : ι) :
    ∃ f : MvPolynomial σ κ →ₗ[κ] κ, (∀ G ∈ I, f G = 0) ∧
      ∀ l, f (monomial (e l) 1) = if l = i then 1 else 0 := by
  classical
  obtain ⟨h, hh⟩ := LinearMap.exists_extend ((Finsupp.lapply i).comp li.repr)
  refine ⟨h.comp (I.restrictScalars κ).mkQ, ?_, ?_⟩
  · intro G hG
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.restrictScalars_mem _ _ _).mpr hG), _root_.map_zero]
  · intro l
    have hmem : (I.restrictScalars κ).mkQ (monomial (e l) (1 : κ)) ∈
        Submodule.span κ (Set.range fun i => (I.restrictScalars κ).mkQ (monomial (e i) (1 : κ))) :=
      Submodule.subset_span ⟨l, rfl⟩
    have := LinearMap.congr_fun hh ⟨_, hmem⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      li.repr_eq_single l _ rfl, Finsupp.lapply_apply, Finsupp.single_apply] at this
    rw [LinearMap.comp_apply, this]

noncomputable def leadingMonomial (f : MvPolynomial σ κ →ₗ[κ] κ) : MvPolynomial σ E →ₗ[E] E :=
  (basisMonomials σ E).constr E fun γ => φ (f (monomial γ 1))

variable {I φ}

lemma leadingMonomial_monomial (f : MvPolynomial σ κ →ₗ[κ] κ) (γ : σ →₀ ℕ) (a : E) :
    leadingMonomial φ f (monomial γ a) = a * φ (f (monomial γ 1)) := by
  have hma : (monomial γ a : MvPolynomial σ E) = a • basisMonomials σ E γ := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [hma, map_smul, leadingMonomial, (basisMonomials σ E).constr_basis, smul_eq_mul]

lemma leadingMonomial_map (f : MvPolynomial σ κ →ₗ[κ] κ) (g : MvPolynomial σ κ) :
    leadingMonomial φ f (MvPolynomial.map φ g) = φ (f g) := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [_root_.map_sum, _root_.map_sum, _root_.map_sum, _root_.map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hm : (monomial γ (coeff γ g) : MvPolynomial σ κ) = coeff γ g • monomial γ (1 : κ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [map_monomial, leadingMonomial_monomial, hm, map_smul, smul_eq_mul, map_mul]

lemma leadingMonomial_eq_zero (f : MvPolynomial σ κ →ₗ[κ] κ) (hf : ∀ G ∈ I, f G = 0) :
    ∀ F ∈ I.map (MvPolynomial.map φ), leadingMonomial φ f F = 0 := by
  have key : ∀ q : MvPolynomial σ E, ∀ g ∈ I, leadingMonomial φ f (q * MvPolynomial.map φ g) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => intro g hg; rw [C_mul', map_smul, leadingMonomial_map, hf g hg, _root_.map_zero, smul_zero]
    | add q₁ q₂ h₁ h₂ => intro g hg; rw [add_mul, map_add, h₁ g hg, h₂ g hg, add_zero]
    | mul_X q n ih =>
      intro g hg
      have e : q * X n * MvPolynomial.map φ g = q * MvPolynomial.map φ (X n * g) := by
        rw [map_mul, map_X]; ring
      rw [e]; exact ih _ (I.mul_mem_left _ hg)
  intro F hF
  have hall : ∀ q, leadingMonomial φ f (q * F) = 0 := by
    refine Submodule.span_induction (p := fun F _ => ∀ q, leadingMonomial φ f (q * F) = 0) ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨g, hg, rfl⟩ q; exact key q g hg
    · intro q; rw [mul_zero, _root_.map_zero]
    · intro x y _ _ hx hy q; rw [mul_add, map_add, hx q, hy q, add_zero]
    · intro a x _ hx q; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  simpa using hall 1

theorem linearIndependent_basis {ι : Type*} [Fintype ι] (e : ι → (σ →₀ ℕ))
    (li : LinearIndependent κ fun i => (I.restrictScalars κ).mkQ (monomial (e i) (1 : κ)))
    (c : ι → E) (h : ∑ i, monomial (e i) (c i) ∈ I.map (MvPolynomial.map φ)) : c = 0 := by
  classical
  funext i
  obtain ⟨f, hf1, hf2⟩ := exists_polynomial_function I e li i
  have hz := leadingMonomial_eq_zero (φ := φ) f hf1 _ h
  rw [_root_.map_sum] at hz
  simp_rw [leadingMonomial_monomial, hf2] at hz
  simpa using hz

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
