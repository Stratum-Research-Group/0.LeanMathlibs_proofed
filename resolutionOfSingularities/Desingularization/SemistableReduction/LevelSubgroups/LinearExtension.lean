import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelSubgroups.MonomialClassSpanApproximation
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix

section
variable {σ : Type} {κ E : Type u} [Field κ] [Field E] (I : Ideal (MvPolynomial σ κ)) (φ : κ →+* E)

lemma exists_linearMap_vanishing_dual {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → (σ →₀ ℕ))
    (li : LinearIndependent κ fun i => (I.restrictScalars κ).mkQ (MvPolynomial.monomial (e i) (1 : κ))) (i : ι) :
    ∃ f : MvPolynomial σ κ →ₗ[κ] κ, (∀ G ∈ I, f G = 0) ∧
      ∀ l, f (MvPolynomial.monomial (e l) 1) = if l = i then 1 else 0 := by
  classical
  obtain ⟨h, hh⟩ := LinearMap.exists_extend ((Finsupp.lapply i).comp li.repr)
  refine ⟨h.comp (I.restrictScalars κ).mkQ, ?_, ?_⟩
  · intro G hG
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.restrictScalars_mem _ _ _).mpr hG), map_zero]
  · intro l
    have hmem : (I.restrictScalars κ).mkQ (MvPolynomial.monomial (e l) (1 : κ)) ∈
        Submodule.span κ (Set.range fun i => (I.restrictScalars κ).mkQ (MvPolynomial.monomial (e i) (1 : κ))) :=
      Submodule.subset_span ⟨l, rfl⟩
    have := LinearMap.congr_fun hh ⟨_, hmem⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      li.repr_eq_single l _ rfl, Finsupp.lapply_apply, Finsupp.single_apply] at this
    rw [LinearMap.comp_apply, this]

noncomputable def linearExtension (f : MvPolynomial σ κ →ₗ[κ] κ) : MvPolynomial σ E →ₗ[E] E :=
  (basisMonomials σ E).constr E fun γ => φ (f (MvPolynomial.monomial γ 1))

variable {I φ}

lemma linearExtension_monomial (f : MvPolynomial σ κ →ₗ[κ] κ) (γ : σ →₀ ℕ) (a : E) :
    linearExtension φ f (MvPolynomial.monomial γ a) = a * φ (f (MvPolynomial.monomial γ 1)) := by
  have : (MvPolynomial.monomial γ a : MvPolynomial σ E) = a • basisMonomials σ E γ := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, linearExtension, (basisMonomials σ E).constr_basis, smul_eq_mul]

lemma linearExtension_map (f : MvPolynomial σ κ →ₗ[κ] κ) (g : MvPolynomial σ κ) :
    linearExtension φ f (MvPolynomial.map φ g) = φ (f g) := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hm : (MvPolynomial.monomial γ (coeff γ g) : MvPolynomial σ κ) = coeff γ g • MvPolynomial.monomial γ (1 : κ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [map_monomial, linearExtension_monomial, hm, map_smul, smul_eq_mul, map_mul]

lemma linearExtension_eq_zero_of_mem_map (f : MvPolynomial σ κ →ₗ[κ] κ) (hf : ∀ G ∈ I, f G = 0) :
    ∀ F ∈ I.map (MvPolynomial.map φ), linearExtension φ f F = 0 := by
  have key : ∀ q : MvPolynomial σ E, ∀ g ∈ I, linearExtension φ f (q * MvPolynomial.map φ g) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => intro g hg; rw [C_mul', map_smul, linearExtension_map, hf g hg, map_zero, smul_zero]
    | add q₁ q₂ h₁ h₂ => intro g hg; rw [add_mul, map_add, h₁ g hg, h₂ g hg, add_zero]
    | mul_X q n ih =>
      intro g hg
      have e : q * X n * MvPolynomial.map φ g = q * MvPolynomial.map φ (X n * g) := by
        rw [map_mul, map_X]; ring
      rw [e]; exact ih _ (I.mul_mem_left _ hg)
  intro F hF
  have : ∀ q, linearExtension φ f (q * F) = 0 := by
    refine Submodule.span_induction (p := fun F _ => ∀ q, linearExtension φ f (q * F) = 0) ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨g, hg, rfl⟩ q; exact key q g hg
    · intro q; rw [mul_zero, map_zero]
    · intro x y _ _ hx hy q; rw [mul_add, map_add, hx q, hy q, add_zero]
    · intro a x _ hx q; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  simpa using this 1

theorem eq_zero_of_sum_monomial_mem_map {ι : Type*} [Fintype ι] (e : ι → (σ →₀ ℕ))
    (li : LinearIndependent κ fun i => (I.restrictScalars κ).mkQ (MvPolynomial.monomial (e i) (1 : κ)))
    (c : ι → E) (h : ∑ i, MvPolynomial.monomial (e i) (c i) ∈ I.map (MvPolynomial.map φ)) : c = 0 := by
  classical
  funext i
  obtain ⟨f, hf1, hf2⟩ := exists_linearMap_vanishing_dual I e li i
  have := linearExtension_eq_zero_of_mem_map (φ := φ) f hf1 _ h
  rw [map_sum] at this
  simp_rw [linearExtension_monomial, hf2] at this
  simpa using this

end

end Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
