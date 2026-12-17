import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.Curves.GaloisCharts.AssociatedGradedPolynomial
import Foliation.Curves.GaloisCharts.WeightedRootExtension
import Foliation.Curves.GaloisCharts.WeightedMonomialIdeal

namespace Foliation.Curves.GaloisCharts

open IsLocalRing MvPolynomial

universe u

noncomputable def weightScaledExponent {n : ℕ} (w : Fin n → ℕ) (α : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => w i * α i)

@[simp] theorem weightScaledExponent_apply {n : ℕ} (w : Fin n → ℕ) (α : Fin n →₀ ℕ) (i : Fin n) : weightScaledExponent w α i = w i * α i := rfl

theorem weightScaledExponent_injective {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) : Function.Injective (weightScaledExponent w) := by
  intro α β h
  ext i
  have := congrArg (fun γ => γ i) h
  simp only [weightScaledExponent_apply] at this
  exact Nat.eq_of_mul_eq_mul_left (hw i) this

theorem degree_weightScaledExponent {n : ℕ} (w : Fin n → ℕ) (α : Fin n →₀ ℕ) :
    Finsupp.degree (weightScaledExponent w α) = Finsupp.weight w α := by
  rw [Finsupp.degree_eq_sum, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [mul_comm]

theorem regularParamsWeightedGradedIsPolynomial_of_associatedGraded_of_rootExtension (hQ : AssociatedGradedIsPolynomial.{u}) (hR : ExistsWeightedRootExtension.{u}) : RegularParamsWeightedGradedIsPolynomial.{u} := by
  intro O _ _ _ _ n x hspan hdim hinf w hw a φ hφ hev s
  classical
  obtain ⟨R, _, _, _, M, y, hMmax, hinfR, hspanM, hht, hyx, hcomap⟩ := hR O n x hspan hdim hinf w hw
  set f := algebraMap O R
  set P : MvPolynomial (Fin n) R := ∑ α ∈ φ.support, monomial (weightScaledExponent w α) (f (coeff α φ)) with hP
  have hPh : P.IsHomogeneous a := by
    refine IsHomogeneous.sum _ _ _ (fun α hα => isHomogeneous_monomial _ ?_)
    rw [degree_weightScaledExponent]
    exact hφ (mem_support_iff.1 hα)
  have hcoeff : ∀ α, coeff (weightScaledExponent w α) P = f (coeff α φ) := by
    intro α
    rw [hP, coeff_sum]
    by_cases hα : α ∈ φ.support
    · rw [Finset.sum_eq_single α]
      · rw [coeff_monomial, if_pos rfl]
      · intro β _ hβα
        rw [coeff_monomial, if_neg]
        intro h; exact hβα (weightScaledExponent_injective hw h)
      · intro h; exact absurd hα h
    · rw [Finset.sum_eq_zero]
      · rw [notMem_support_iff.1 hα, map_zero]
      · intro β hβ
        rw [coeff_monomial, if_neg]
        intro h; rw [weightScaledExponent_injective hw h] at hβ; exact hα hβ

  have hmon : ∀ β : Fin n →₀ ℕ, f (β.prod fun i e => x i ^ e) = (weightScaledExponent w β).prod fun i e => y i ^ e := by
    intro β
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [map_pow, ← hyx, weightScaledExponent_apply, pow_mul]
  have hevP : eval y P = f (eval x φ) := by
    conv_rhs => rw [φ.as_sum]
    rw [hP, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [eval_monomial, eval_monomial, map_mul, hmon]
  have hmap : ∀ z ∈ weightedIdeal x w (a + 1), f z ∈ M ^ (a + 1) := by
    intro z hz
    have hle : (weightedIdeal x w (a + 1)).map f ≤ M ^ (a + 1) := by
      unfold weightedIdeal
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
      rw [hmon, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have hyM : ∀ i, y i ∈ M := fun i => hspanM ▸ Ideal.subset_span ⟨i, rfl⟩
      have h1 : (∏ i, y i ^ (weightScaledExponent w β) i) ∈ ∏ i, M ^ (weightScaledExponent w β i) :=
        Ideal.prod_mem_prod (fun i _ => Ideal.pow_mem_pow (hyM i) _)
      rw [Finset.prod_pow_eq_pow_sum] at h1
      refine Ideal.pow_le_pow_right ?_ h1
      have : (∑ i, weightScaledExponent w β i) = Finsupp.weight w β := by
        rw [← degree_weightScaledExponent, Finsupp.degree_eq_sum]
      omega
    exact hle (Ideal.mem_map_of_mem f hz)
  have hPM : eval y P ∈ M ^ (a + 1) := by rw [hevP]; exact hmap _ hev
  have hall := hQ R M hMmax hinfR n y hspanM hht a P hPh hPM
  have := hall (weightScaledExponent w s)
  rw [hcoeff] at this
  rw [← hcomap]
  exact this

theorem regularParamsWeightedGradedIsPolynomial : RegularParamsWeightedGradedIsPolynomial.{u} := regularParamsWeightedGradedIsPolynomial_of_associatedGraded_of_rootExtension associatedGradedIsPolynomial existsWeightedRootExtension

end Foliation.Curves.GaloisCharts
