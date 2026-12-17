import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductOverZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent
open MvPolynomial

section
variable {Kh : Type*} [Field Kh] {BaseRing : Type*} [CommRing BaseRing] (ιA : BaseRing →+* Kh) {σ : Type*} [Fintype σ]
  [DecidableEq σ] (v : σ → Kh) (inv : σ → Prop) [DecidablePred inv]

noncomputable def invertibleMonomial : Kh := ∏ s, if inv s then v s else 1

noncomputable def invertibleMonomialPolynomial : MvPolynomial σ BaseRing := ∏ s, if inv s then X s else 1

theorem eval_invertibleMonomialPolynomial : eval₂ ιA v (invertibleMonomialPolynomial (BaseRing := BaseRing) inv) = invertibleMonomial v inv := by
  unfold invertibleMonomialPolynomial invertibleMonomial
  rw [eval₂_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  split_ifs <;> simp

def IsLaurentPolynomial (b : Kh) : Prop := ∃ (N : ℕ) (f : MvPolynomial σ BaseRing), invertibleMonomial v inv ^ N * b = eval₂ ιA v f

variable {ιA v inv}

theorem isLaurentPolynomial_eval (f : MvPolynomial σ BaseRing) : IsLaurentPolynomial ιA v inv (eval₂ ιA v f) :=
  ⟨0, f, by rw [pow_zero, one_mul]⟩

theorem isLaurentPolynomial_add {b₁ b₂ : Kh} (h₁ : IsLaurentPolynomial ιA v inv b₁) (h₂ : IsLaurentPolynomial ιA v inv b₂) :
    IsLaurentPolynomial ιA v inv (b₁ + b₂) := by
  obtain ⟨N₁, f₁, e₁⟩ := h₁
  obtain ⟨N₂, f₂, e₂⟩ := h₂
  refine ⟨N₁ + N₂, invertibleMonomialPolynomial inv ^ N₂ * f₁ + invertibleMonomialPolynomial inv ^ N₁ * f₂, ?_⟩
  rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_pow, eval₂_pow, eval_invertibleMonomialPolynomial, ← e₁, ← e₂]
  ring

theorem isLaurentPolynomial_mul {b₁ b₂ : Kh} (h₁ : IsLaurentPolynomial ιA v inv b₁) (h₂ : IsLaurentPolynomial ιA v inv b₂) :
    IsLaurentPolynomial ιA v inv (b₁ * b₂) := by
  obtain ⟨N₁, f₁, e₁⟩ := h₁
  obtain ⟨N₂, f₂, e₂⟩ := h₂
  refine ⟨N₁ + N₂, f₁ * f₂, ?_⟩
  rw [eval₂_mul, ← e₁, ← e₂]
  ring

theorem isLaurentPolynomial_inv {s : σ} (hs : inv s) (hv : v s ≠ 0) : IsLaurentPolynomial ιA v inv (v s)⁻¹ := by
  refine ⟨1, ∏ t ∈ Finset.univ.erase s, if inv t then X t else 1, ?_⟩
  rw [pow_one, eval₂_prod]
  unfold invertibleMonomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), if_pos hs, mul_comm, ← mul_assoc,
    inv_mul_cancel₀ hv, one_mul]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem coeff_mul_eq_of_algebraicIndependent {K : Type*} [Field K] (ιK : K →+* Kh) (jA : BaseRing →+* K) (hA : ιA = ιK.comp jA)
    (hind : ∀ P : MvPolynomial σ K, eval₂ ιK v P = 0 → P = 0) {F G : MvPolynomial σ BaseRing} {y : K}
    (h : eval₂ ιA v F * ιK y = eval₂ ιA v G) (μ : σ →₀ ℕ) : jA (coeff μ F) * y = jA (coeff μ G) := by
  have h0 := hind (map jA F * C y - map jA G) (by
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, eval₂_map, ← hA, h, sub_self])
  have := congrArg (coeff μ) h0
  rw [AddMonoidAlgebra.coeff_sub_apply, mul_comm, coeff_C_mul, coeff_map, coeff_map, MvPolynomial.coeff_zero_apply, sub_eq_zero,
    mul_comm] at this
  exact this

theorem eval_mem_of_coeff_mem {R' : Type*} [CommRing R'] (ψ : MvPolynomial σ BaseRing →+* R') (q : Ideal R')
    (F : MvPolynomial σ BaseRing) (h : ∀ μ, ψ (C (coeff μ F)) ∈ q) : ψ F ∈ q := by
  rw [as_sum F, map_sum]
  refine Ideal.sum_mem _ fun μ _ => ?_
  rw [← mul_one (coeff μ F), ← smul_eq_mul, ← smul_monomial, smul_eq_C_mul, map_mul]
  exact Ideal.mul_mem_right _ _ (h μ)

end

theorem exists_pow_mul_mem_of_mem_adjoin_inv {Λ Kh : Type*} [CommRing Λ] [Field Kh] [Algebra Λ Kh] (B₀ : Subalgebra Λ Kh) {h : Kh}
    (hh : h ∈ B₀) (hne : h ≠ 0) {c : Kh} (hc : c ∈ Algebra.adjoin Λ ((B₀ : Set Kh) ∪ {h⁻¹})) :
    ∃ N : ℕ, h ^ N * c ∈ B₀ := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hne]; exact B₀.one_mem⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact B₀.algebraMap_mem r⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨N₁, h₁⟩ := ihx
    obtain ⟨N₂, h₂⟩ := ihy
    refine ⟨N₁ + N₂, ?_⟩
    have e : h ^ (N₁ + N₂) * (x + y) = h ^ N₂ * (h ^ N₁ * x) + h ^ N₁ * (h ^ N₂ * y) := by ring
    rw [e]
    exact B₀.add_mem (B₀.mul_mem (B₀.pow_mem hh _) h₁) (B₀.mul_mem (B₀.pow_mem hh _) h₂)
  | mul x y _ _ ihx ihy =>
    obtain ⟨N₁, h₁⟩ := ihx
    obtain ⟨N₂, h₂⟩ := ihy
    refine ⟨N₁ + N₂, ?_⟩
    have e : h ^ (N₁ + N₂) * (x * y) = (h ^ N₁ * x) * (h ^ N₂ * y) := by ring
    rw [e]
    exact B₀.mul_mem h₁ h₂

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent
