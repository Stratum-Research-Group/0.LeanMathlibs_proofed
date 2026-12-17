import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.WeightedCentre
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.Equiv

noncomputable section

namespace LargeCharacteristic

open MvPolynomial

private theorem initialFactorHomogeneous_exists_extremal {τ k : Type*} [Field k] (W : τ → ℝ)
    (P Q : MvPolynomial τ k) (x0 y0 : τ →₀ ℕ) (hx0 : x0 ∈ P.support) (hy0 : y0 ∈ Q.support)
    (hext : ∀ x ∈ P.support, ∀ y ∈ Q.support,
      Finsupp.weight W x + Finsupp.weight W y = Finsupp.weight W x0 + Finsupp.weight W y0 →
        Finsupp.weight W x = Finsupp.weight W x0) :
    ∃ m ∈ (P * Q).support,
      Finsupp.weight W m = Finsupp.weight W x0 + Finsupp.weight W y0 := by
  classical
  have hPt : weightedHomogeneousComponent W (Finsupp.weight W x0) P ≠ 0 := by
    intro h
    have h0 := congrArg (coeff x0) h
    rw [coeff_weightedHomogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero_apply] at h0
    exact (mem_support_iff.mp hx0) h0
  have hQt : weightedHomogeneousComponent W (Finsupp.weight W y0) Q ≠ 0 := by
    intro h
    have h0 := congrArg (coeff y0) h
    rw [coeff_weightedHomogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero_apply] at h0
    exact (mem_support_iff.mp hy0) h0
  obtain ⟨m, hm⟩ := ne_zero_iff.mp (mul_ne_zero hPt hQt)
  have hwm : Finsupp.weight W m = Finsupp.weight W x0 + Finsupp.weight W y0 :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ P).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ Q)) hm
  refine ⟨m, ?_, hwm⟩
  rw [mem_support_iff]
  convert hm using 1
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl ?_
  rintro ⟨x, y⟩ hxy
  replace hxy : x + y = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
  dsimp only
  simp only [coeff_weightedHomogeneousComponent]
  by_cases hx : coeff x P = 0
  · simp [hx]
  by_cases hy : coeff y Q = 0
  · simp [hy]
  have hsum : Finsupp.weight W x + Finsupp.weight W y =
      Finsupp.weight W x0 + Finsupp.weight W y0 := by
    rw [← hwm, ← hxy, map_add]
  have hxw := hext x (mem_support_iff.mpr hx) y (mem_support_iff.mpr hy) hsum
  have hyw : Finsupp.weight W y = Finsupp.weight W y0 := by linarith
  rw [if_pos hxw, if_pos hyw]

private theorem initialFactorHomogeneous_mvPolynomial {τ k : Type*} [Field k] (W : τ → ℝ)
    (P Q : MvPolynomial τ k) (hPQ : P * Q ≠ 0) (d : ℝ)
    (hom : ∀ m ∈ (P * Q).support, Finsupp.weight W m = d) :
    ∃ d1 : ℝ, ∀ x ∈ P.support, Finsupp.weight W x = d1 := by
  have hP : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    exact left_ne_zero_of_mul hPQ
  have hQ : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    exact right_ne_zero_of_mul hPQ
  obtain ⟨x1, hx1, hx1m⟩ := Finset.exists_max_image P.support (⇑(Finsupp.weight W)) hP
  obtain ⟨x0, hx0, hx0m⟩ := Finset.exists_min_image P.support (⇑(Finsupp.weight W)) hP
  obtain ⟨y1, hy1, hy1m⟩ := Finset.exists_max_image Q.support (⇑(Finsupp.weight W)) hQ
  obtain ⟨y0, hy0, hy0m⟩ := Finset.exists_min_image Q.support (⇑(Finsupp.weight W)) hQ
  obtain ⟨m1, hm1, hwm1⟩ := initialFactorHomogeneous_exists_extremal W P Q x1 y1 hx1 hy1
    (fun x hx y hy h => by
      have h1 := hx1m x hx
      have h2 := hy1m y hy
      linarith)
  obtain ⟨m0, hm0, hwm0⟩ := initialFactorHomogeneous_exists_extremal W P Q x0 y0 hx0 hy0
    (fun x hx y hy h => by
      have h1 := hx0m x hx
      have h2 := hy0m y hy
      linarith)
  have e1 := hom m1 hm1
  have e0 := hom m0 hm0
  have hy := hy0m y1 hy1
  refine ⟨Finsupp.weight W x1, fun x hx => ?_⟩
  have h1 := hx1m x hx
  have h2 := hx0m x hx
  linarith

private theorem initialFactorHomogeneous_weight {σ : Type*} [Fintype σ] (w : σ → ℝ) (t : ℝ)
    (m : Option σ →₀ ℕ) :
    Finsupp.weight (fun o : Option σ => o.elim t w) m =
      exponentWeight w m.some + (m none : ℝ) * t := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, Finsupp.some_apply, nsmul_eq_mul, exponentWeight]
  ring

theorem initialFactorHomogeneous_of_mul {σ k : Type*} [Fintype σ] [Field k] (w : σ → ℝ)
    (t d : ℝ) (G H : Polynomial (MvPolynomial σ k)) (hGH : G * H ≠ 0)
    (hom : ∀ i, ∀ β ∈ ((G * H).coeff i).support, exponentWeight w β + i * t = d) :
    ∃ d1 : ℝ, ∀ i, ∀ β ∈ (G.coeff i).support, exponentWeight w β + i * t = d1 := by
  classical
  have hcoeff : ∀ (P : Polynomial (MvPolynomial σ k)) (i : ℕ) (β : σ →₀ ℕ),
      (P.coeff i).coeff β = ((optionEquivLeft k σ).symm P).coeff (β.optionElim i) := by
    intro P i β
    rw [← optionEquivLeft_coeff_coeff, AlgEquiv.apply_symm_apply]
  obtain ⟨d1, hd1⟩ := initialFactorHomogeneous_mvPolynomial (fun o : Option σ => o.elim t w)
    ((optionEquivLeft k σ).symm G) ((optionEquivLeft k σ).symm H)
    (by
      rw [← map_mul (optionEquivLeft k σ).symm G H]
      exact (map_ne_zero_iff _ (optionEquivLeft k σ).symm.injective).mpr hGH) d
    (by
      intro m hm
      rw [← map_mul (optionEquivLeft k σ).symm G H, mem_support_iff,
        ← optionEquivLeft_coeff_some_coeff_none, AlgEquiv.apply_symm_apply] at hm
      rw [initialFactorHomogeneous_weight]
      exact hom (m none) m.some (mem_support_iff.mpr hm))
  refine ⟨d1, fun i β hβ => ?_⟩
  have hw := hd1 (β.optionElim i) (by
    rw [mem_support_iff, ← hcoeff]
    exact mem_support_iff.mp hβ)
  rw [initialFactorHomogeneous_weight, Finsupp.optionElim_apply_none] at hw
  have hs : (β.optionElim i).some = β := by
    ext s
    rw [Finsupp.some_apply, Finsupp.optionElim_apply_some]
  rw [hs] at hw
  exact hw

end LargeCharacteristic

end
