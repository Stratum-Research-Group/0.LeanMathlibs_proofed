import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.StableChartRefinement.ClosedBallIdeal
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

section
variable {B : Type*} [CommRing B] {m : ℕ}

noncomputable def jacobianNormalizedSystem (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B) :
    Fin m → MvPolynomial (Fin m) B :=
  fun i => ∑ j, C ((u • (Desingularization.HenselianFunctions.jacobian G y₀).adjugate) i j) * G j

theorem aeval_jacobianNormalizedSystem (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B) (y : Fin m → B) (i : Fin m) :
    aeval y (jacobianNormalizedSystem G y₀ u i) = ∑ j, (u • (Desingularization.HenselianFunctions.jacobian G y₀).adjugate) i j * aeval y (G j) := by
  simp [jacobianNormalizedSystem, map_sum]

theorem aeval_jacobianNormalizedSystem_mem (K : Ideal B) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B)
    (hG : ∀ i, aeval y₀ (G i) ∈ K) (i : Fin m) : aeval y₀ (jacobianNormalizedSystem G y₀ u i) ∈ K := by
  rw [aeval_jacobianNormalizedSystem]
  exact K.sum_mem fun j _ => K.mul_mem_left _ (hG j)

theorem aeval_pderiv_jacobianNormalizedSystem_sub_mem (K : Ideal B) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B)
    (hu : u * (Desingularization.HenselianFunctions.jacobian G y₀).det - 1 ∈ K) (i l : Fin m) :
    aeval y₀ (pderiv l (jacobianNormalizedSystem G y₀ u i)) - (if i = l then 1 else 0) ∈ K := by
  have h1 : aeval y₀ (pderiv l (jacobianNormalizedSystem G y₀ u i)) = ((u • (Desingularization.HenselianFunctions.jacobian G y₀).adjugate) * Desingularization.HenselianFunctions.jacobian G y₀) i l := by
    simp [jacobianNormalizedSystem, map_sum, Matrix.mul_apply, Desingularization.HenselianFunctions.jacobian]
  rw [h1, Matrix.smul_mul, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i = l
  · simpa [h] using hu
  · simp [h]

theorem det_jacobian_jacobianNormalizedSystem_sub_one_mem (K : Ideal B) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B)
    (hu : u * (Desingularization.HenselianFunctions.jacobian G y₀).det - 1 ∈ K) : (Desingularization.HenselianFunctions.jacobian (jacobianNormalizedSystem G y₀ u) y₀).det - 1 ∈ K := by
  have := Desingularization.HenselianFunctions.HenselLemma.det_sub_det_mem K 1 (Desingularization.HenselianFunctions.jacobian (jacobianNormalizedSystem G y₀ u) y₀) (fun i l => by
    rw [Matrix.one_apply]; exact aeval_pderiv_jacobianNormalizedSystem_sub_mem K G y₀ u hu i l)
  rwa [Matrix.det_one] at this

theorem eval₂_jacobianNormalizedSystem_eq_zero {F : Type*} [CommRing F] (ρ : B →+* F) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B)
    (u : B) (y : Fin m → F) (h : ∀ j, eval₂ ρ y (G j) = 0) (i : Fin m) : eval₂ ρ y (jacobianNormalizedSystem G y₀ u i) = 0 := by
  simp [jacobianNormalizedSystem, eval₂_sum, h]
end

theorem mem_map_C_of_coeff_mem {A σ : Type*} [CommRing A] (b : MvPolynomial σ A) (J : Ideal A)
    (h : ∀ d ∈ b.support, coeff d b ∈ J) : b ∈ J.map (C : A →+* MvPolynomial σ A) :=
  mem_map_C_iff.2 fun d => by
    by_cases hd : d ∈ b.support
    · exact h d hd
    · rw [notMem_support_iff.1 hd]; exact J.zero_mem

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem tendsto_limUnder_of_sub_mem_pow [CompleteSpace F] {B : Type*} [CommRing B] (J : Ideal B) (φ : B →+ F) (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hφ : ∀ n, ∀ x ∈ J ^ n, ‖φ x‖ ≤ θ ^ n) (b : ℕ → B) (hb : ∀ n, b (n + 1) - b n ∈ J ^ (n + 1)) :
    Tendsto (fun n => φ (b n)) atTop (𝓝 (limUnder atTop fun n => φ (b n))) ∧
      ∀ n, ‖limUnder atTop (fun n => φ (b n)) - φ (b n)‖ ≤ θ ^ (n + 1) := by
  obtain ⟨L, hL, hbd⟩ := exists_tendsto_of_norm_succ_sub_le_pow (fun n => φ (b n)) θ hθ0 hθ1
    (fun n => by rw [← map_sub]; exact hφ _ _ (hb n))
  rw [hL.limUnder_eq]
  exact ⟨hL, hbd⟩

theorem tendsto_eval₂ {R ι : Type*} [CommRing R] (φ : R →+* F) (Q : MvPolynomial ι R) (v : ℕ → ι → F)
    (y : ι → F) (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (y i))) :
    Tendsto (fun n => eval₂ φ (v n) Q) atTop (𝓝 (eval₂ φ y Q)) := by
  have := ((MvPolynomial.continuous_eval (map φ Q)).tendsto y).comp (tendsto_pi_nhds.2 hv)
  simpa [Function.comp_def, eval_map] using this

theorem tendsto_zero_of_norm_le_pow (g : ℕ → F) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (h : ∀ n, ‖g n‖ ≤ θ ^ (n + 1)) :
    Tendsto g atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ => θ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).comp (tendsto_add_atTop_nat 1)
  exact squeeze_zero_norm h h2

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall
