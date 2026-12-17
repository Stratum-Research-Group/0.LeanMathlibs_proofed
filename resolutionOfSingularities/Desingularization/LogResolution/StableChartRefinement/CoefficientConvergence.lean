import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.StableChartRefinement.JacobianNormalizedSystem
open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {A : Type u} [CommRing A] {e : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem exists_span_le_closedBallIdeal (I : Ideal A) (s : Finset A) (hs : ∀ g ∈ s, g ∈ I) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) :
    ∃ θ : ℝ, ∃ h0 : 0 ≤ θ, θ < 1 ∧ Ideal.span (s : Set A) ≤ closedBallIdeal π hπ.1 θ h0 := by
  refine ⟨((s.sup fun g => ‖π g‖₊ : NNReal) : ℝ), NNReal.coe_nonneg _, ?_, Ideal.span_le.2 fun g hg => ?_⟩
  · have : s.sup (fun g => ‖π g‖₊) < 1 := (Finset.sup_lt_iff (by norm_num)).2 fun g hg => by
      have := hπ.2 g (hs g hg)
      rw [← NNReal.coe_lt_coe, coe_nnnorm]
      simpa using this
    exact_mod_cast this
  · show ‖π g‖ ≤ _
    have := Finset.le_sup (f := fun g => ‖π g‖₊) (Finset.mem_coe.1 hg)
    rw [← coe_nnnorm]
    exact_mod_cast this

theorem norm_coeff_le_pow_of_mem_map_pow (π : A →+* F) (hπ1 : ∀ a, ‖π a‖ ≤ 1) (I₀ : Ideal A) (θ : ℝ) (h0 : 0 ≤ θ)
    (hb : I₀ ≤ closedBallIdeal π hπ1 θ h0) (n : ℕ) (x : MvPolynomial (Fin e) A)
    (hx : x ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ n) (d : Fin e →₀ ℕ) : ‖π (coeff d x)‖ ≤ θ ^ n := by
  rw [← Ideal.map_pow] at hx
  have h1 := mem_map_C_iff.1 hx d
  exact (mem_closedBallIdeal π hπ1).1 (closedBallIdeal_pow_le π hπ1 θ h0 n (Ideal.pow_right_mono hb n h1))

theorem norm_eval₂Hom_le_pow_of_mem_map_pow (π : A →+* F) (hπ1 : ∀ a, ‖π a‖ ≤ 1) (I₀ : Ideal A) (θ : ℝ) (h0 : 0 ≤ θ)
    (hb : I₀ ≤ closedBallIdeal π hπ1 θ h0) (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1) (n : ℕ) (x : MvPolynomial (Fin e) A)
    (hx : x ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ n) : ‖eval₂Hom π σ x‖ ≤ θ ^ n := by
  have hρ1 : ∀ b, ‖eval₂Hom π σ b‖ ≤ 1 := fun b => norm_eval₂_le_one π hπ1 σ hσ b
  have hJ : I₀.map (C : A →+* MvPolynomial (Fin e) A) ≤ closedBallIdeal (eval₂Hom π σ) hρ1 θ h0 :=
    Ideal.map_le_iff_le_comap.2 fun a ha => by
      rw [Ideal.mem_comap, mem_closedBallIdeal, eval₂Hom_C]; exact hb ha
  exact (mem_closedBallIdeal _ hρ1).1 (closedBallIdeal_pow_le _ hρ1 θ h0 n (Ideal.pow_right_mono hJ n hx))

theorem isAdmissible_eval₂Hom (I : Ideal A) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) (eval₂Hom π σ) := by
  have hρ1 : ∀ b, ‖eval₂Hom π σ b‖ ≤ 1 := fun b => norm_eval₂_le_one π hπ.1 σ hσ b
  refine ⟨hρ1, fun b hb => ?_⟩
  have : I.map (C : A →+* MvPolynomial (Fin e) A) ≤ normLtOneIdeal (eval₂Hom π σ) hρ1 :=
    Ideal.map_le_iff_le_comap.2 fun a ha => by
      rw [Ideal.mem_comap, mem_normLtOneIdeal, eval₂Hom_C]; exact hπ.2 a ha
  exact (mem_normLtOneIdeal _ hρ1).1 (this hb)

theorem tendsto_coeff_limUnder_of_sub_mem_pow [CompleteSpace F] (π : A →+* F) (hπ1 : ∀ a, ‖π a‖ ≤ 1) (I₀ : Ideal A) (θ : ℝ) (h0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hb : I₀ ≤ closedBallIdeal π hπ1 θ h0) (b : ℕ → MvPolynomial (Fin e) A)
    (hbi : ∀ n, b (n + 1) - b n ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1)) (d : Fin e →₀ ℕ) :
    Tendsto (fun n => π (coeff d (b n))) atTop (𝓝 (limUnder atTop fun n => π (coeff d (b n)))) ∧
      ∀ n, ‖limUnder atTop (fun n => π (coeff d (b n))) - π (coeff d (b n))‖ ≤ θ ^ (n + 1) :=
  tendsto_limUnder_of_sub_mem_pow _ (AddMonoidHom.mk' (fun x => π (coeff d x)) (fun x y => by simp)) θ h0 hθ1
    (fun n x hx => norm_coeff_le_pow_of_mem_map_pow π hπ1 I₀ θ h0 hb n x hx d) b hbi

theorem tendsto_eval₂Hom_limUnder_of_sub_mem_pow [CompleteSpace F] (π : A →+* F) (hπ1 : ∀ a, ‖π a‖ ≤ 1) (I₀ : Ideal A) (θ : ℝ) (h0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hb : I₀ ≤ closedBallIdeal π hπ1 θ h0) (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1)
    (b : ℕ → MvPolynomial (Fin e) A)
    (hbi : ∀ n, b (n + 1) - b n ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1)) :
    Tendsto (fun n => eval₂Hom π σ (b n)) atTop (𝓝 (limUnder atTop fun n => eval₂Hom π σ (b n))) ∧
      ∀ n, ‖limUnder atTop (fun n => eval₂Hom π σ (b n)) - eval₂Hom π σ (b n)‖ ≤ θ ^ (n + 1) :=
  tendsto_limUnder_of_sub_mem_pow _ (eval₂Hom π σ).toAddMonoidHom θ h0 hθ1
    (fun n x hx => norm_eval₂Hom_le_pow_of_mem_map_pow π hπ1 I₀ θ h0 hb σ hσ n x hx) b hbi

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall
