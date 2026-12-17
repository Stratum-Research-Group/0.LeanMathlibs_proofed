import Desingularization.LogResolution.StableChartRefinement.RestrictedPowerSeriesSums
open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {A : Type u} [CommRing A] {e : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem tendsto_eval₂Hom_aeval_of_approximateSolutions (I I₀ : Ideal A) (f : (MvPolynomial (Fin e) A →+* F) → F) {m : ℕ}
    (G G' : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (y₀ : Fin m → MvPolynomial (Fin e) A)
    (z : MvPolynomial (Fin m) (MvPolynomial (Fin e) A))
    (hfz : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ → ∀ y,
      (∀ i, eval₂ ρ y (G i) = 0) ∧ (∀ i, ‖y i - ρ (y₀ i)‖ < 1) → f ρ = eval₂ ρ y z)
    (hex : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ → ∃ y,
      (∀ i, eval₂ ρ y (G i) = 0) ∧ ∀ i, ‖y i - ρ (y₀ i)‖ < 1)
    (hsol : ∀ ρ : MvPolynomial (Fin e) A →+* F, ∀ y, (∀ j, eval₂ ρ y (G j) = 0) → ∀ i, eval₂ ρ y (G' i) = 0)
    (huniq : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ → ∀ y y', (∀ i, eval₂ ρ y (G' i) = 0) →
      (∀ i, ‖y i - ρ (y₀ i)‖ < 1) → (∀ i, eval₂ ρ y' (G' i) = 0) → (∀ i, ‖y' i - ρ (y₀ i)‖ < 1) → y = y')
    (Y : ℕ → Fin m → MvPolynomial (Fin e) A)
    (hY : ∀ n, (∀ i, aeval (Y n) (G' i) ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1)) ∧
      (∀ i, Y n i - y₀ i ∈ I₀.map (C : A →+* MvPolynomial (Fin e) A)) ∧
      ∀ i, Y (n + 1) i - Y n i ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1))
    (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (θ : ℝ) (h0 : 0 ≤ θ) (hθ1 : θ < 1) (hb : I₀ ≤ closedBallIdeal π hπ.1 θ h0)
    (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1) :
    Tendsto (fun n => eval₂Hom π σ (aeval (Y n) z)) atTop (𝓝 (f (eval₂Hom π σ))) := by
  set ρ := eval₂Hom π σ with hρdef
  have hρ : Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ := isAdmissible_eval₂Hom I π hπ σ hσ
  have hvl := fun l => tendsto_eval₂Hom_limUnder_of_sub_mem_pow π hπ.1 I₀ θ h0 hθ1 hb σ hσ (fun n => Y n l) (fun n => (hY n).2.2 l)
  set yσ : Fin m → F := fun l => limUnder atTop fun n => ρ (Y n l) with hyσ
  have ev : ∀ (Q : MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) n,
      eval₂ ρ (fun l => ρ (Y n l)) Q = ρ (aeval (Y n) Q) := fun Q n => Desingularization.HenselianFunctions.IsHenselianFunction.eval₂_map_eq_aeval ρ (Y n) Q
  have hT : ∀ Q : MvPolynomial (Fin m) (MvPolynomial (Fin e) A),
      Tendsto (fun n => ρ (aeval (Y n) Q)) atTop (𝓝 (eval₂ ρ yσ Q)) := by
    intro Q
    have := tendsto_eval₂ ρ Q (fun n l => ρ (Y n l)) yσ (fun l => (hvl l).1)
    simpa only [ev] using this
  have hsolσ : ∀ i, eval₂ ρ yσ (G' i) = 0 := by
    intro i
    refine tendsto_nhds_unique (hT (G' i)) (tendsto_zero_of_norm_le_pow _ θ h0 hθ1 (fun n => ?_))
    exact norm_eval₂Hom_le_pow_of_mem_map_pow π hπ.1 I₀ θ h0 hb σ hσ (n + 1) _ ((hY n).1 i)
  have hnear : ∀ l, ‖yσ l - ρ (y₀ l)‖ < 1 := by
    intro l
    have h1 := (hvl l).2 0
    have h2 := norm_eval₂Hom_le_pow_of_mem_map_pow π hπ.1 I₀ θ h0 hb σ hσ 1 _ (by rw [pow_one]; exact (hY 0).2.1 l)
    have hsplit : yσ l - ρ (y₀ l) = (yσ l - ρ (Y 0 l)) + ρ (Y 0 l - y₀ l) := by
      rw [map_sub]; ring
    rw [hsplit]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt h1 (by rw [zero_add, pow_one]; exact hθ1)
    · exact lt_of_le_of_lt h2 (by rw [pow_one]; exact hθ1)
  obtain ⟨y, hy⟩ := hex ρ hρ
  have hyy : y = yσ := huniq ρ hρ y yσ (hsol ρ y hy.1) hy.2 hsolσ hnear
  rw [hfz ρ hρ y hy, hyy]
  exact hT z

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall
