import Desingularization.LogResolution.StableChartRefinement.MonicEquationOfRelations
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

theorem append_const_mul {F : Type u} [Mul F] {M M' : ℕ} (c : F) (s : Fin M → F) (s' : Fin M' → F) :
    Fin.append (fun i => c * s i) (fun i => c * s' i) = fun l => c * Fin.append s s' l := by
  funext l
  refine Fin.addCases (fun j => ?_) (fun j => ?_) l <;> simp only [Fin.append_left, Fin.append_right]

theorem nnnorm_append_le {F : Type u} [NormedField F] {M M' : ℕ} (s : Fin M → F) (s' : Fin M' → F) (c : ℝ≥0)
    (hs : ∀ l, ‖s l‖₊ ≤ c) (hs' : ∀ l, ‖s' l‖₊ ≤ c) : ∀ l, ‖Fin.append s s' l‖₊ ≤ c := fun l =>
  Fin.addCases (fun j => by rw [Fin.append_left]; exact hs j)
    (fun j => by rw [Fin.append_right]; exact hs' j) l

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v)

theorem isSeenByPoints_pow {j : 𝒜.ι} {ψ : K} (h : IsSeenByPoints F 𝒜 j ψ) (n : ℕ) : IsSeenByPoints F 𝒜 j (ψ ^ n) := by
  obtain ⟨hψ, hn⟩ := h
  refine ⟨pow_mem hψ n, fun π hπ => ?_⟩
  have e : (⟨ψ ^ n, pow_mem hψ n⟩ : 𝒜.R j) = ⟨ψ, hψ⟩ ^ n := rfl
  rw [e, map_pow, nnnorm_pow, hn π hπ, map_pow]

theorem exists_solution_of_homogenize_relation {R : Subring K} {M M' : ℕ} (μ : R) {q : ℕ}
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (hd : ∀ l, ∀ d ∈ (Lo l).support, ∀ a ∈ ((Lo l).coeff d).support, a.degree + d.degree ≤ q)
    (π' : R →+* F) (hμπ : π' μ ≠ 0) (s : Fin M → F) (σ' : Fin M' → F)
    (hrel : ∀ l, eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' fun i => π' μ * s i) σ' (X l ^ q + homogenize μ q (Lo l)) = 0) :
    ∃ s' : Fin M' → F, σ' = (fun i => π' μ * s' i) ∧ ∀ l, s' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint π' s) s' (Lo l) = 0 := by
  refine ⟨fun i => σ' i / π' μ, funext fun i => (mul_div_cancel₀ _ hμπ).symm, fun l => ?_⟩
  have h := hrel l
  have e1 : σ' = fun i => π' μ * (σ' i / π' μ) := funext fun i => (mul_div_cancel₀ _ hμπ).symm
  rw [e1, eval₂Hom_homogenize_relation_scaled _ q Lo hd] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hμπ)

theorem eval_homogenize_relation_eq_zero_of_solution {R : Subring K} {M M' : ℕ} (μ : R) {q : ℕ}
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (hd : ∀ l, ∀ d ∈ (Lo l).support, ∀ a ∈ ((Lo l).coeff d).support, a.degree + d.degree ≤ q)
    (π' : R →+* F) (s : Fin M → F) (s' : Fin M' → F) (h : ∀ l, s' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint π' s) s' (Lo l) = 0) :
    ∀ l, eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' fun i => π' μ * s i) (fun i => π' μ * s' i) (X l ^ q + homogenize μ q (Lo l)) = 0 :=
  fun l => by rw [eval₂Hom_homogenize_relation_scaled _ q Lo hd, h l, mul_zero]

theorem apply_ne_zero_of_isIsometricPoint {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {μ : K} (hμ0 : μ ≠ 0) : P μ ≠ 0 := fun h => hμ0 (by
  have e := hP μ
  rw [h, nnnorm_zero] at e
  exact (map_eq_zero v).1 e.symm)

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
