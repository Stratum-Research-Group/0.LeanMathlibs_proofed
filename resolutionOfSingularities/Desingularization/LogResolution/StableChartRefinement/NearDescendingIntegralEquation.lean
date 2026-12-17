import Desingularization.LogResolution.StableChartRefinement.TowerLevelChartMaps
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v) {n e M M' D : ℕ}

theorem lastParameter_mem_and_ne_zero {ℓ : Fin n → ParametrizedPointMap k v F e} {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} {Ψe : ℕ → Finset K}
    (hD : 1 ≤ D) (hlev : ∀ l < D, IsTowerLevel F 𝒜 ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (maxValueBelow v ν l) (Ψe l)) :
    ν (D - 1) none ∈ 𝒜.R (j D) ∧ ν (D - 1) none ≠ 0 := by
  obtain ⟨-, h1, -, ⟨hm, -⟩, -⟩ := hlev (D - 1) (by omega)
  refine ⟨by rwa [show D - 1 + 1 = D by omega] at hm, fun h => ?_⟩
  rw [h, map_zero] at h1
  exact absurd h1 (not_lt.2 zero_le)

theorem exists_hasDescendingIntegralEquation_near (W : WordRelations k v F n e M M' D) (hD : 1 ≤ D) (hr0 : ∃ r : K, r ≠ 0 ∧ v r < 1)
    {i : 𝒜.ι} {Ψg : Finset K} {Ψ : ℕ → 𝒜.ι → Finset K} {jA : ℕ → 𝒜.ι} {νA : ℕ → Option (Fin n) → K}
    (hA : IsTower F 𝒜 W.ℓ Ψg Ψ i D jA νA) (s₀ : Fin e → F) (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint W.P₀ v.integer) s₀)
    (S₀ : Fin (M + M') → F) (hS₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint W.P₀ v.integer) S₀)
    (hLoD : ∀ r l d a, ((((W.Lo r l).coeff d).coeff a : v.integer) : K) ∈ 𝒜.R (jA D)) :
    ∀ (r : Fin W.nr) (x : K), x ∈ 𝒜.R i → ∀ (θb : ℝ≥0) (ϖb : K), W.θ * v x ≤ θb → θb < v ϖb → v ϖb ≤ 1 →
      ∃ ρb Sf, HasDescendingIntegralEquation 𝒜.gr (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P x -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P x) W.q (W.Lo r) ϖb ρb Sf := by
  intro r x hx θb ϖb hθb hθϖ hϖ1
  have hle : ∀ l < D, 𝒜.le (jA l) (jA (l+1)) := fun l hl => (hA.2 l hl).1.1
  have hlev : ∀ l < D, IsTowerLevel F 𝒜 W.ℓ (jA l) (jA (l+1)) (νA l) (chosenBelow νA l) (maxValueBelow v νA l) (Ψ l (jA l)) :=
    fun l hl => (hA.2 l hl).1
  have hrm : ∀ l < D, ∀ o, v (νA l o) ≤ maxValueBelow v νA D := fun l hl o => valuation_le_maxValueBelow (mem_chosenBelow_iff.2 ⟨l, hl, o, rfl⟩)
  obtain ⟨mm, hm⟩ := exists_chartMaps_of_isTowerLevel 𝒜 W.ℓ W.P₀ W.P₀_iso s₀ hs₀ hD jA hle νA _ hlev _ hrm
  obtain ⟨hμ, hμ0⟩ := lastParameter_mem_and_ne_zero 𝒜 hD hlev
  obtain ⟨Pt₁, U₁, hS₁⟩ := exists_chainState_evalWord 𝒜 W.ℓ W.P₀ W.P₀_iso hD jA hle νA _ hlev _ hrm mm hm S₀ hS₀ hμ (W.N₁ r)
    (D - (W.N₁ r).length) (by have := (W.N_len r).1; omega)
  obtain ⟨Pt₂, U₂, hS₂⟩ := exists_chainState_evalWord 𝒜 W.ℓ W.P₀ W.P₀_iso hD jA hle νA _ hlev _ hrm mm hm S₀ hS₀ hμ (W.N₂ r)
    (D - (W.N₂ r).length) (by have := (W.N_len r).2; omega)
  have hlift := fun l => exists_map_inclusion_eq (𝒜.R_le (jA D)) (W.Lo r l) (hLoD r l)
  choose LoA hLoA using hlift
  have hdegs := fun l => degree_bounds_of_map_inclusion (𝒜.R_le (jA D)) (LoA l) (by rw [hLoA l]; exact W.Lo_deg r l)
  have hxA : x ∈ 𝒜.R (jA 0) := by rw [hA.1]; exact hx
  exact hasDescendingIntegralEquation_of_chainState 𝒜 hS₁ hS₂ hμ0 W.P₀ W.P₀_iso W.z₀ W.gauss W.q_pos LoA (W.Lo r) hLoA
    (fun l => (hdegs l).1) (fun l d hd => (W.Lo_deg r l d hd).1) (fun l => (hdegs l).2) ⟨x, hxA⟩ θb ϖb hϖ1 hθϖ hr0
    (fun z' hz' => (W.near r z' hz' x).trans hθb)

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
