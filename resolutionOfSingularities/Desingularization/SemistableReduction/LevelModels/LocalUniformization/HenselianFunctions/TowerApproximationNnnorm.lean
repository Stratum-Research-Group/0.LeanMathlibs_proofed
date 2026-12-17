import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerApproximationNorm
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ValuationAtlas k K v) {n e M M' D : ℕ}
variable {W : WordRelationSystem k v F n e M M' D} {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} {Ψe : ℕ → Finset K}
  {rm : ℝ≥0} {mm : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F)}

theorem towerProperties_nnnorm_approx_sub_le (hT : TowerProperties 𝒜 W j ν Ψe rm mm) (S₀ : Fin (M + M') → F)
    (hS₀ : IsGaussPoint (restrictPoint W.P₀ v.integer) S₀) (r : Fin W.nr)
    (LoD : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R (j D))))
    (hLoD : ∀ l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le (j D)))) (LoD l) = W.Lo r l)
    (x : K) (hx : x ∈ 𝒜.R (j 0)) (ϖb : K) (hϖb : IsSeenByPoints F 𝒜 (j (D+1)) ϖb) (ρb : ℝ≥0) (Sf : K → Finset K)
    (hIntegralEquationDescends : IntegralEquationDescends (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P x -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P x) W.q (W.Lo r) ϖb ρb Sf)
    (hτ : ρb < v (ν D none)) (hSf : ∀ ψ ∈ Sf (ν D none), IsSeenByPoints F 𝒜 (j (D+1)) ψ)
    (ρ : ℝ≥0) (hρ : ρ * rm ≤ 1) (h : 𝒜.R (j 0) ≤ 𝒜.R (j (D+1))) (π : 𝒜.R (j (D+1)) →+* F)
    (hπ : π ∈ 𝒜.centredPoints F (j (D+1))) (z : Fin M → F) (z' : Fin M' → F) (hz : ∀ a, ‖z a‖₊ ≤ ρ)
    (hz' : ∀ a, ‖z' a‖₊ ≤ ρ)
    (hrel : ∀ l, z' l ^ W.q + eval₂ (evalPoint π z) z'
      (MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.le_R _ _ (hT.hle D (by omega))))) (LoD l)) = 0) :
    ‖evalWord mm (W.N₂ r) (Fin.append z z') (π.comp (Subring.inclusion h)) ⟨x, hx⟩ -
      evalWord mm (W.N₁ r) (Fin.append z z') (π.comp (Subring.inclusion h)) ⟨x, hx⟩‖₊ ≤ v ϖb := by
  obtain ⟨hμ, jc₁, Y₁, Pt₁, U₁, hS₁⟩ := towerProperties_exists_chainState 𝒜 hT S₀ hS₀ (W.N₁ r) (W.N_len r).1
  obtain ⟨hμ', jc₂, Y₂, Pt₂, U₂, hS₂⟩ := towerProperties_exists_chainState 𝒜 hT S₀ hS₀ (W.N₂ r) (W.N_len r).2
  obtain ⟨hμ0, hμn, hμρ⟩ := towerProperties_last_ne_zero_and_nnnorm_eq 𝒜 hT hμ
  obtain ⟨-, h1, h2, hνS, hxtop, -, -⟩ := hT.hlev D (by omega)
  have hν0 : ν D none ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact absurd h1 (not_lt.2 zero_le)
  have hμ5 : IsSeenByPoints F 𝒜 (j (D+1)) (ν (D - 1) none / ν D none) :=
    hxtop _ (mem_chosenBelow_iff.2 ⟨D - 1, by have := hT.hD; omega, none, rfl⟩)
  obtain ⟨-, N, c, hMonicEquation, hdesc⟩ := hIntegralEquationDescends
  obtain ⟨-, hR⟩ := hdesc (ν D none) hτ h2.le
  obtain ⟨f', hf'0, hf'e⟩ := hR (𝒜.R (j (D+1))) (𝒜.R_le _) (fun ψ hψ => (hSf ψ hψ).1)
  have hD5 : 𝒜.R (j D) ≤ 𝒜.R (j (D+1)) := 𝒜.le_R _ _ (hT.hle D (by omega))
  set Lo5 := fun l => MvPolynomial.map (MvPolynomial.map (Subring.inclusion hD5)) (LoD l)
  have hLo5 : ∀ l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le (j (D+1))))) (Lo5 l) = W.Lo r l :=
    fun l => by simp only [Lo5]; rw [map_map_inclusion_trans]; exact hLoD l
  have hdegs := fun l => degree_bounds_of_map_inclusion (𝒜.R_le (j (D+1))) (Lo5 l) (by rw [hLo5 l]; exact W.Lo_deg r l)
  have hρν : ρ * v (ν D none) ≤ 1 := (mul_le_mul_of_nonneg_left (hT.hrm D (by omega) none) ρ.2).trans hρ
  have key := chainState_nnnorm_sub_le_of_monic_equation 𝒜 hS₁ hS₂ hμn hμρ W.P₀ W.P₀_iso W.z₀ W.gauss W.q_pos (W.Lo r)
    (fun l d hd => (W.Lo_deg r l d hd).1) ⟨x, hx⟩ N c hMonicEquation (hT.hle D (by omega)) hνS hν0 hμ5 ϖb hϖb f' hf'0 hf'e
    Lo5 hLo5 (fun l => (hdegs l).1) (fun l => (hdegs l).2) ρ hρ hρν π hπ z z' hz hz' hrel h
  rw [← nnnorm_neg, neg_sub]
  exact key

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
