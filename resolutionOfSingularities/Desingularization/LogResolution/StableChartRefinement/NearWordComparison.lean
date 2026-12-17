import Desingularization.LogResolution.StableChartRefinement.ExtensionTower
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v) {n e M M' D : ℕ}
variable {W : WordRelations k v F n e M M' D} {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} {Ψe : ℕ → Finset K}
  {rm : ℝ≥0} {mm : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F)}

theorem norm_evalWord_nearRight_sub_nearLeft_lt_one (hT : IsExtensionTower 𝒜 W j ν Ψe rm mm) (S₀ : Fin (M + M') → F)
    (hS₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint W.P₀ v.integer) S₀) (r : Fin W.nr)
    (LoD : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R (j D))))
    (hLoD : ∀ l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le (j D)))) (LoD l) = W.Lo r l)
    (ρ : ℝ≥0) (hρ : ρ * rm ≤ 1) (h : 𝒜.R (j 0) ≤ 𝒜.R (j (D+1))) (π : 𝒜.R (j (D+1)) →+* F)
    (hπ : π ∈ 𝒜.centredPoints F (j (D+1))) (z : Fin M → F) (z' : Fin M' → F) (hz : ∀ a, ‖z a‖₊ ≤ ρ)
    (hz' : ∀ a, ‖z' a‖₊ ≤ ρ)
    (hrel : ∀ l, z' l ^ W.q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint π z) z'
      (MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.le_R _ _ (hT.hle D (by omega))))) (LoD l)) = 0)
    (f : 𝒜.R (j 0)) :
    ‖evalWord mm (W.N₂ r) (Fin.append z z') (π.comp (Subring.inclusion h)) f -
      evalWord mm (W.N₁ r) (Fin.append z z') (π.comp (Subring.inclusion h)) f‖ < 1 := by
  obtain ⟨hμ, jc₁, Y₁, Pt₁, U₁, hS₁⟩ := exists_chainState 𝒜 hT S₀ hS₀ (W.N₁ r) (W.N_len r).1
  obtain ⟨hμ', jc₂, Y₂, Pt₂, U₂, hS₂⟩ := exists_chainState 𝒜 hT S₀ hS₀ (W.N₂ r) (W.N_len r).2
  obtain ⟨hμ0, hμn, hμρ⟩ := lastParameter_ne_zero_and_nnnorm_eq_valuation 𝒜 hT hμ
  have hdegs := fun l => degree_bounds_of_map_inclusion (𝒜.R_le (j D)) (LoD l) (by rw [hLoD l]; exact W.Lo_deg r l)
  have hπD := PointExtension.comp_inclusion_mem_centredPoints 𝒜 (hT.hle D (by omega)) hπ
  have hrelD : ∀ l, z' l ^ W.q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (π.comp (Subring.inclusion (𝒜.le_R _ _ (hT.hle D (by omega))))) z) z'
      (LoD l) = 0 := fun l => by rw [← eval₂_map_inclusion]; exact hrel l
  have hfv : v (f : K) ≤ 1 := 𝒜.R_le _ f.2
  have key := norm_append_sub_lt_one_of_relation 𝒜 hS₁ hS₂ hμ0 hμn hμρ W.P₀ W.P₀_iso W.z₀ W.gauss.1 W.q_pos LoD
    (fun l => (hdegs l).1) (fun l => (hdegs l).2) f (fun z'' hz'' _ => by
      have h1 := W.near r z'' (fun l => by rw [← hLoD l, eval₂_restrictPoint_map_inclusion]; exact hz'' l) f
      have h2 : W.θ * v (f : K) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right zero_le hfv) W.θ_lt
      have h3 := lt_of_le_of_lt h1 h2
      exact_mod_cast h3) ρ hρ _ hπD z z' hz hz' hrelD hS₁.h0t
  rw [norm_sub_rev]
  exact key

theorem exists_lt_one_norm_evalWord_near_sub_le (hT : IsExtensionTower 𝒜 W j ν Ψe rm mm) (S₀ : Fin (M + M') → F)
    (hS₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint W.P₀ v.integer) S₀) (r : Fin W.nr)
    (LoD : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R (j D))))
    (hLoD : ∀ l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le (j D)))) (LoD l) = W.Lo r l)
    (ρ : ℝ≥0) (hρ : ρ * rm ≤ 1) (h : 𝒜.R (j 0) ≤ 𝒜.R (j (D+1))) (π : 𝒜.R (j (D+1)) →+* F)
    (hπ : π ∈ 𝒜.centredPoints F (j (D+1))) (z : Fin M → F) (z' : Fin M' → F) (hz : ∀ a, ‖z a‖₊ ≤ ρ)
    (hz' : ∀ a, ‖z' a‖₊ ≤ ρ)
    (hrel : ∀ l, z' l ^ W.q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint π z) z'
      (MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.le_R _ _ (hT.hle D (by omega))))) (LoD l)) = 0) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖evalWord mm (W.N₂ r) (Fin.append z z') (π.comp (Subring.inclusion h)) f -
      evalWord mm (W.N₁ r) (Fin.append z z') (π.comp (Subring.inclusion h)) f‖ ≤ θ := by
  obtain ⟨hμ, jc₁, Y₁, Pt₁, U₁, hS₁⟩ := exists_chainState 𝒜 hT S₀ hS₀ (W.N₁ r) (W.N_len r).1
  obtain ⟨hμ', jc₂, Y₂, Pt₂, U₂, hS₂⟩ := exists_chainState 𝒜 hT S₀ hS₀ (W.N₂ r) (W.N_len r).2
  obtain ⟨-, hμn, hμρ⟩ := lastParameter_ne_zero_and_nnnorm_eq_valuation 𝒜 hT hμ
  exact exists_uniform_norm_sub_le_lt_one 𝒜 hS₁ hS₂ hμn hμρ ρ hρ _ (PointExtension.comp_inclusion_mem_centredPoints 𝒜 (hT.hle D (by omega)) hπ) _
    (nnnorm_append_le z z' ρ hz hz') hS₁.h0t (norm_evalWord_nearRight_sub_nearLeft_lt_one 𝒜 hT S₀ hS₀ r LoD hLoD ρ hρ h π hπ z z' hz hz' hrel)
end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
