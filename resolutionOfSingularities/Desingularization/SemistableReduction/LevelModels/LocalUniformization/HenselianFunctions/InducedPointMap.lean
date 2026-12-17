import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CloseInChart
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ValuationAtlas k K v) {n e M M' D : ℕ}

open Classical in
theorem exists_inducedPointMap_of_pointedTowerLevels (W : WordRelationSystem k v F n e M M' D) (i : 𝒜.ι) (tt : Finset K) (θ' : ℝ≥0) (L : ℕ)
    (Ψ : ℕ → 𝒜.ι → Finset K) (hDL : D + 1 ≤ L) (s₀ : Fin e → F) (hs₀ : IsGaussPoint (restrictPoint W.P₀ v.integer) s₀)
    (S₀ : Fin (M + M') → F) (hS₀ : IsGaussPoint (restrictPoint W.P₀ v.integer) S₀) (ϖ : K) (hϖθ' : v ϖ ≤ θ')
    (j : ℕ → 𝒜.ι) (ν : ℕ → Option (Fin n) → K) (Ψg : Finset K)
    (hj0 : j 0 = i) (hle : ∀ l, 𝒜.le (j l) (j (l+1)))
    (hlev : ∀ l < L, IsPointedTowerLevel F 𝒜 W.ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (supValuation v ν l) (Ψ l (j l)))
    (hg : ∀ l < L, ∀ ψ ∈ Ψg, IsSeenByPoints F 𝒜 (j (l+1)) ψ)
    (hLog : ∀ r l, ∀ d ∈ (W.Lo r l).support, ∀ a ∈ ((W.Lo r l).coeff d).support,
      ((((W.Lo r l).coeff d).coeff a : v.integer) : K) ∈ Ψg)
    (hϖg : ϖ ∈ Ψg) (hϖxg : ∀ x ∈ 𝒜.X i, ϖ * x ∈ Ψg)
    (hpk1 : 1 ≤ D → ∀ (r : Fin W.nr), ∀ t ∈ tt, t ∈ 𝒜.R i → ∃ ρb Sf,
      IntegralEquationDescends (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P t -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P t) W.q (W.Lo r) ϖ ρb Sf ∧
      ρb < v (ν D none) ∧ ∀ ψ ∈ Sf (ν D none), IsSeenByPoints F 𝒜 (j (D+1)) ψ)
    (hpk2 : 1 ≤ D → ∀ (r : Fin W.nr), ∀ x ∈ 𝒜.X i, ∃ ρb Sf,
      IntegralEquationDescends (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P x -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P x) W.q (W.Lo r) (ϖ * x) ρb Sf ∧
      ρb < v (ν D none) ∧ ∀ ψ ∈ Sf (ν D none), IsSeenByPoints F 𝒜 (j (D+1)) ψ) :
    ∃ (ρ : ℝ≥0) (m : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F)),
      1 < ρ ∧ (∀ a, IsInducedPointMap 𝒜 (W.ℓ a) L j ρ (m a)) ∧
      (∀ l < L, ∀ ψ ∈ Ψ l (j l), (v ψ ≤ 1 → ψ ∈ 𝒜.R (j (l+1))) ∧
        (v ψ < 1 → ∃ ϖ : k, v (algebraMap k K ϖ) < 1 ∧ ∃ g ∈ 𝒜.R (j (l+1)), ψ = algebraMap k K ϖ * g) ∧
        ∃ γ : k, γ ≠ 0 ∧ ∃ u ∈ 𝒜.R (j (l+1)), v u = 1 ∧ ∃ a : K → ℤ,
          ψ = algebraMap k K γ * u * ∏ y ∈ 𝒜.X (j (l+1)), y ^ a y) ∧
      (∀ r, ∀ Q ∈ 𝒜.extendablePoints F (j 0) (j D), ∀ z, (∀ a, ‖z a‖₊ ≤ ρ) → evalWord m (W.E₁ r) z Q = evalWord m (W.E₂ r) z Q) ∧
      ∃ Lo' : Fin W.nr → Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R (j (D+1)))),
        (∀ r l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le (j (D+1))))) (Lo' r l) = W.Lo r l) ∧
        ∀ (h : 𝒜.R (j 0) ≤ 𝒜.R (j (D+1))), ∀ π ∈ 𝒜.centredPoints F (j (D+1)), ∀ r z z', (∀ a, ‖z a‖₊ ≤ ρ) →
          (∀ a, ‖z' a‖₊ ≤ ρ) → (∀ l, z' l ^ W.q + eval₂ (evalPoint π z) z' (Lo' r l) = 0) →
          IsCloseInChart 𝒜 (j 0) (tt.subtype _) θ' (evalWord m (W.N₁ r) (Fin.append z z') (π.comp (Subring.inclusion h)))
            (evalWord m (W.N₂ r) (Fin.append z z') (π.comp (Subring.inclusion h))) := by
  classical
  have hL1 : 1 ≤ L := by omega
  set rm := supValuation v ν L
  have hrm : ∀ l < L, ∀ o, v (ν l o) ≤ rm := fun l hl o => valuation_le_supValuation_of_mem_chosenBelow (mem_chosenBelow_iff.2 ⟨l, hl, o, rfl⟩)
  have hrm1 : rm < 1 := (Finset.sup_lt_iff (by simp)).2 fun x hx => by
    obtain ⟨l', hl', o, rfl⟩ := mem_chosenBelow_iff.1 hx
    obtain ⟨-, h1, h2, -, -, h3, -⟩ := hlev l' hl'
    cases o with
    | none => exact h2
    | some a => exact (h3 a).2.1.trans h2
  have hrm0 : 0 < rm := by
    obtain ⟨-, h1, -⟩ := hlev 0 hL1
    exact lt_of_le_of_lt zero_le (lt_of_lt_of_le h1 (hrm 0 hL1 none))
  set ρ : ℝ≥0 := rm⁻¹
  have hρ1 : 1 < ρ := one_lt_inv₀ hrm0 |>.2 hrm1
  have hρrm : ρ * rm ≤ 1 := by rw [inv_mul_cancel₀ hrm0.ne']
  obtain ⟨mm, hm⟩ := exists_letterAction_comp_eq_of_isPointedTowerLevel 𝒜 W.ℓ W.P₀ W.P₀_iso s₀ hs₀ hL1 j (fun l _ => hle l) ν _ hlev rm hrm
  refine ⟨ρ, mm, hρ1, fun a l hl => ?_, fun l hl ψ hψ => (hlev l hl).2.2.2.2.2.2 ψ hψ, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, hlet, -⟩ := hlev l hl
    obtain ⟨-, -, ⟨hν, hνn, T, hT⟩, -⟩ := hlet a
    exact ⟨⟨_, hν⟩, T, hT, (mul_le_mul_of_nonneg_left (hrm l hl _) ρ.2).trans hρrm, hνn,
      fun h h' π hπ s hs => hm a l hl hν T hT ρ hρrm h h' π hπ s hs⟩
  · intro r Q hQ z hz
    rcases Nat.eq_zero_or_pos D with hD0 | hD1
    · subst hD0
      have h1 : W.E₁ r = [] := List.eq_nil_of_length_eq_zero (by have := (W.E_len r).1; omega)
      have h2 : W.E₂ r = [] := List.eq_nil_of_length_eq_zero (by have := (W.E_len r).2; omega)
      rw [h1, h2]
    · have hFT : TowerProperties 𝒜 W j ν (fun l => Ψ l (j l)) rm mm :=
        ⟨hD1, fun l _ => hle l, fun l hl => hlev l (by omega), fun l hl => hrm l (by omega),
          fun a l hl => hm a l (by omega)⟩
      exact towerProperties_evalWord_exactLeft_eq_exactRight 𝒜 hFT r ρ hρrm Q hQ z hz
  · rcases Nat.eq_zero_or_pos D with hD0 | hD1
    · subst hD0
      have hlift := fun r l => exists_map_inclusion_eq_of_coeff_mem (𝒜.R_le (j (0 + 1))) (W.Lo r l)
        (coeff_coeff_mem_of_mem_support _ fun d hd a ha => (hg 0 hL1 _ (hLog r l d hd a ha)).1)
      choose Lo' hLo' using hlift
      refine ⟨Lo', hLo', fun h π hπ r z z' hz hz' hrel => ?_⟩
      have h1 : W.N₁ r = [] := List.eq_nil_of_length_eq_zero (by have := (W.N_len r).1; omega)
      have h2 : W.N₂ r = [] := List.eq_nil_of_length_eq_zero (by have := (W.N_len r).2; omega)
      rw [h1, h2]
      exact isCloseInChart_self 𝒜 _ _ _ _
    · have hFT : TowerProperties 𝒜 W j ν (fun l => Ψ l (j l)) rm mm :=
        ⟨hD1, fun l _ => hle l, fun l hl => hlev l (by omega), fun l hl => hrm l (by omega),
          fun a l hl => hm a l (by omega)⟩
      have hgD : ∀ ψ ∈ Ψg, IsSeenByPoints F 𝒜 (j D) ψ := by
        have := hg (D - 1) (by omega); rwa [show D - 1 + 1 = D by omega] at this
      have hlift := fun r l => exists_map_inclusion_eq_of_coeff_mem (𝒜.R_le (j D)) (W.Lo r l)
        (coeff_coeff_mem_of_mem_support _ fun d hd a ha => (hgD _ (hLog r l d hd a ha)).1)
      choose LoD hLoD using hlift
      have hD5 : 𝒜.R (j D) ≤ 𝒜.R (j (D+1)) := 𝒜.le_R _ _ (hle D)
      refine ⟨fun r l => MvPolynomial.map (MvPolynomial.map (Subring.inclusion hD5)) (LoD r l),
        fun r l => by rw [map_map_inclusion_trans]; exact hLoD r l, fun h π hπ r z z' hz hz' hrel =>
        ⟨fun f => towerProperties_norm_approx_sub_lt_one 𝒜 hFT S₀ hS₀ r (LoD r) (hLoD r) ρ hρrm h π hπ z z' hz hz' hrel f,
          fun t ht => ?_, fun x hx => ?_⟩⟩
      · rw [Finset.mem_subtype] at ht
        have htR : (t : K) ∈ 𝒜.R i := hj0 ▸ t.2
        obtain ⟨ρb, Sf, hpack, hτ, hSf⟩ := hpk1 hD1 r t ht htR
        have hϖS : IsSeenByPoints F 𝒜 (j (D+1)) ϖ := hg D (by omega) ϖ hϖg
        exact (towerProperties_nnnorm_approx_sub_le 𝒜 hFT S₀ hS₀ r (LoD r) (hLoD r) t t.2 ϖ hϖS ρb Sf hpack hτ hSf ρ hρrm h π hπ
          z z' hz hz' hrel).trans hϖθ'
      · have hxi : x ∈ 𝒜.X i := hj0 ▸ hx
        obtain ⟨ρb, Sf, hpack, hτ, hSf⟩ := hpk2 hD1 r x hxi
        have hϖS : IsSeenByPoints F 𝒜 (j (D+1)) (ϖ * x) := hg D (by omega) _ (hϖxg x hxi)
        have := towerProperties_nnnorm_approx_sub_le 𝒜 hFT S₀ hS₀ r (LoD r) (hLoD r) x (𝒜.X_mem (j 0) x hx).1 (ϖ * x) hϖS ρb Sf hpack
          hτ hSf ρ hρrm h π hπ z z' hz hz' hrel
        calc _ ≤ v (ϖ * x) := this
          _ = v ϖ * v x := map_mul _ _ _
          _ ≤ θ' * v x := mul_le_mul_of_nonneg_right hϖθ' zero_le

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
