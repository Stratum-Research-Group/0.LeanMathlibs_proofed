import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.InducedPointMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LetterExtensionExistence
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators

theorem existsChartTowerInducingWords : ExistsChartTowerInducingWords.{u} := by
  intro k K _ _ _ v F _ _ _ _ _ 𝒜 n e M M' D W hL hden i tt θ' hθ' L Ψ hDL hΨ0
  classical
  have hE : ExistsLetterExtension.{u} := existsLetterExtension
  have hr0 := exists_ne_zero_valuation_lt_one_of_dense hden
  obtain ⟨s₀, hs₀⟩ := hL.2 W.P₀ W.P₀_iso e
  obtain ⟨S₀, hS₀⟩ := hL.2 W.P₀ W.P₀_iso (M + M')
  obtain ⟨ϖ, hϖ1, hϖ2⟩ := hden W.θ (min θ' 1) (lt_min hθ' W.θ_lt) (min_le_right _ _)
  have hϖθ' : v ϖ ≤ θ' := hϖ2.le.trans (min_le_left _ _)
  have hϖle : v ϖ ≤ 1 := hϖ2.le.trans (min_le_right _ _)
  set LoC : Finset K := Finset.univ.biUnion fun r : Fin W.nr => Finset.univ.biUnion fun l : Fin M' =>
    (W.Lo r l).support.biUnion fun d => ((W.Lo r l).coeff d).support.image fun a =>
      ((((W.Lo r l).coeff d).coeff a : v.integer) : K)
  set Ψg : Finset K := insert ϖ ((𝒜.X i).image (fun x => ϖ * x) ∪ LoC)
  have hΨg : ∀ ψ ∈ Ψg, v ψ ≤ 1 := by
    intro ψ hψ
    rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact hϖle
    rcases Finset.mem_union.1 hψ with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      rw [map_mul]; exact mul_le_one' hϖle (𝒜.R_le i (𝒜.X_mem i x hx).1)
    · simp only [LoC, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at h
      obtain ⟨r, l, d, -, a, -, rfl⟩ := h
      exact (((W.Lo r l).coeff d).coeff a).2
  have hLog : ∀ r l, ∀ d ∈ (W.Lo r l).support, ∀ a ∈ ((W.Lo r l).coeff d).support,
      ((((W.Lo r l).coeff d).coeff a : v.integer) : K) ∈ Ψg := by
    intro r l d hd a ha
    refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
    simp only [LoC, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨r, l, d, hd, a, ha, rfl⟩
  have hϖg : ϖ ∈ Ψg := Finset.mem_insert_self _ _
  have hϖxg : ∀ x ∈ 𝒜.X i, ϖ * x ∈ Ψg := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  obtain ⟨jA, νA, hA, -, -⟩ := exists_isPointedTower_add hE hL hden W.ℓ W.P₀ W.P₀_iso s₀ hs₀ Ψg hΨg Ψ hΨ0
    (isPointedTower_zero W.ℓ Ψg Ψ i) D
  rw [Nat.zero_add] at hA
  have hLoD : 1 ≤ D → ∀ r l d a, ((((W.Lo r l).coeff d).coeff a : v.integer) : K) ∈ 𝒜.R (jA D) :=
    fun hD r l => coeff_coeff_mem_of_mem_support _ fun d hd a ha => by
      have := ((hA.2 (D - 1) (by omega)).2 _ (hLog r l d hd a ha)).1
      rwa [show D - 1 + 1 = D by omega] at this
  have P1 : ∀ (r : Fin W.nr) (t : K), (1 ≤ D ∧ t ∈ tt ∧ t ∈ 𝒜.R i) → ∃ ρb Sf,
      IntegralEquationDescends (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P t -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P t) W.q (W.Lo r) ϖ ρb Sf := fun r t ht =>
    integralEquationDescends_approx_of_isPointedTower 𝒜 W ht.1 hr0 hA s₀ hs₀ S₀ hS₀ (hLoD ht.1) r t ht.2.2 W.θ ϖ
      (mul_le_of_le_one_right zero_le (𝒜.R_le i ht.2.2)) hϖ1 hϖle
  choose! ρ1 S1 hP1 using P1
  have P2 : ∀ (r : Fin W.nr) (x : K), (1 ≤ D ∧ x ∈ 𝒜.X i) → ∃ ρb Sf,
      IntegralEquationDescends (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P x -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P x) W.q (W.Lo r) (ϖ * x) ρb Sf := fun r x hx => by
    have hx0 : 0 < v x := by
      have := (𝒜.X_mem i x hx.2).2
      exact lt_of_le_of_ne zero_le (fun h => this ((map_eq_zero v).1 h.symm))
    exact integralEquationDescends_approx_of_isPointedTower 𝒜 W hx.1 hr0 hA s₀ hs₀ S₀ hS₀ (hLoD hx.1) r x (𝒜.X_mem i x hx.2).1 (W.θ * v x) (ϖ * x) le_rfl
      (by rw [map_mul]; exact mul_lt_mul_of_pos_right hϖ1 hx0)
      (by rw [map_mul]; exact mul_le_one' hϖle (𝒜.R_le i (𝒜.X_mem i x hx.2).1))
  choose! ρ2 S2 hP2 using P2
  set I1 := (Finset.univ ×ˢ tt).filter fun p : Fin W.nr × K => 1 ≤ D ∧ p.2 ∈ tt ∧ p.2 ∈ 𝒜.R i
  set I2 := (Finset.univ ×ˢ 𝒜.X i).filter fun p : Fin W.nr × K => 1 ≤ D ∧ p.2 ∈ 𝒜.X i
  set ρs := max (I1.sup fun p => ρ1 p.1 p.2) (I2.sup fun p => ρ2 p.1 p.2)
  have hρs : ρs < 1 := max_lt
    ((Finset.sup_lt_iff (by simp)).2 fun p hp => (hP1 p.1 p.2 (Finset.mem_filter.1 hp).2).1)
    ((Finset.sup_lt_iff (by simp)).2 fun p hp => (hP2 p.1 p.2 (Finset.mem_filter.1 hp).2).1)
  set r' := max (supValuation v νA D) ρs
  have hr'1 : r' < 1 := max_lt (isPointedTower_supValuation_lt_one hA) hρs
  set Ψ' : K → Finset K := fun τ => ((I1.biUnion fun p => S1 p.1 p.2 τ) ∪ (I2.biUnion fun p => S2 p.1 p.2 τ)).filter
    fun ψ => v ψ ≤ 1
  obtain ⟨jB, νB, hB, -, -, hτ, hSf⟩ := exists_isPointedTower_succ_valuation_gt hE hL hden W.ℓ W.P₀ W.P₀_iso s₀ hs₀ Ψg hΨg Ψ hΨ0 hA r' hr'1
    (le_max_left _ _) Ψ' (fun τ ψ hψ => (Finset.mem_filter.1 hψ).2)
  obtain ⟨jT, νT, hT, hjT, hνT⟩ := exists_isPointedTower_add hE hL hden W.ℓ W.P₀ W.P₀_iso s₀ hs₀ Ψg hΨg Ψ hΨ0 hB (L - (D + 1))
  rw [show D + 1 + (L - (D + 1)) = L by omega] at hT
  have hτT : r' < v (νT D none) := by rw [hνT D (by omega)]; exact hτ
  have hSfT : ∀ ψ ∈ Ψ' (νT D none), IsSeenByPoints F 𝒜 (jT (D+1)) ψ := by
    rw [hνT D (by omega), hjT (D+1) le_rfl]; exact hSf
  set j : ℕ → 𝒜.ι := fun l => jT (min l L)
  have hjl : ∀ l ≤ L, j l = jT l := fun l hl => by simp only [j, min_eq_left hl]
  have hj0 : j 0 = i := by rw [hjl 0 (Nat.zero_le _)]; exact hT.1
  have hle : ∀ l, 𝒜.le (j l) (j (l+1)) := by
    intro l
    by_cases hl : l < L
    · rw [hjl l hl.le, hjl (l+1) hl]; exact (hT.2 l hl).1.1
    · have e1 : j l = j (l+1) := by
        simp only [j, min_eq_right (not_lt.1 hl), min_eq_right (by omega : L ≤ l + 1)]
      rw [e1]; exact 𝒜.le_refl _
  have hlev : ∀ l < L, IsPointedTowerLevel F 𝒜 W.ℓ (j l) (j (l+1)) (νT l) (chosenBelow νT l) (supValuation v νT l) (Ψ l (j l)) := by
    intro l hl; rw [hjl l hl.le, hjl (l+1) hl]; exact (hT.2 l hl).1
  have hg : ∀ l < L, ∀ ψ ∈ Ψg, IsSeenByPoints F 𝒜 (j (l+1)) ψ := by
    intro l hl; rw [hjl (l+1) hl]; exact (hT.2 l hl).2
  have hjD1 : j (D+1) = jT (D+1) := hjl (D+1) hDL
  have hτ1 : v (νT D none) ≤ 1 := (hT.2 D (by omega)).1.2.2.1.le
  have hpk1 : 1 ≤ D → ∀ (r : Fin W.nr), ∀ t ∈ tt, t ∈ 𝒜.R i → ∃ ρb Sf,
      IntegralEquationDescends (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P t -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P t) W.q (W.Lo r) ϖ ρb Sf ∧
      ρb < v (νT D none) ∧ ∀ ψ ∈ Sf (νT D none), IsSeenByPoints F 𝒜 (j (D+1)) ψ := by
    intro hD r t ht htR
    have hmem : (r, t) ∈ I1 := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, ht⟩, hD, ht, htR⟩
    have hpk := hP1 r t ⟨hD, ht, htR⟩
    have hlt : ρ1 r t < v (νT D none) := lt_of_le_of_lt ((Finset.le_sup (f := fun p => ρ1 p.1 p.2) hmem).trans
      ((le_max_left _ _).trans (le_max_right _ _))) hτT
    refine ⟨ρ1 r t, S1 r t, hpk, hlt, fun ψ hψ => ?_⟩
    obtain ⟨-, N, c, -, hdesc⟩ := hpk
    rw [hjD1]
    exact hSfT ψ (Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨(r, t), hmem, hψ⟩),
      (hdesc (νT D none) hlt hτ1).1 ψ hψ⟩)
  have hpk2 : 1 ≤ D → ∀ (r : Fin W.nr), ∀ x ∈ 𝒜.X i, ∃ ρb Sf,
      IntegralEquationDescends (fun P Z => evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₁ r) Z P x -
        evalWord (fun i s Q => (W.ℓ i).act Q s) (W.N₂ r) Z P x) W.q (W.Lo r) (ϖ * x) ρb Sf ∧
      ρb < v (νT D none) ∧ ∀ ψ ∈ Sf (νT D none), IsSeenByPoints F 𝒜 (j (D+1)) ψ := by
    intro hD r x hx
    have hmem : (r, x) ∈ I2 := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hx⟩, hD, hx⟩
    have hpk := hP2 r x ⟨hD, hx⟩
    have hlt : ρ2 r x < v (νT D none) := lt_of_le_of_lt ((Finset.le_sup (f := fun p => ρ2 p.1 p.2) hmem).trans
      ((le_max_right _ _).trans (le_max_right _ _))) hτT
    refine ⟨ρ2 r x, S2 r x, hpk, hlt, fun ψ hψ => ?_⟩
    obtain ⟨-, N, c, -, hdesc⟩ := hpk
    rw [hjD1]
    exact hSfT ψ (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(r, x), hmem, hψ⟩),
      (hdesc (νT D none) hlt hτ1).1 ψ hψ⟩)
  obtain ⟨ρ, m, hρ, hInd, hΨc, hEc, hNc⟩ := exists_inducedPointMap_of_pointedTowerLevels 𝒜 W i tt θ' L Ψ hDL s₀ hs₀ S₀ hS₀ ϖ hϖθ' j νT Ψg hj0 hle
    hlev hg hLog hϖg hϖxg hpk1 hpk2
  exact ⟨j, ρ, m, hj0, hρ, hle, hInd, hΨc, hEc, hNc⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
