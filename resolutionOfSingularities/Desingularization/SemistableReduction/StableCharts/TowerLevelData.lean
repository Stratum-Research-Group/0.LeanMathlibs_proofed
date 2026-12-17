import Desingularization.SemistableReduction.StableCharts.MonicRelationOfPivotedTower
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
open Desingularization.HenselianFunctions.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : Atlas k K v) {n e M M' D : ℕ}

structure TowerLevelSpec (W : ActionWordRelationData k v F n e M M' D) (j : ℕ → 𝒜.ι) (ν : ℕ → Option (Fin n) → K)
    (Ψe : ℕ → Finset K) (rm : ℝ≥0) (mm : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F)) : Prop where
  hD : 1 ≤ D
  hle : ∀ l < D + 1, 𝒜.le (j l) (j (l+1))
  hlev : ∀ l < D + 1, IsPivotedTowerLevel F 𝒜 W.ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (maxValuationBelow v ν l) (Ψe l)
  hrm : ∀ l < D + 1, ∀ o, v (ν l o) ≤ rm
  hm : ∀ a : Fin n, ∀ l < D + 1, ∀ (hν : ν l (some a) ∈ 𝒜.R (j (l+1)))
      (T : (MvPolynomial (Fin e) (𝒜.R (j (l+1))) →+* F) → (𝒜.R (j l) →+* F)),
      IsActionExtension 𝒜 (W.ℓ a) (j l) (j (l+1)) ⟨_, hν⟩ T → ∀ ρ : ℝ≥0, ρ * rm ≤ 1 →
      ∀ (h : 𝒜.R (j 0) ≤ 𝒜.R (j (l+1))) (h' : 𝒜.R (j 0) ≤ 𝒜.R (j l)), ∀ π ∈ 𝒜.centredPoints F (j (l+1)),
      ∀ s' : Fin e → F, (∀ b, ‖s' b‖₊ ≤ ρ) →
        mm a s' (π.comp (Subring.inclusion h)) = (T (Desingularization.HenselianFunctions.evalPoint π fun b => π ⟨_, hν⟩ * s' b)).comp (Subring.inclusion h')

variable {W : ActionWordRelationData k v F n e M M' D} {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} {Ψe : ℕ → Finset K}
  {rm : ℝ≥0} {mm : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F)}

theorem exists_letterChainState_of_pivotedTower (hT : TowerLevelSpec 𝒜 W j ν Ψe rm mm) {m : ℕ} (S₀ : Fin m → F) (hS₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint W.P₀ v.integer) S₀)
    (w : ActionWord n e m) (hw : w.length ≤ D) :
    ∃ (hμ : ν (D - 1) none ∈ 𝒜.R (j D)) (jc : 𝒜.ι) (Y : Finset K) (Pt : _) (U : _),
      LetterChainState (F := F) 𝒜 (j 0) (j D) m (ν (D - 1) none) hμ rm Y jc Pt
        (fun P z => evalWord (fun i s Q => (W.ℓ i).act Q s) w z P) U (fun z Q => evalWord mm w z Q) := by
  have hle : ∀ l < D, 𝒜.le (j l) (j (l+1)) := fun l hl => hT.hle l (by omega)
  have hlev : ∀ l < D, IsPivotedTowerLevel F 𝒜 W.ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (maxValuationBelow v ν l) (Ψe l) :=
    fun l hl => hT.hlev l (by omega)
  obtain ⟨hμ, -⟩ := pivot_mem_chartRing_and_ne_zero_of_isPivotedTowerLevel 𝒜 hT.hD hlev
  obtain ⟨Pt, U, hS⟩ := exists_letterChainState_evalWord 𝒜 W.ℓ W.P₀ W.P₀_iso hT.hD j hle ν Ψe hlev rm (fun l hl o => hT.hrm l (by omega) o)
    mm (fun a l hl => hT.hm a l (by omega)) S₀ hS₀ hμ w (D - w.length) (by omega)
  exact ⟨hμ, _, _, Pt, U, hS⟩

theorem pivot_ne_zero_and_nnnorm_eq_valuation (hT : TowerLevelSpec 𝒜 W j ν Ψe rm mm) (hμ : ν (D - 1) none ∈ 𝒜.R (j D)) :
    ν (D - 1) none ≠ 0 ∧ (∀ π ∈ 𝒜.centredPoints F (j D), ‖π ⟨_, hμ⟩‖₊ = v (ν (D - 1) none)) ∧ v (ν (D - 1) none) ≤ rm := by
  obtain ⟨-, h1, -, hS, -⟩ := hT.hlev (D - 1) (by have := hT.hD; omega)
  have hS' : NormSeenInChart F 𝒜 (j D) (ν (D - 1) none) := (show D - 1 + 1 = D by have := hT.hD; omega) ▸ hS
  refine ⟨fun h => ?_, fun π hπ => hS'.2 π hπ, hT.hrm _ (by have := hT.hD; omega) none⟩
  rw [h, map_zero] at h1
  exact absurd h1 (not_lt.2 zero_le)

theorem evalWord_exactRelation_eq_on_extendablePoints (hT : TowerLevelSpec 𝒜 W j ν Ψe rm mm) (r : Fin W.ne) (ρ : ℝ≥0) (hρ : ρ * rm ≤ 1) :
    ∀ Q ∈ 𝒜.extendablePoints F (j 0) (j D), ∀ z : Fin M → F, (∀ a, ‖z a‖₊ ≤ ρ) →
      evalWord mm (W.E₁ r) z Q = evalWord mm (W.E₂ r) z Q := by
  rintro _ ⟨h, π, hπ, rfl⟩ z hz
  obtain ⟨hμ, jc₁, Y₁, Pt₁, U₁, hS₁⟩ := exists_letterChainState_of_pivotedTower 𝒜 hT W.z₀ W.gauss (W.E₁ r) (W.E_len r).1
  obtain ⟨hμ', jc₂, Y₂, Pt₂, U₂, hS₂⟩ := exists_letterChainState_of_pivotedTower 𝒜 hT W.z₀ W.gauss (W.E₂ r) (W.E_len r).2
  obtain ⟨hμ0, hμn, hμρ⟩ := pivot_ne_zero_and_nnnorm_eq_valuation 𝒜 hT hμ
  exact chainMap_eq_of_eq_at_gaussPoint 𝒜 hS₁ hS₂ hμ0 hμn hμρ W.P₀ W.P₀_iso W.z₀ W.gauss
    (W.E_eq r W.P₀ W.z₀ W.P₀_iso W.gauss.1) ρ hρ π hπ z hz h

theorem map_map_inclusion_map_map_inclusion {R₁ R₂ : Subring K} (h₁₂ : R₁ ≤ R₂) (h₂ : R₂ ≤ v.integer) {M M' : ℕ}
    (p : MvPolynomial (Fin M') (MvPolynomial (Fin M) R₁)) :
    MvPolynomial.map (MvPolynomial.map (Subring.inclusion h₂))
      (MvPolynomial.map (MvPolynomial.map (Subring.inclusion h₁₂)) p) =
    MvPolynomial.map (MvPolynomial.map (Subring.inclusion (h₁₂.trans h₂))) p := by
  have hAB : ((MvPolynomial.map (Subring.inclusion h₂)).comp (MvPolynomial.map (Subring.inclusion h₁₂)) :
      MvPolynomial (Fin M) R₁ →+* MvPolynomial (Fin M) v.integer) =
      MvPolynomial.map (Subring.inclusion (h₁₂.trans h₂)) := by
    apply RingHom.ext
    intro r
    rw [RingHom.comp_apply, MvPolynomial.map_map]
    rfl
  rw [MvPolynomial.map_map, hAB]

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem eval₂_map_inclusion {R₁ R₂ : Subring K} (h₁₂ : R₁ ≤ R₂) {M M' : ℕ} (π : R₂ →+* F) (z : Fin M → F) (z' : Fin M' → F)
    (p : MvPolynomial (Fin M') (MvPolynomial (Fin M) R₁)) :
    eval₂ (Desingularization.HenselianFunctions.evalPoint π z) z' (MvPolynomial.map (MvPolynomial.map (Subring.inclusion h₁₂)) p) =
      eval₂ (Desingularization.HenselianFunctions.evalPoint (π.comp (Subring.inclusion h₁₂)) z) z' p := by
  rw [eval₂_map, Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_map]

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
