import Desingularization.SemistableReduction.StableCharts.WordEvaluationAppend
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : Atlas k K v) {e n : ℕ}

theorem exists_letterChainState_evalWord (ℓ : Fin n → HenselianPointAction k v F e) (P₀ : K →ₐ[k] F) (hP₀ : IsPointOverValuation v P₀) {D m : ℕ} (hD : 1 ≤ D)
    (j : ℕ → 𝒜.ι) (hle : ∀ l < D, 𝒜.le (j l) (j (l+1))) (ν : ℕ → Option (Fin n) → K) (Ψe : ℕ → Finset K)
    (hlev : ∀ l < D, IsPivotedTowerLevel F 𝒜 ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (maxValuationBelow v ν l) (Ψe l))
    (rm : ℝ≥0) (hrm : ∀ l < D, ∀ o, v (ν l o) ≤ rm)
    (mm : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F))
    (hm : ∀ a : Fin n, ∀ l < D, ∀ (hν : ν l (some a) ∈ 𝒜.R (j (l+1)))
      (T : (MvPolynomial (Fin e) (𝒜.R (j (l+1))) →+* F) → (𝒜.R (j l) →+* F)),
      IsActionExtension 𝒜 (ℓ a) (j l) (j (l+1)) ⟨_, hν⟩ T → ∀ ρ : ℝ≥0, ρ * rm ≤ 1 →
      ∀ (h : 𝒜.R (j 0) ≤ 𝒜.R (j (l+1))) (h' : 𝒜.R (j 0) ≤ 𝒜.R (j l)), ∀ π ∈ 𝒜.centredPoints F (j (l+1)),
      ∀ s' : Fin e → F, (∀ b, ‖s' b‖₊ ≤ ρ) →
        mm a s' (π.comp (Subring.inclusion h)) = (T (Desingularization.HenselianFunctions.evalPoint π fun b => π ⟨_, hν⟩ * s' b)).comp (Subring.inclusion h'))
    (S₀ : Fin m → F) (hS₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) S₀) (hμ : ν (D - 1) none ∈ 𝒜.R (j D)) :
    ∀ (w : ActionWord n e m) (l : ℕ), w.length + l = D → ∃ Pt U, LetterChainState (F := F) 𝒜 (j 0) (j D) m (ν (D - 1) none) hμ rm
      (chosenBelow ν l) (j l) Pt (fun P z => evalWord (fun i s Q => (ℓ i).act Q s) w z P) U
      (fun z Q => evalWord mm w z Q) := by
  have hD1 : D - 1 + 1 = D := by omega
  obtain ⟨-, -, -, hSeen, hxtop, hlet, -⟩ := hlev (D - 1) (by omega)
  have hμS : NormSeenInChart F 𝒜 (j D) (ν (D - 1) none) := hD1 ▸ hSeen
  have hμn : ∀ π ∈ 𝒜.centredPoints F (j D), ‖π ⟨ν (D - 1) none, hμ⟩‖₊ = v (ν (D - 1) none) :=
    fun π hπ => hμS.2 π hπ
  have hμ0 : ν (D - 1) none ≠ 0 := by
    obtain ⟨-, h1, -⟩ := hlev (D - 1) (by omega)
    intro h; rw [h, map_zero] at h1; exact absurd h1 (not_lt.2 zero_le)
  have hμρ : v (ν (D - 1) none) ≤ rm := hrm _ (by omega) none
  have hrat : ∀ l < D, ∀ a, ν l (some a) / ν (D - 1) none ∈ 𝒜.R (j D) := by
    intro l hl a
    rcases Nat.lt_or_ge l (D - 1) with h | h
    · have hx : ν l (some a) ∈ chosenBelow ν (D - 1) := mem_chosenBelow.2 ⟨l, h, some a, rfl⟩
      have := (hxtop _ hx).1
      rwa [hD1] at this
    · have hl' : l = D - 1 := by omega
      subst hl'
      have := ((hlet a).2.2.2.2.2).1
      rwa [hD1] at this
  obtain ⟨S₀', -⟩ := (⟨S₀, hS₀⟩ : ∃ S : Fin m → F, Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) S)
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro l hl
    obtain rfl : l = D := by simpa using hl
    exact ⟨_, _, letterChainState_nil 𝒜 (j 0) (j l) (𝒜.le_R _ _ (isDominatedBy_of_le_of_succ 𝒜 hle 0 l (by omega) le_rfl)) m _ hμ rm (chosenBelow ν l)
      (mem_chartRing_of_mem_chosenBelow 𝒜 hle hlev l le_rfl)⟩
  | append_singleton w a ih =>
    intro l hl
    simp only [List.length_append, List.length_singleton] at hl
    obtain ⟨Pt, U, hS⟩ := ih (l + 1) (by omega)
    have hlD : l < D := by omega
    obtain ⟨-, -, -, -, -, hlet', -⟩ := hlev l hlD
    obtain ⟨-, -, ⟨hνc, -, T, hT⟩, hLD, -, -⟩ := hlet' a.1
    have hY' : ∀ x ∈ chosenBelow ν l, x ∈ chosenBelow ν (l + 1) ∧ x ∈ 𝒜.R (j l) ∧ LetterUnitDescends (ℓ a.1) (𝒜.R (j (l + 1))) x (ν l (some a.1)) :=
      fun x hx => ⟨by obtain ⟨l', hl', o, rfl⟩ := mem_chosenBelow.1 hx; exact mem_chosenBelow.2 ⟨l', by omega, o, rfl⟩,
        mem_chartRing_of_mem_chosenBelow 𝒜 hle hlev l hlD.le x hx, hLD x hx⟩
    have h0n : 𝒜.R (j 0) ≤ 𝒜.R (j l) := 𝒜.le_R _ _ (isDominatedBy_of_le_of_succ 𝒜 hle 0 l (by omega) (by omega))
    obtain ⟨Pt', U', hS'⟩ := exists_letterChainState_of_isActionExtension 𝒜 hS hμ0 hμn hμρ P₀ hP₀ S₀ hS₀ (ℓ a.1) h0n hνc hT
      (mem_chosenBelow.2 ⟨l, by omega, some a.1, rfl⟩) (hrat l hlD a.1) a.2 (chosenBelow ν l) hY' (mm a.1)
      (fun ρ hρ π hπ s' hs' => hm a.1 l hlD hνc T hT ρ hρ _ _ π hπ s' hs')
    refine ⟨Pt', U', ?_⟩
    have e1 : (fun P z => (ℓ a.1).act (evalWord (fun i s Q => (ℓ i).act Q s) w z P)
        fun i => ∑ l, ((a.2 i l : ℤ) : F) * z l) =
        (fun P z => evalWord (fun i s Q => (ℓ i).act Q s) (w ++ [a]) z P) := by
      funext P z; rw [evalWord_append]
    have e2 : (fun z Q => mm a.1 (fun i => ∑ l, ((a.2 i l : ℤ) : F) * z l) (evalWord mm w z Q)) =
        (fun z Q => evalWord mm (w ++ [a]) z Q) := by
      funext z Q; rw [evalWord_append]
    rw [← e1, ← e2]
    exact hS'

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
