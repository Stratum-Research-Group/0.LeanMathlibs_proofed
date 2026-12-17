import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IntegralEquationDescent
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ValuationAtlas k K v) {e n : ℕ}

theorem exists_letterAction_comp_eq_of_isPointedTowerLevel (ℓ : Fin n → EntireLetter k v F e) (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (s₀ : Fin e → F)
    (hs₀ : IsGaussPoint (restrictPoint P₀ v.integer) s₀) {N : ℕ} (hN : 1 ≤ N)
    (j : ℕ → 𝒜.ι) (hle : ∀ l < N, 𝒜.le (j l) (j (l+1))) (ν : ℕ → Option (Fin n) → K) (Ψe : ℕ → Finset K)
    (hlev : ∀ l < N, IsPointedTowerLevel F 𝒜 ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (supValuation v ν l) (Ψe l))
    (rm : ℝ≥0) (hrm : ∀ l < N, ∀ o, v (ν l o) ≤ rm) :
    ∃ mm : Fin n → (Fin e → F) → (𝒜.R (j 0) →+* F) → (𝒜.R (j 0) →+* F),
      ∀ a : Fin n, ∀ l < N, ∀ (hν : ν l (some a) ∈ 𝒜.R (j (l+1)))
      (T : (MvPolynomial (Fin e) (𝒜.R (j (l+1))) →+* F) → (𝒜.R (j l) →+* F)),
      IsLetterExtension 𝒜 (ℓ a) (j l) (j (l+1)) ⟨_, hν⟩ T → ∀ ρ : ℝ≥0, ρ * rm ≤ 1 →
      ∀ (h : 𝒜.R (j 0) ≤ 𝒜.R (j (l+1))) (h' : 𝒜.R (j 0) ≤ 𝒜.R (j l)), ∀ π ∈ 𝒜.centredPoints F (j (l+1)),
      ∀ s' : Fin e → F, (∀ b, ‖s' b‖₊ ≤ ρ) →
        mm a s' (π.comp (Subring.inclusion h)) = (T (evalPoint π fun b => π ⟨_, hν⟩ * s' b)).comp (Subring.inclusion h') := by
  have hE0 : ∀ a, ∃ (h : ν 0 (some a) ∈ 𝒜.R (j (0 + 1)))
      (T0 : (MvPolynomial (Fin e) (𝒜.R (j (0 + 1))) →+* F) → (𝒜.R (j 0) →+* F)),
      IsLetterExtension 𝒜 (ℓ a) (j 0) (j (0 + 1)) ⟨_, h⟩ T0 := fun a => by
    obtain ⟨-, -, -, -, -, hlet, -⟩ := hlev 0 hN
    obtain ⟨-, -, ⟨h, -, T, hT⟩, -⟩ := hlet a
    exact ⟨h, T, hT⟩
  choose h0m T0 hT0 using hE0
  refine ⟨fun a => extendBaseMap 𝒜 (𝒜.le_R (j 0) (j (0 + 1)) (hle 0 hN)) ⟨ν 0 (some a), h0m a⟩ (T0 a), ?_⟩
  intro a l hl hν T hT ρ hρ h h' π hπ s' hs'
  obtain ⟨-, -, -, -, -, hlet, -⟩ := hlev l hl
  obtain ⟨h1, -, ⟨hνm', hνn, -⟩, -, hxs, -⟩ := hlet a
  have hνl0 : ν l (some a) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1; exact absurd h1 (not_lt.2 zero_le)
  have hrat : ν 0 (some a) / ν l (some a) ∈ 𝒜.R (j (l+1)) := by
    rcases Nat.eq_zero_or_pos l with hl0 | hl0
    · subst hl0; rw [div_self hνl0]; exact (𝒜.R (j (0+1))).one_mem
    · exact (hxs _ (mem_chosenBelow_iff.2 ⟨0, hl0, some a, rfl⟩)).1
  have hρ' : ρ * v (ν l (some a)) ≤ 1 := (mul_le_mul_of_nonneg_left (hrm l hl _) ρ.2).trans hρ
  exact extendBaseMap_comp_eq_letterExtension 𝒜 (ℓ a) (hle 0 hN) h' (le_of_forall_le_succ 𝒜 hle 1 (l+1) (by omega) (by omega)) (h0m a) (hT0 a) hν hT
    (fun π hπ => hνn π hπ) hνl0 hrat ρ hρ' P₀ hP₀ s₀ hs₀ h π hπ s' hs'

end

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem exists_map_inclusion_eq_of_coeff_mem {R : Subring K} (hR : R ≤ v.integer) {M M' : ℕ}
    (p : MvPolynomial (Fin M') (MvPolynomial (Fin M) v.integer))
    (h : ∀ d a, (((p.coeff d).coeff a : v.integer) : K) ∈ R) :
    ∃ p' : MvPolynomial (Fin M') (MvPolynomial (Fin M) R),
      MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) p' = p := by
  have : p ∈ Set.range (MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR) :
      MvPolynomial (Fin M) R →+* MvPolynomial (Fin M) v.integer)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [Set.mem_range, ← Set.mem_range, mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨a, -, rfl⟩ := mem_coeffs_iff.1 hx
    exact ⟨⟨_, h d a⟩, rfl⟩
  obtain ⟨p', hp'⟩ := this
  exact ⟨p', hp'⟩

theorem degree_bounds_of_map_inclusion {R : Subring K} (hR : R ≤ v.integer) {M M' q : ℕ}
    (p' : MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (h : ∀ d ∈ (MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) p').support,
      d.degree < q ∧ ((MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) p').coeff d).totalDegree + d.degree ≤ q) :
    (∀ d ∈ p'.support, d.degree < q) ∧ ∀ d ∈ p'.support, ∀ a ∈ (p'.coeff d).support, a.degree + d.degree ≤ q := by
  have hinj : Function.Injective (Subring.inclusion hR) := Subring.inclusion_injective hR
  have hinj' : Function.Injective (MvPolynomial.map (σ := Fin M) (Subring.inclusion hR)) := map_injective _ hinj
  have hs : (MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) p').support = p'.support :=
    support_map_of_injective _ hinj'
  refine ⟨fun d hd => (h d (hs ▸ hd)).1, fun d hd a ha => ?_⟩
  have h2 := (h d (hs ▸ hd)).2
  rw [coeff_map] at h2
  have h3 : a ∈ (MvPolynomial.map (Subring.inclusion hR) (p'.coeff d)).support := by
    rw [support_map_of_injective _ hinj]; exact ha
  have h4 := le_totalDegree h3
  have h5 : a.degree = a.sum fun _ e => e := by
    rw [Finsupp.degree]; rfl
  omega

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
