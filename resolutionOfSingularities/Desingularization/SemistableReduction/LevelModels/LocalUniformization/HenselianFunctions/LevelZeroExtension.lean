import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartRingMaps
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
namespace LevelZeroExtension
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}

variable {S : ProductAtlas K a} {TH : ThetaPushProperties k Ω p K a FF Θ Θi} {Lt : AdjoinedLetters K a FF ℓA Θ Θi} (D : TowerData S TH Lt)

noncomputable def levelZeroParameter (c : Fin (numLetters n nA)) : S.𝒜.R (D.j 1) := Classical.choose (D.ind c 0 (by norm_num))

noncomputable def levelZeroExtension (c : Fin (numLetters n nA)) :
    (MvPolynomial (Fin e) (S.𝒜.R (D.j 1)) →+* Ω) → (S.𝒜.R (D.j 0) →+* Ω) :=
  Classical.choose (Classical.choose_spec (D.ind c 0 (by norm_num)))

theorem isLetterExtension_levelZeroParameter_and_action_eq (c : Fin (numLetters n nA)) : IsLetterExtension S.𝒜 (letters Lt c) (D.j 0) (D.j 1) (levelZeroParameter D c) (levelZeroExtension D c) ∧
    D.ρ * adjoinValuation K a (levelZeroParameter D c : adjoinParams K a) ≤ 1 ∧
    (∀ π ∈ S.𝒜.centredPoints Ω (D.j 1), ‖π (levelZeroParameter D c)‖₊ = adjoinValuation K a (levelZeroParameter D c : adjoinParams K a)) ∧
    ∀ (h : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 1)) (h' : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 0)), ∀ π ∈ S.𝒜.centredPoints Ω (D.j 1),
      ∀ s : Fin e → Ω, (∀ i, ‖s i‖₊ ≤ D.ρ) →
      D.m c s (π.comp (Subring.inclusion h)) =
        (levelZeroExtension D c (evalPoint π fun i => π (levelZeroParameter D c) * s i)).comp (Subring.inclusion h') :=
  Classical.choose_spec (Classical.choose_spec (D.ind c 0 (by norm_num)))

theorem exists_isRefinedBy_ratio_mem_productChartRing (ν : K) : ∃ Cν : ValuationChart (normValuation Ω) K, D.Ctop.IsRefinedBy Cν ∧ ∀ C : ValuationChart (normValuation Ω) K, Cν.IsRefinedBy C →
    ∀ c : Fin (numLetters n nA),
      ((((levelZeroParameter D c : adjoinParams K a) : Ω) ≠ 0 → ‖(ν : Ω)‖ ≤ ‖((levelZeroParameter D c : adjoinParams K a) : Ω)‖ →
        (ν : Ω) / ((levelZeroParameter D c : adjoinParams K a) : Ω) ∈ productChartRing C a) ∧
      ((ν : Ω) ≠ 0 → ‖((levelZeroParameter D c : adjoinParams K a) : Ω)‖ ≤ ‖(ν : Ω)‖ →
        ((levelZeroParameter D c : adjoinParams K a) : Ω) / (ν : Ω) ∈ productChartRing C a)) := by
  classical
  set Ψ : Finset (adjoinParams K a) := (Finset.univ.biUnion fun c : Fin (numLetters n nA) =>
    ({baseInclusion K a ν / (levelZeroParameter D c : adjoinParams K a), (levelZeroParameter D c : adjoinParams K a) / baseInclusion K a ν} : Finset (adjoinParams K a))).filter (· ≠ 0)
    with hΨ
  obtain ⟨j, hle, hj⟩ := S.𝒜.elu (S.eA.symm D.Ctop) Ψ (by simp [hΨ])
  refine ⟨S.eA j, ?_, ?_⟩
  · have := (S.le_iff _ _).1 hle
    rwa [S.eA.apply_symm_apply] at this
  intro C hC c
  have hjC : S.𝒜.le j (S.eA.symm C) := S.le_of_isRefinedBy (by rw [S.eA.apply_symm_apply]; exact hC)
  have key : ∀ x ∈ Ψ, ‖(x : Ω)‖₊ ≤ 1 → (x : Ω) ∈ productChartRing C a := fun x hx hv =>
    ((S.same_chart C).mem x).1 (S.𝒜.le_R _ _ hjC ((hj x hx).1 hv))
  have hne : ∀ {x y : Ω}, x ≠ 0 → y ≠ 0 → x / y ≠ 0 := fun hx hy => div_ne_zero hx hy
  have hnorm : ∀ {x y : Ω}, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ‖x / y‖₊ ≤ 1 := by
    intro x y hy hxy
    rw [nnnorm_div]
    refine div_le_one_of_le₀ ?_ (by positivity)
    rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
    exact hxy
  constructor
  · intro h0 hle'
    by_cases hν0 : (ν : Ω) = 0
    · rw [hν0, zero_div]
      exact zero_mem _
    · have hx : baseInclusion K a ν / (levelZeroParameter D c : adjoinParams K a) ∈ Ψ := by
        refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
        intro h
        exact hne hν0 h0 (congrArg Subtype.val h)
      exact key _ hx (hnorm h0 hle')
  · intro hν0 hle'
    by_cases h0 : ((levelZeroParameter D c : adjoinParams K a) : Ω) = 0
    · rw [h0, zero_div]
      exact zero_mem _
    · have hx : (levelZeroParameter D c : adjoinParams K a) / baseInclusion K a ν ∈ Ψ := by
        refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, ?_⟩
        intro h
        exact hne h0 hν0 (congrArg Subtype.val h)
      exact key _ hx (hnorm hν0 hle')

end LevelZeroExtension
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
