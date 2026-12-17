import Desingularization.SemistableReduction.StableCharts.ScaledRename
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
namespace LetterActions
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

variable {S : ProductChartAtlas K a} {TH : ThetaPushAxioms k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTowerData S TH Lt)

noncomputable def levelZeroParameter (c : Fin (numLetters n nA)) : S.𝒜.R (D.j 1) := Classical.choose (D.ind c 0 (by norm_num))

noncomputable def levelZeroExtension (c : Fin (numLetters n nA)) :
    (MvPolynomial (Fin e) (S.𝒜.R (D.j 1)) →+* Ω) → (S.𝒜.R (D.j 0) →+* Ω) :=
  Classical.choose (Classical.choose_spec (D.ind c 0 (by norm_num)))

theorem levelZeroExtension_spec (c : Fin (numLetters n nA)) : IsActionExtension S.𝒜 (letters Lt c) (D.j 0) (D.j 1) (levelZeroParameter D c) (levelZeroExtension D c) ∧
    D.ρ * adjoinValuation K a (levelZeroParameter D c : adjoinTuple K a) ≤ 1 ∧
    (∀ π ∈ S.𝒜.centredPoints Ω (D.j 1), ‖π (levelZeroParameter D c)‖₊ = adjoinValuation K a (levelZeroParameter D c : adjoinTuple K a)) ∧
    ∀ (h : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 1)) (h' : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 0)), ∀ π ∈ S.𝒜.centredPoints Ω (D.j 1),
      ∀ s : Fin e → Ω, (∀ i, ‖s i‖₊ ≤ D.ρ) →
      D.m c s (π.comp (Subring.inclusion h)) =
        (levelZeroExtension D c (Desingularization.HenselianFunctions.evalPoint π fun i => π (levelZeroParameter D c) * s i)).comp (Subring.inclusion h') :=
  Classical.choose_spec (Classical.choose_spec (D.ind c 0 (by norm_num)))

theorem exists_chart_ratios_mem_productChartRing (ν : K) : ∃ Cν : MonomialChart (normValuation Ω) K, D.Ctop.IsDominatedBy Cν ∧ ∀ C : MonomialChart (normValuation Ω) K, Cν.IsDominatedBy C →
    ∀ c : Fin (numLetters n nA),
      ((((levelZeroParameter D c : adjoinTuple K a) : Ω) ≠ 0 → ‖(ν : Ω)‖ ≤ ‖((levelZeroParameter D c : adjoinTuple K a) : Ω)‖ →
        (ν : Ω) / ((levelZeroParameter D c : adjoinTuple K a) : Ω) ∈ productChartRing C a) ∧
      ((ν : Ω) ≠ 0 → ‖((levelZeroParameter D c : adjoinTuple K a) : Ω)‖ ≤ ‖(ν : Ω)‖ →
        ((levelZeroParameter D c : adjoinTuple K a) : Ω) / (ν : Ω) ∈ productChartRing C a)) := by
  classical
  set Ψ : Finset (adjoinTuple K a) := (Finset.univ.biUnion fun c : Fin (numLetters n nA) =>
    ({inclusionAdjoin K a ν / (levelZeroParameter D c : adjoinTuple K a), (levelZeroParameter D c : adjoinTuple K a) / inclusionAdjoin K a ν} : Finset (adjoinTuple K a))).filter (· ≠ 0)
    with hΨ
  obtain ⟨j, hle, hj⟩ := S.𝒜.elu (S.eA.symm D.Ctop) Ψ (by simp [hΨ])
  refine ⟨S.eA j, ?_, ?_⟩
  · have := (S.le_iff _ _).1 hle; rwa [S.eA.apply_symm_apply] at this
  intro C hC c
  have hjC : S.𝒜.le j (S.eA.symm C) := S.atlas_isDominatedBy_of_isDominatedBy (by rw [S.eA.apply_symm_apply]; exact hC)
  have key : ∀ x ∈ Ψ, ‖(x : Ω)‖₊ ≤ 1 → (x : Ω) ∈ productChartRing C a := fun x hx hv =>
    ((S.sameElements_chartRing_productChartRing C).mem x).1 (S.𝒜.le_R _ _ hjC ((hj x hx).1 hv))
  have hne : ∀ {x y : Ω}, x ≠ 0 → y ≠ 0 → x / y ≠ 0 := fun hx hy => div_ne_zero hx hy
  have hnorm : ∀ {x y : Ω}, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ‖x / y‖₊ ≤ 1 := by
    intro x y hy hxy
    rw [nnnorm_div]
    refine div_le_one_of_le₀ ?_ (by positivity)
    rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]; exact hxy
  constructor
  · intro h0 hle'
    by_cases hν0 : (ν : Ω) = 0
    · rw [hν0, zero_div]; exact zero_mem _
    · have hx : inclusionAdjoin K a ν / (levelZeroParameter D c : adjoinTuple K a) ∈ Ψ := by
        refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
        intro h
        exact hne hν0 h0 (congrArg Subtype.val h)
      exact key _ hx (hnorm h0 hle')
  · intro hν0 hle'
    by_cases h0 : ((levelZeroParameter D c : adjoinTuple K a) : Ω) = 0
    · rw [h0, zero_div]; exact zero_mem _
    · have hx : (levelZeroParameter D c : adjoinTuple K a) / inclusionAdjoin K a ν ∈ Ψ := by
        refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, ?_⟩
        intro h
        exact hne h0 hν0 (congrArg Subtype.val h)
      exact key _ hx (hnorm hν0 hle')

end LetterActions
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
