import Desingularization.LogResolution.StableChartRefinement.PolynomialPullback
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
namespace LevelZeroAtlas
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

noncomputable def levelZeroElement (c : Fin (numLetters n nA)) : S.𝒜.R (D.j 1) := Classical.choose (D.ind c 0 (by norm_num))

noncomputable def levelZeroMap (c : Fin (numLetters n nA)) :
    (MvPolynomial (Fin e) (S.𝒜.R (D.j 1)) →+* Ω) → (S.𝒜.R (D.j 0) →+* Ω) :=
  Classical.choose (Classical.choose_spec (D.ind c 0 (by norm_num)))

theorem isLetterExtension_levelZeroMap_and_action_eq (c : Fin (numLetters n nA)) : IsLetterExtension S.𝒜 (letters Lt c) (D.j 0) (D.j 1) (levelZeroElement D c) (levelZeroMap D c) ∧
    D.ρ * adjoinValuation K a (levelZeroElement D c : adjoinTuple K a) ≤ 1 ∧
    (∀ π ∈ S.𝒜.centredPoints Ω (D.j 1), ‖π (levelZeroElement D c)‖₊ = adjoinValuation K a (levelZeroElement D c : adjoinTuple K a)) ∧
    ∀ (h : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 1)) (h' : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 0)), ∀ π ∈ S.𝒜.centredPoints Ω (D.j 1),
      ∀ s : Fin e → Ω, (∀ i, ‖s i‖₊ ≤ D.ρ) →
      D.m c s (π.comp (Subring.inclusion h)) =
        (levelZeroMap D c (Desingularization.HenselianFunctions.evalPoint π fun i => π (levelZeroElement D c) * s i)).comp (Subring.inclusion h') :=
  Classical.choose_spec (Classical.choose_spec (D.ind c 0 (by norm_num)))

theorem exists_chart_ratio_mem_centerSubalgebraAdjoin (ν : K) : ∃ Cν : ValuationChart (normValuation Ω) K, D.Ctop.IsDominatedBy Cν ∧ ∀ C : ValuationChart (normValuation Ω) K, Cν.IsDominatedBy C →
    ∀ c : Fin (numLetters n nA),
      ((((levelZeroElement D c : adjoinTuple K a) : Ω) ≠ 0 → ‖(ν : Ω)‖ ≤ ‖((levelZeroElement D c : adjoinTuple K a) : Ω)‖ →
        (ν : Ω) / ((levelZeroElement D c : adjoinTuple K a) : Ω) ∈ centerSubalgebraSupAdjoin C a) ∧
      ((ν : Ω) ≠ 0 → ‖((levelZeroElement D c : adjoinTuple K a) : Ω)‖ ≤ ‖(ν : Ω)‖ →
        ((levelZeroElement D c : adjoinTuple K a) : Ω) / (ν : Ω) ∈ centerSubalgebraSupAdjoin C a)) := by
  classical
  set Ψ : Finset (adjoinTuple K a) := (Finset.univ.biUnion fun c : Fin (numLetters n nA) =>
    ({baseInclusion K a ν / (levelZeroElement D c : adjoinTuple K a), (levelZeroElement D c : adjoinTuple K a) / baseInclusion K a ν} : Finset (adjoinTuple K a))).filter (· ≠ 0)
    with hΨ
  haveI : Fact (D.Ctop.IsCenterOfFiniteType κg) := ⟨D.isCenterOfFiniteType_dominantChart⟩
  obtain ⟨j, hle, hj⟩ := S.𝒜.elu (S.index D.Ctop) Ψ (by simp [hΨ])
  refine ⟨S.chart j, ?_, ?_⟩
  · have := (S.chartIndex_le_iff_isDominatedBy _ _).1 hle; rwa [S.chart_index] at this
  intro C hC c
  haveI : Fact (C.IsCenterOfFiniteType κg) := ⟨S.gLE _ _ (S.isCenterOfFiniteType_chart j) hC⟩
  have hjC : S.𝒜.le j (S.index C) := S.le_of_isDominatedBy (by rw [S.chart_index]; exact hC)
  have key : ∀ x ∈ Ψ, ‖(x : Ω)‖₊ ≤ 1 → (x : Ω) ∈ centerSubalgebraSupAdjoin C a := fun x hx hv =>
    ((S.chartRing_index_eq_centerSubalgebraAdjoin C).mem x).1 (S.𝒜.le_R _ _ hjC ((hj x hx).1 hv))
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
    · have hx : baseInclusion K a ν / (levelZeroElement D c : adjoinTuple K a) ∈ Ψ := by
        refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
        intro h
        exact hne hν0 h0 (congrArg Subtype.val h)
      exact key _ hx (hnorm h0 hle')
  · intro hν0 hle'
    by_cases h0 : ((levelZeroElement D c : adjoinTuple K a) : Ω) = 0
    · rw [h0, zero_div]; exact zero_mem _
    · have hx : (levelZeroElement D c : adjoinTuple K a) / baseInclusion K a ν ∈ Ψ := by
        refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, ?_⟩
        intro h
        exact hne h0 hν0 (congrArg Subtype.val h)
      exact key _ hx (hnorm hν0 hle')

end LevelZeroAtlas
end Desingularization.LogResolution.PushedBall.ChartPointTower
