import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EqualizerSubalgebra
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem sameUnitBall_equivalence (Z : LaterGaussExtension Y) : Equivalence (SameUnitBall Z) := by
  refine ⟨fun P => Or.inl rfl, ?_, ?_⟩
  · rintro P P' (rfl | ⟨π, π', hπ, ho, ho', hs⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨π', π, isCentredPoint_of_inSameUnitBall hπ hs, ho', ho, inSameUnitBall_symm hs⟩
  · rintro P P' P'' (rfl | ⟨π, π', hπ, ho, ho', hs⟩) h2
    · exact h2
    · rcases h2 with rfl | ⟨σ, σ', hσ, hoσ, hoσ', hs'⟩
      · exact Or.inr ⟨π, π', hπ, ho, ho', hs⟩
      · have e : π' = σ := eq_of_liesOver_of_norm_boundaryCoord Z π' σ (isCentredPoint_of_inSameUnitBall hπ hs).2 P' ho' hoσ
        subst e
        exact Or.inr ⟨π, σ', hπ, ho, hoσ', inSameUnitBall_trans hs hs'⟩

theorem variables_eq_distinguishedVar_or_gaussVar (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : allVars Z i = Y.u ∨ ∃ j, allVars Z i = Z.b j := by
  refine Fin.cases (Or.inl (variables_zero Z)) (fun j => Or.inr ⟨j, variables_succ Z j⟩) i

theorem exists_isCenteredPoint_liesOver (hB : IsLargeExtension k Ω) (Z : LaterGaussExtension Y) (Q : ChartPoint Z) (hQ : IsConjugateOverGenericPoint Z Q) :
    ∃ π, IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π ∧ LiesOver Z π Q := by
  obtain ⟨j, hj, -, ho⟩ := hQ
  exact ⟨_, isCentredPoint_of_isometry hB Y Z.R₁ j hj, ho⟩

theorem sameUnitBall_of_areClose (hB : IsLargeExtension k Ω) (Z : LaterGaussExtension Y) (hZ : Z.HasBallProperty) (Q Q' Q'' : ChartPoint Z) (hQ : IsConjugateOverGenericPoint Z Q)
    (h1 : SameUnitBall Z Q Q') (h2 : AreClose Z Q' Q'') : SameUnitBall Z Q Q'' := by
  obtain ⟨π₀, hπ₀, ho₀⟩ := exists_isCenteredPoint_liesOver hB Z Q hQ
  have key : ∃ π', IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π' ∧ LiesOver Z π' Q' ∧ (π' = π₀ ∨ InSameUnitBall Z.R₁.x π₀ π') := by
    rcases h1 with rfl | ⟨π, π', hπ, ho, ho', hs⟩
    · exact ⟨π₀, hπ₀, ho₀, Or.inl rfl⟩
    · have e : π₀ = π := eq_of_liesOver_of_norm_boundaryCoord Z π₀ π hπ₀.2 Q ho₀ ho
      subst e
      exact ⟨π', isCentredPoint_of_inSameUnitBall hπ hs, ho', Or.inr hs⟩
  obtain ⟨π', hπ', ho', hb⟩ := key
  obtain ⟨hc1, hc2⟩ := h2
  obtain ⟨π'', hs'', hU'', hfix⟩ := hZ π' Q'.1 Q''.1 hπ' ho'.1 hc1
  have ho'' : LiesOver Z π'' Q'' := by
    refine ⟨hU'', fun i f hf => ?_⟩
    have hf' : (f : Ω) = Y.u ∨ ∃ l, (f : Ω) = Z.b l := by
      rcases variables_eq_distinguishedVar_or_gaussVar Z i with h | ⟨l, h⟩
      · exact Or.inl (hf.trans h)
      · exact Or.inr ⟨l, hf.trans h⟩
    rw [hfix f hf', ho'.2 i f hf, hc2]
  refine Or.inr ⟨π₀, π'', hπ₀, ho₀, ho'', ?_⟩
  rcases hb with rfl | hb
  · exact hs''
  · exact inSameUnitBall_trans hb hs''

end
end GenericPush
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
