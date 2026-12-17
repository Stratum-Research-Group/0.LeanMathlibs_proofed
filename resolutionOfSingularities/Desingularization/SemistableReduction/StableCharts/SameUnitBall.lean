import Desingularization.SemistableReduction.StableCharts.EqualizerSubalgebra
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem sameUnitBall_equivalence (Z : LaterGaussExtension Y) : Equivalence (SameUnitBall Z) := by
  refine ⟨fun P => Or.inl rfl, ?_, ?_⟩
  · rintro P P' (rfl | ⟨π, π', hπ, ho, ho', hs⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨π', π, isCentredPoint_of_inUnitBallOf hπ hs, ho', ho, inUnitBallOf_symm hs⟩
  · rintro P P' P'' (rfl | ⟨π, π', hπ, ho, ho', hs⟩) h2
    · exact h2
    · rcases h2 with rfl | ⟨σ, σ', hσ, hoσ, hoσ', hs'⟩
      · exact Or.inr ⟨π, π', hπ, ho, ho', hs⟩
      · have e : π' = σ := eq_of_liesOver Z π' σ (isCentredPoint_of_inUnitBallOf hπ hs).2 P' ho' hoσ
        subst e
        exact Or.inr ⟨π, σ', hπ, ho, hoσ', inUnitBallOf_trans hs hs'⟩

theorem variables_eq_parameter_or_gaussVariables (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : parameterAndGaussVariables Z i = Y.u ∨ ∃ j, parameterAndGaussVariables Z i = Z.b j := by
  refine Fin.cases (Or.inl (variables_zero Z)) (fun j => Or.inr ⟨j, variables_succ Z j⟩) i

theorem exists_isCentredPoint_liesOver_of_isConjugateOfIdentity (hB : LargeField k Ω) (Z : LaterGaussExtension Y) (Q : Point Z) (hQ : IsConjugateOfLaterIdentity Z Q) :
    ∃ π, IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π ∧ LiesOver Z π Q := by
  obtain ⟨j, hj, -, ho⟩ := hQ
  exact ⟨_, isCentredPoint_isometry_comp hB Y Z.R₁ j hj, ho⟩

theorem sameUnitBall_of_close (hB : LargeField k Ω) (Z : LaterGaussExtension Y) (hZ : Z.HasBallLifting) (Q Q' Q'' : Point Z) (hQ : IsConjugateOfLaterIdentity Z Q)
    (h1 : SameUnitBall Z Q Q') (h2 : Close Z Q' Q'') : SameUnitBall Z Q Q'' := by
  obtain ⟨π₀, hπ₀, ho₀⟩ := exists_isCentredPoint_liesOver_of_isConjugateOfIdentity hB Z Q hQ
  have key : ∃ π', IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π' ∧ LiesOver Z π' Q' ∧ (π' = π₀ ∨ InUnitBallOf Z.R₁.x π₀ π') := by
    rcases h1 with rfl | ⟨π, π', hπ, ho, ho', hs⟩
    · exact ⟨π₀, hπ₀, ho₀, Or.inl rfl⟩
    · have e : π₀ = π := eq_of_liesOver Z π₀ π hπ₀.2 Q ho₀ ho
      subst e
      exact ⟨π', isCentredPoint_of_inUnitBallOf hπ hs, ho', Or.inr hs⟩
  obtain ⟨π', hπ', ho', hb⟩ := key
  obtain ⟨hc1, hc2⟩ := h2
  obtain ⟨π'', hs'', hU'', hfix⟩ := hZ π' Q'.1 Q''.1 hπ' ho'.1 hc1
  have ho'' : LiesOver Z π'' Q'' := by
    refine ⟨hU'', fun i f hf => ?_⟩
    have hf' : (f : Ω) = Y.u ∨ ∃ l, (f : Ω) = Z.b l := by
      rcases variables_eq_parameter_or_gaussVariables Z i with h | ⟨l, h⟩
      · exact Or.inl (hf.trans h)
      · exact Or.inr ⟨l, hf.trans h⟩
    rw [hfix f hf', ho'.2 i f hf, hc2]
  refine Or.inr ⟨π₀, π'', hπ₀, ho₀, ho'', ?_⟩
  rcases hb with rfl | hb
  · exact hs''
  · exact inUnitBallOf_trans hb hs''
