import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingMemField
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {L : IntermediateField k Ω}

theorem isMonomial_boundaryCoord (C : ValuationChart (normValuation Ω) L) (i : Fin C.r) : C.IsMonomial (C.x i) := C.isMonomial_boundaryCoord i

theorem isMonomial_logScale (C : ValuationChart (normValuation Ω) L) (i : C.CoordinateIndex) : C.IsMonomial (C.logScale i) := by
  rcases i with i | i
  · exact isMonomial_boundaryCoord C i
  · exact isMonomial_of_norm_eq_one C (one_mem _) (by simp [ValuationChart.logScale])

theorem logScale_mem_ring (C : ValuationChart (normValuation Ω) L) (i : C.CoordinateIndex) : C.logScale i ∈ C.R := by
  rcases i with i | i
  · exact (C.x_mem i).1
  · exact one_mem _
end

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem firstChart_ring_le_thirdChart_ring (X : ChartTower p K a FF ℓA) : X.C₁.R ≤ X.C₃.R :=
  fun _ hx => (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 hx)

theorem isMonomial_thirdChart_of_isMonomial_firstChart (X : ChartTower p K a FF ℓA) {f : Ω} (hf : X.C₁.IsMonomial f) : X.C₃.IsMonomial f :=
  isMonomial_of_isRefinedBy (X.h₃ true).le (isMonomial_of_isRefinedBy (X.h₂ true).le hf)

theorem norm_extensionEmbedding_logScale [CompleteSpace Ω] (Z : LaterGaussExtension Y) (i : X.C₁.CoordinateIndex) (g' : adjoinParams (adjoinParams K ![Y.u]) Z.b)
    (hg' : (g' : Ω) = X.C₁.logScale i) : ‖Z.Qb g'‖ = ‖X.C₁.logScale i‖ := by
  have hn := logScale_mem_ring X.C₁ i
  have hK : X.C₁.logScale i ∈ K := mem_of_mem_chart_ring X.C₁ hn
  let g'' : adjoinParams K ![Y.u] := ⟨X.C₁.logScale i, (le_sup_left : K ≤ adjoinParams K ![Y.u]) hK⟩
  rw [Z.Qb_Q g'' g' hg'.symm]
  exact norm_embedding_eq_of_isMonomial Y ⟨⟨X.C₁.logScale i, hK⟩, firstChart_ring_le_thirdChart_ring X hn⟩ (isMonomial_thirdChart_of_isMonomial_firstChart X (isMonomial_logScale _ i)) g'' rfl

theorem distinguishedVar_mem_fieldRange_extensionEmbedding (Z : LaterGaussExtension Y) : Y.u ∈ Z.Qb.fieldRange := by
  let fu : adjoinParams K ![Y.u] :=
    ⟨Y.u, (le_sup_right : adjoin k _ ≤ adjoinParams K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩
  let fu' : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨Y.u, (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams _ Z.b) fu.2⟩
  exact ⟨fu', (Z.Qb_Q fu fu' rfl).trans (Y.Q_u fu rfl)⟩

theorem gaussVar_mem_fieldRange_extensionEmbedding (Z : LaterGaussExtension Y) (i : Fin Z.m) : Z.b i ∈ Z.Qb.fieldRange := by
  let fb : adjoinParams (adjoinParams K ![Y.u]) Z.b :=
    ⟨Z.b i, (le_sup_right : adjoin k _ ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b) (subset_adjoin k _ ⟨i, rfl⟩)⟩
  exact ⟨fb, Z.Qb_b i fb rfl⟩

end MonomialElements
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
