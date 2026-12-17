import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartPointConjugation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem range_variables (Z : LaterGaussExtension Y) : Set.range (allVars Z) = insert Y.u (Set.range Z.b) := by
  simp [allVars, Fin.range_cons]

theorem adjoinParams_eq_sup_adjoin_variables (Z : LaterGaussExtension Y) :
    adjoinParams (adjoinParams K ![Y.u]) Z.b = K ⊔ IntermediateField.adjoin k ((Finset.univ.image (allVars Z) : Finset Ω) : Set Ω) := by
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, range_variables, Set.insert_eq,
    IntermediateField.adjoin_union, ← sup_assoc]
  simp [adjoinParams, Matrix.range_cons, Matrix.range_empty]

theorem normValuation_distinguishedVar (Y : PushedValuationData X) : normValuation Ω Y.u = Y.ru := by
  have h := Y.gauss.1 (Fin.castAdd _ 0)
  simpa using h

theorem normValuation_variables_lt_one (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : normValuation Ω (allVars Z i) < 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [allVars, Fin.cons_zero]
    rw [normValuation_distinguishedVar]
    exact_mod_cast Y.ru_lt
  · simp only [allVars, Fin.cons_succ]
    rw [Z.gauss.1 j]
    exact_mod_cast (Z.r_mem j).2

noncomputable abbrev adjoinVars (Z : LaterGaussExtension Y) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := Z.A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (allVars Z))

theorem isAffineModel_adjoinVars (hB : IsLargeExtension k Ω) (Z : LaterGaussExtension Y) :
    IsAffineModel (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b) (adjoinVars Z) ∧ (X.C₁.R : Set Ω) ⊆ localizationAtCenter (normValuation Ω) (adjoinVars Z) ∧
      ∀ i, allVars Z i ∈ adjoinVars Z := by
  have hs : ((Finset.univ.image (allVars Z) : Finset Ω) : Set Ω) = Set.range (allVars Z) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine ⟨?_, ?_, fun i => (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) _ ≤ adjoinVars Z) (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  · have h := Z.hA₁.1.sup_adjoin (Finset.univ.image (allVars Z)) (fun z hz => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact (normValuation_variables_lt_one Z i).le)
    rw [← adjoinParams_eq_sup_adjoin_variables, hs] at h
    exact h
  · rw [Z.hA₁.2]
    rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    exact ⟨g, (le_sup_left : Z.A₁ ≤ adjoinVars Z) hg, h, (le_sup_left : Z.A₁ ≤ adjoinVars Z) hh, h1, rfl⟩

end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
