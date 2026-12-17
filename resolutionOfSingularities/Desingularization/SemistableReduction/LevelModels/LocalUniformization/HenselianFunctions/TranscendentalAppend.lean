import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyCast
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CorankInduction
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace AdjoinTranscendental

theorem isGround_of_isLargeExtension (hB : IsLargeExtension k Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground

theorem optionElim_comp_finSuccEquiv_last_eq_append {j : ℕ} (T : Fin j → Ω) (u₀ : Ω) :
    (fun o : Option (Fin j) => o.elim u₀ T) ∘ (finSuccEquiv' (Fin.last j)) = Fin.append T ![u₀] := by
  funext i
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simp [finSuccEquiv'_at, Fin.append, Fin.addCases]
  · simp only [Function.comp_apply, finSuccEquiv'_last_apply_castSucc, Option.elim_some]
    exact (Fin.append_left T ![u₀] l).symm

theorem mem_adjoinParams_of_mem_algebraAdjoin (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) {x : Ω}
    (hx : x ∈ Algebra.adjoin K₀ (Set.range T)) : x ∈ adjoinParams K₀ T := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    exact (le_sup_right : adjoin k (Set.range T) ≤ adjoinParams K₀ T) (subset_adjoin k _ hy)
  | algebraMap c => exact (le_sup_left : K₀ ≤ adjoinParams K₀ T) c.2
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hy hz

theorem algebraicIndependent_append_of_transcendental (K₀ : IntermediateField k Ω) {j : ℕ} {T : Fin j → Ω} (hT : AlgebraicIndependent K₀ T)
    {u₀ : Ω} (hu : Transcendental (adjoinParams K₀ T) u₀) : AlgebraicIndependent K₀ (Fin.append T ![u₀]) := by
  have htr : Transcendental (Algebra.adjoin K₀ (Set.range T)) u₀ := by
    intro h
    apply hu
    let B := Algebra.adjoin K₀ (Set.range T)
    let f : B →+* adjoinParams K₀ T :=
      { toFun := fun b => ⟨(b : Ω), mem_adjoinParams_of_mem_algebraAdjoin K₀ T b.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let _ : Algebra B (adjoinParams K₀ T) := f.toAlgebra
    have : IsScalarTower B (adjoinParams K₀ T) Ω := .of_algebraMap_eq fun _ => rfl
    have hinj : Function.Injective (algebraMap B (adjoinParams K₀ T)) := fun x y hxy =>
      Subtype.ext (congrArg (fun z : adjoinParams K₀ T => (z : Ω)) hxy)
    exact IsAlgebraic.extendScalars (R := B) (S := adjoinParams K₀ T) hinj h
  have hind := (hT.option_iff_transcendental u₀).2 htr
  rw [← optionElim_comp_finSuccEquiv_last_eq_append]
  exact hind.comp _ (finSuccEquiv' (Fin.last j)).injective

end AdjoinTranscendental

end StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
