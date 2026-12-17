import Desingularization.LogResolution.StableChartRefinement.FamilyTransportAlongEq
import Desingularization.LogResolution.StableChartRefinement.StabilizingChartCorankInduction
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace AdjoinedVariable

theorem normValuation_algebraMap_eq_one_of_isLargeHahnField (hB : IsLargeHahnField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
  have h := hB.triv c hc
  ext; simpa using h

theorem elim_comp_finSuccEquiv_last_eq_append {j : ℕ} (T : Fin j → Ω) (u₀ : Ω) :
    (fun o : Option (Fin j) => o.elim u₀ T) ∘ (finSuccEquiv' (Fin.last j)) = Fin.append T ![u₀] := by
  funext i
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simp [finSuccEquiv'_at, Fin.append, Fin.addCases]
  · simp only [Function.comp_apply, finSuccEquiv'_last_apply_castSucc, Option.elim_some]
    exact (Fin.append_left T ![u₀] l).symm

theorem mem_adjoinTuple_of_mem_algebraAdjoin (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) {x : Ω}
    (hx : x ∈ Algebra.adjoin K₀ (Set.range T)) : x ∈ adjoinTuple K₀ T := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    exact (le_sup_right : adjoin k (Set.range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ hy)
  | algebraMap c => exact (le_sup_left : K₀ ≤ adjoinTuple K₀ T) c.2
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hy hz

theorem algebraicIndependent_append_single (K₀ : IntermediateField k Ω) {j : ℕ} {T : Fin j → Ω} (hT : AlgebraicIndependent K₀ T)
    {u₀ : Ω} (hu : Transcendental (adjoinTuple K₀ T) u₀) : AlgebraicIndependent K₀ (Fin.append T ![u₀]) := by
  have htr : Transcendental (Algebra.adjoin K₀ (Set.range T)) u₀ := by
    intro h
    apply hu
    let B := Algebra.adjoin K₀ (Set.range T)
    let f : B →+* adjoinTuple K₀ T :=
      { toFun := fun b => ⟨(b : Ω), mem_adjoinTuple_of_mem_algebraAdjoin K₀ T b.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let _ : Algebra B (adjoinTuple K₀ T) := f.toAlgebra
    have : IsScalarTower B (adjoinTuple K₀ T) Ω := .of_algebraMap_eq fun _ => rfl
    have hinj : Function.Injective (algebraMap B (adjoinTuple K₀ T)) := fun x y hxy =>
      Subtype.ext (congrArg (fun z : adjoinTuple K₀ T => (z : Ω)) hxy)
    exact IsAlgebraic.extendScalars (R := B) (S := adjoinTuple K₀ T) hinj h
  have hind := (hT.option_iff_transcendental u₀).2 htr
  rw [← elim_comp_finSuccEquiv_last_eq_append]
  exact hind.comp _ (finSuccEquiv' (Fin.last j)).injective

end AdjoinedVariable

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
