import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.FiniteResidueOrbit
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

namespace CompletionRamification
variable (Z : EndomorphismData p KK)

abbrev embedding : Z.K' →+* KK := Z.K'.subtype
abbrev polynomialMap : Subfield KK := Z.F.P.map (embedding Z)
abbrev completionScalar (i : Fin Z.e) : KK := (Z.s i : KK)

theorem isClosed_subspace : IsClosed (Z.K' : Set KK) := Z.cpl.isClosed

theorem isClosedEmbedding : Topology.IsClosedEmbedding (embedding Z) :=
  (isClosed_subspace Z).isClosedEmbedding_subtypeVal

noncomputable def completionIntegers : Subfield KK := (Z.F.P ⊔ Subfield.closure (Set.range Z.s)).map (embedding Z)

theorem closedSubspace_eq : completionIntegers Z = Subfield.closure ((polynomialMap Z : Set KK) ∪ Set.range (completionScalar Z)) := by
  rw [completionIntegers, ← Subfield.closure_eq Z.F.P, ← Subfield.closure_union, RingHom.map_field_closure,
    Set.image_union]
  congr 2
  rw [← Set.range_comp]; rfl

theorem closedSubspace_le_invariantSubspace : completionIntegers Z ≤ Z.fieldExtension := by
  rw [closedSubspace_eq]
  refine Subfield.closure_le.2 fun x hx => ?_
  rcases hx with hx | ⟨i, rfl⟩
  · exact le_sup_left (a := polynomialMap Z) hx
  · exact Z.s_mem i

theorem closure_subspace_eq : closureField (completionIntegers Z) = Z.Kc.map (embedding Z) := by
  apply SetLike.coe_injective
  change closure ((completionIntegers Z : Subfield KK) : Set KK) = _
  rw [completionIntegers, Subfield.coe_map, (isClosedEmbedding Z).closure_image_eq, ← Z.Kc_eq, Subfield.coe_map]

end CompletionRamification

namespace CompletionRamification
variable (Z : EndomorphismData p KK)

noncomputable def completionGenerator (g : Polynomial Z.Kc) : KK[X] := (g.map Z.Kc.subtype).map (embedding Z)

theorem generator_coeff (g : Polynomial Z.Kc) (i : ℕ) : (completionGenerator Z g).coeff i = ((g.coeff i : Z.K') : KK) := by
  simp [completionGenerator, coeff_map]

theorem generator_eval (g : Polynomial Z.Kc) (θ : Z.K') :
    (completionGenerator Z g).eval (θ : KK) = ((aeval θ g : Z.K') : KK) := by
  rw [completionGenerator, eval_map, show ((θ : KK)) = embedding Z θ from rfl, eval₂_at_apply, eval_map]; rfl

theorem generator_derivative (g : Polynomial Z.Kc) : derivative (completionGenerator Z g) = completionGenerator Z (derivative g) := by
  simp only [completionGenerator, derivative_map]

noncomputable def mkScalar (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
    (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) : IntermediateFieldData KK where
  P := polynomialMap Z
  L := Z.L
  Kc0 := completionIntegers Z
  le0 := closedSubspace_le_invariantSubspace Z
  θ := (θ : KK)
  g := completionGenerator Z g
  chartGerm := (hm.map _).map _
  gH := fun i => by
    rw [generator_coeff, closure_subspace_eq]; exact Subfield.mem_map.2 ⟨_, (g.coeff i).2, rfl⟩
  g1 := fun i => by rw [generator_coeff]; exact hg1 i
  g0 := by rw [generator_eval, hg0]; rfl
  gd := by rw [generator_derivative, generator_eval]; exact hgd

end CompletionRamification

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
