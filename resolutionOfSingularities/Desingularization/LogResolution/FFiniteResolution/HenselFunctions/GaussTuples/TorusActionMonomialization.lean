import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem mem_of_isAffineModel {K : IntermediateField k Ω} {B : Subalgebra k Ω} (hB : IsAffineModel κg (normValuation Ω) K B) {x : Ω}
    (hx : x ∈ B) : x ∈ K :=
  (hB.2.2 x).2 ⟨x, hx, 1, B.one_mem, (div_one x).symm⟩

theorem movedGround_val_of_le {K₀ : IntermediateField k Ω} (hκ : ∀ c ∈ κg, c ∈ K₀) :
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.movedGround κg K₀.val = κg := by
  ext x
  simp only [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.movedGround, Subfield.mem_map, Subfield.mem_comap]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, hκ x hx⟩, hx, rfl⟩

theorem hasLocalMonomialization_of_torusActions [Desingularization.LogResolution.IsPerfectPrimeField k] (hTor : TorusInvariantIsGaussExtension k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω}
    {N : ℕ} {a : Fin N → Ω} (hfin : IsSmallFiniteTypeOverGround κg K₀) (hind : AlgebraicIndependent K₀ T)
    (hgauss : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1) (htori : ∀ i, ∃ Φ : AutomorphismFamily κg (adjoinTuple K₀ T) a, Φ.IsTorusAction K₀ T i)
    (hall : HasLocalMonomializationAtThick κg (normValuation Ω) K₀) (hfull : IsFull (normValuation Ω) (adjoinTuple K₀ T)) : HasLocalMonomialization κg (normValuation Ω) K₀ := by
  have hκ : ∀ c ∈ κg, c ∈ K₀ := fun c hc =>
    mem_of_isAffineModel hfin.1.choose_spec (hfin.1.choose_spec.1.1 c hc)
  have hGT := (hTor κg K₀ j T N a hfin hind hgauss htori).1
  have hF0 : IsFull (normValuation Ω) K₀ :=
    (isFull_iff_isFull_adjoinTuple hfin.1 (fun i => pos_iff_ne_zero.2 (by simpa using hind.ne_zero i)) hGT).2 hfull
  have h := hall K₀.val (by rw [IntermediateField.fieldRange_val]; exact hF0)
  rwa [IntermediateField.fieldRange_val, movedGround_val_of_le hκ] at h

theorem hasLocalMonomialization_adjoinTuple_of_torusActions [Desingularization.LogResolution.IsPerfectPrimeField k] (hTor : TorusInvariantIsGaussExtension k Ω) {K₀ : IntermediateField k Ω} {j : ℕ}
    {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} (hfin : IsSmallFiniteTypeOverGround κg K₀) (hind : AlgebraicIndependent K₀ T)
    (hgauss : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1) (htori : ∀ i, ∃ Φ : AutomorphismFamily κg (adjoinTuple K₀ T) a, Φ.IsTorusAction K₀ T i)
    (hall : HasLocalMonomializationAtThick κg (normValuation Ω) K₀) (hfull : IsFull (normValuation Ω) (adjoinTuple K₀ T)) : HasLocalMonomialization κg (normValuation Ω) (adjoinTuple K₀ T) :=
  (hTor κg K₀ j T N a hfin hind hgauss htori).2 (hasLocalMonomialization_of_torusActions hTor hfin hind hgauss htori hall hfull)

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
