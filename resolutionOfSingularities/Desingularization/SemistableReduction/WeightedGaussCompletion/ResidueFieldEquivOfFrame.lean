import Desingularization.SemistableReduction.WeightedGaussCompletion.BoundedDegreeReductions
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

namespace ResidueFieldFrameSetup
variable (Z : ReductionSetup p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
  (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})

noncomputable def frameSetup (M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K') (hM' : IsLowerTriangularWithDiagIn K1 (fun a => Z.F.M a a) M')
    (hWi : MatrixDistLe M' Z.F.M 1) : OrthogonalFrame (simpleRootSetup Z θ g hm hg1 hg0 hgd) where
  m := Z.F.m
  h := Z.h
  hL := Z.h_mem
  M := M'.map (baseFieldEmbedding Z)
  hK1 a l := by
    rw [simpleRootSetup_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1]; exact Subfield.mem_map.2 ⟨_, hM'.2.2 a l, rfl⟩
  tri a l h := by simp [Matrix.map_apply, hM'.2.1 a l h]
  diagP a := by
    refine Subfield.mem_map.2 ⟨_, (Z.F.diag a).1, ?_⟩
    have e := hM'.1 a; simp only at e; rw [Matrix.map_apply, e]
  diag0 a := by
    have e := hM'.1 a; simp only at e
    rw [Matrix.map_apply, e]
    intro h; exact (Z.F.diag a).2 ((map_eq_zero (baseFieldEmbedding Z)).1 h)
  x1 a := norm_sum_le_one_of_matrixDistLe Z M' hWi a
  orth c hc a := norm_coeff_le_norm_sum_frame Z M' K1 hM' hWi c (fun b => by
    rw [← simpleRootSetup_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1]; exact hc b) a

end ResidueFieldFrameSetup

namespace ResidueFieldFrameSetup
variable (Z : ReductionSetup p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
  (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})

abbrev subfieldEmbedding : K1 →+* KK := (baseFieldEmbedding Z).comp K1.subtype

noncomputable def residueFieldMap : Desingularization.NonarchimedeanAnalysis.NormResidueField K1 →+* Desingularization.NonarchimedeanAnalysis.NormResidueField KK := by
  letI := (subfieldEmbedding Z K1).toAlgebra; exact Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm.residueFieldMap (fun _ => rfl)

theorem residueFieldMap_residue (c : K1) (hc : ‖c‖ ≤ 1) : residueFieldMap Z K1 (residue c) = residue (subfieldEmbedding Z K1 c) := by
  letI := (subfieldEmbedding Z K1).toAlgebra; exact Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm.residueFieldMap_residue (fun _ => rfl) hc

include hK1 in
theorem subfieldEmbedding_mem_baseClosureAdjoinRoot (c : K1) : subfieldEmbedding Z K1 c ∈ (simpleRootSetup Z θ g hm hg1 hg0 hgd).baseClosureAdjoinRoot := by
  rw [simpleRootSetup_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1]; exact Subfield.mem_map.2 ⟨c, c.2, rfl⟩

include hK1 in
theorem residueFieldMap_mem (u : Desingularization.NonarchimedeanAnalysis.NormResidueField K1) : residueFieldMap Z K1 u ∈ residueSubfield (simpleRootSetup Z θ g hm hg1 hg0 hgd).baseClosureAdjoinRoot := by
  obtain ⟨c, hc1, rfl⟩ := Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm.exists_norm_le_one_residue_eq u
  rw [residueFieldMap_residue Z K1 c hc1]
  exact residue_mem_residueSubfield (subfieldEmbedding_mem_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1 c) hc1

noncomputable def residueFieldHom : Desingularization.NonarchimedeanAnalysis.NormResidueField K1 →+* (simpleRootSetup Z θ g hm hg1 hg0 hgd).intermediateResidueField (perfectSubfield_le_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1) :=
  ((residueFieldMap Z K1).codRestrict (simpleRootSetup Z θ g hm hg1 hg0 hgd).residueIntermediateField fun u =>
    residueSubfield_mono (simpleRootSetup Z θ g hm hg1 hg0 hgd).baseClosureAdjoinRoot_le_compositumClosureAdjoinRoot (residueFieldMap_mem Z θ g hm hg1 hg0 hgd K1 hK1 u)).codRestrict
    ((simpleRootSetup Z θ g hm hg1 hg0 hgd).intermediateResidueField (perfectSubfield_le_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1)) fun u =>
    ((simpleRootSetup Z θ g hm hg1 hg0 hgd).mem_intermediateResidueField _ _).2 (residueFieldMap_mem Z θ g hm hg1 hg0 hgd K1 hK1 u)

theorem residueFieldHom_apply (u : Desingularization.NonarchimedeanAnalysis.NormResidueField K1) : ((residueFieldHom Z θ g hm hg1 hg0 hgd K1 hK1 u : _) : Desingularization.NonarchimedeanAnalysis.NormResidueField KK) = residueFieldMap Z K1 u := rfl

theorem bijective_residueFieldHom : Function.Bijective (residueFieldHom Z θ g hm hg1 hg0 hgd K1 hK1) := by
  refine ⟨(residueFieldHom Z θ g hm hg1 hg0 hgd K1 hK1).injective, fun y => ?_⟩
  obtain ⟨z, hzK, hz1, hzy⟩ := ((simpleRootSetup Z θ g hm hg1 hg0 hgd).mem_intermediateResidueField _ y).1 y.2
  rw [simpleRootSetup_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1] at hzK
  obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 hzK
  refine ⟨residue (⟨c, hc⟩ : K1), ?_⟩
  apply Subtype.ext; apply Subtype.ext
  rw [residueFieldHom_apply, residueFieldMap_residue Z K1 _ hz1]; exact hzy

noncomputable def residueFieldEquiv : Desingularization.NonarchimedeanAnalysis.NormResidueField K1 ≃+* (simpleRootSetup Z θ g hm hg1 hg0 hgd).intermediateResidueField (perfectSubfield_le_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1) :=
  RingEquiv.ofBijective _ (bijective_residueFieldHom Z θ g hm hg1 hg0 hgd K1 hK1)

end ResidueFieldFrameSetup

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
