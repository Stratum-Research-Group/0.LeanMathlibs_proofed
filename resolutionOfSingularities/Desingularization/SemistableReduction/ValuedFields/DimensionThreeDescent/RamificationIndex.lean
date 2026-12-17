import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.SubstitutionDegree
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

namespace CompletionRamification
variable (Z : EndomorphismData p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
  (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})

noncomputable def mkResidue (M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K') (hM' : IsFramedIn K1 (fun a => Z.F.M a a) M')
    (hWi : LiesWithin M' Z.F.M 1) : ReductionData (mkScalar Z θ g hm hg1 hg0 hgd) where
  m := Z.F.m
  h := Z.h
  hL := Z.h_mem
  M := M'.map (embedding Z)
  hK1 a l := by
    rw [span_kernel Z θ g hm hg1 hg0 hgd K1 hK1]; exact Subfield.mem_map.2 ⟨_, hM'.2.2 a l, rfl⟩
  tri a l h := by simp [Matrix.map_apply, hM'.2.1 a l h]
  diagP a := by
    refine Subfield.mem_map.2 ⟨_, (Z.F.diag a).1, ?_⟩
    have e := hM'.1 a; simp only at e; rw [Matrix.map_apply, e]
  diag0 a := by
    have e := hM'.1 a; simp only at e
    rw [Matrix.map_apply, e]
    intro h; exact (Z.F.diag a).2 ((map_eq_zero (embedding Z)).1 h)
  x1 a := mem_sup_of_basis Z M' hWi a
  orth c hc a := orthogonal_sup_eq Z M' K1 hM' hWi c (fun b => by
    rw [← span_kernel Z θ g hm hg1 hg0 hgd K1 hK1]; exact hc b) a

end CompletionRamification

namespace CompletionRamification
variable (Z : EndomorphismData p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
  (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})

abbrev forwardMap : K1 →+* KK := (embedding Z).comp K1.subtype

noncomputable def residueMap : residue K1 →+* residue KK := by
  letI := (forwardMap Z K1).toAlgebra; exact restrictionMap (fun _ => rfl)

theorem residue_restrict (c : K1) (hc : ‖c‖ ≤ 1) : residueMap Z K1 (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction c) = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (forwardMap Z K1 c) := by
  letI := (forwardMap Z K1).toAlgebra; exact map_residue (fun _ => rfl) hc

include hK1 in
theorem map_mem (c : K1) : forwardMap Z K1 c ∈ (mkScalar Z θ g hm hg1 hg0 hgd).invariantField := by
  rw [span_kernel Z θ g hm hg1 hg0 hgd K1 hK1]; exact Subfield.mem_map.2 ⟨c, c.2, rfl⟩

include hK1 in
theorem residue_mem (u : residue K1) : residueMap Z K1 u ∈ residueSet (mkScalar Z θ g hm hg1 hg0 hgd).invariantField := by
  obtain ⟨c, hc1, rfl⟩ := residue_surjective u
  rw [residue_restrict Z K1 c hc1]
  exact residue_mem_subring (map_mem Z θ g hm hg1 hg0 hgd K1 hK1 c) hc1

noncomputable def baseRamificationIndex : residue K1 →+* (mkScalar Z θ g hm hg1 hg0 hgd).residueField (span_le_kernel Z θ g hm hg1 hg0 hgd K1 hK1) :=
  ((residueMap Z K1).codRestrict (mkScalar Z θ g hm hg1 hg0 hgd).fieldIdeal fun u =>
    subring_mono (mkScalar Z θ g hm hg1 hg0 hgd).intermediate_le_ambient (residue_mem Z θ g hm hg1 hg0 hgd K1 hK1 u)).codRestrict
    ((mkScalar Z θ g hm hg1 hg0 hgd).residueField (span_le_kernel Z θ g hm hg1 hg0 hgd K1 hK1)) fun u =>
    ((mkScalar Z θ g hm hg1 hg0 hgd).mem_residueField _ _).2 (residue_mem Z θ g hm hg1 hg0 hgd K1 hK1 u)

theorem baseEmbedding_apply (u : residue K1) : ((baseRamificationIndex Z θ g hm hg1 hg0 hgd K1 hK1 u : _) : residue KK) = residueMap Z K1 u := rfl

theorem baseEmbedding_bijective : Function.Bijective (baseRamificationIndex Z θ g hm hg1 hg0 hgd K1 hK1) := by
  refine ⟨(baseRamificationIndex Z θ g hm hg1 hg0 hgd K1 hK1).injective, fun y => ?_⟩
  obtain ⟨z, hzK, hz1, hzy⟩ := ((mkScalar Z θ g hm hg1 hg0 hgd).mem_residueField _ y).1 y.2
  rw [span_kernel Z θ g hm hg1 hg0 hgd K1 hK1] at hzK
  obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 hzK
  refine ⟨Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (⟨c, hc⟩ : K1), ?_⟩
  apply Subtype.ext; apply Subtype.ext
  rw [baseEmbedding_apply, residue_restrict Z K1 _ hz1]; exact hzy

noncomputable def completionRamificationIndex : residue K1 ≃+* (mkScalar Z θ g hm hg1 hg0 hgd).residueField (span_le_kernel Z θ g hm hg1 hg0 hgd K1 hK1) :=
  RingEquiv.ofBijective _ (baseEmbedding_bijective Z θ g hm hg1 hg0 hgd K1 hK1)

end CompletionRamification

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
