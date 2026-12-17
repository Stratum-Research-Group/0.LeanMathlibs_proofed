import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.WoundIndexSet
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

namespace CompletionRamification
variable (Z : EndomorphismData p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
  (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})
  {M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K'} (hM' : IsFramedIn K1 (fun a => Z.F.M a a) M')
  (hWi : LiesWithin M' Z.F.M 1)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem indexSet_sup_eq (σ : (mkScalar Z θ g hm hg1 hg0 hgd).subgroup ≃+* (mkScalar Z θ g hm hg1 hg0 hgd).subgroup)
    (hσ : GaloisData (mkScalar Z θ g hm hg1 hg0 hgd) σ)
    (A : Matrix (Fin (mkResidue Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).m)
      (Fin (mkResidue Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).m) KK)
    (hAK1 : ∀ a b, A a b ∈ (mkScalar Z θ g hm hg1 hg0 hgd).invariantField) (hA1 : ∀ a b, ‖A a b‖ ≤ 1)
    (hlow : ∀ a b, a < b → A a b = 0) (hdiag : ∀ a, ‖A a a - 1‖ < 1)
    (hAM : ∀ a l, (A * (mkResidue Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).M) a l =
      (σ ⟨(mkResidue Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).M a l,
        (mkResidue Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).maximalIdeal_mem a l⟩ : KK)) :
    Stabilizer (RingHom.id _) (indexSet Z θ g hm hg1 hg0 hgd K1 hK1 hM')
      ((mkResidue Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).residueMatrix (span_le_kernel Z θ g hm hg1 hg0 hgd K1 hK1)
        A hAK1 hA1) := by
  obtain ⟨τ, hτ⟩ := exists_automorphism Z θ g hm hg1 hg0 hgd K1 hK1 hσ
  have hex : ∀ a b : Fin Z.F.m, ∃ c : K1, forwardMap Z K1 c = A a b := fun a b => by
    have h := hAK1 a b
    rw [span_kernel Z θ g hm hg1 hg0 hgd K1 hK1] at h
    obtain ⟨c, hc, he⟩ := Subfield.mem_map.1 h
    exact ⟨⟨c, hc⟩, he⟩
  choose A1v hA1v using hex
  have hA1n : ∀ a b, ‖A1v a b‖ ≤ 1 := fun a b => by
    have : ‖forwardMap Z K1 (A1v a b)‖ ≤ 1 := by rw [hA1v]; exact hA1 a b
    exact this
  set A1 : Matrix (Fin Z.F.m) (Fin Z.F.m) (extensionIntegers K1) := fun a b => ⟨A1v a b, Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension.mem_integers.2 (hA1n a b)⟩
  have hAM' : ∀ a l : Fin Z.F.m, ∑ b, A a b * ((M' b l : Z.K') : KK) =
      (σ (backwardMap Z θ g hm hg1 hg0 hgd K1 hK1 (submodule hM' a l)) : KK) := fun a l => hAM a l
  have hAM1 : A1.map (extensionIntegers K1).subtype * submodule hM' = (submodule hM').map τ := by
    refine Matrix.ext fun a l => map_injective Z K1 ?_
    rw [Matrix.map_apply, hτ, Matrix.mul_apply, map_sum, ← hAM' a l]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, Matrix.map_apply]
    change forwardMap Z K1 (A1v a b) * _ = _
    rw [hA1v]; rfl
  set Ab := A1.map (IsLocalRing.residue (extensionIntegers K1))
  have hAbar : (mkResidue Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).residueMatrix (span_le_kernel Z θ g hm hg1 hg0 hgd K1 hK1)
      A hAK1 hA1 = Ab.map (completionRamificationIndex Z θ g hm hg1 hg0 hgd K1 hK1 : residue K1 →+* _) := by
    refine Matrix.ext fun a b => Subtype.ext (Subtype.ext ?_)
    change Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (A a b) = residueMap Z K1 (IsLocalRing.residue (extensionIntegers K1) (A1 a b))
    have : IsLocalRing.residue (extensionIntegers K1) (A1 a b) = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (A1v a b) := (residue_coe (hA1n a b)).symm
    rw [this, residue_restrict Z K1 _ (hA1n a b)]; exact congrArg Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (hA1v a b).symm
  refine ⟨⟨fun a => ?_, fun a l hal => ?_⟩, fun G hG => ?_⟩
  · apply Subtype.ext; apply Subtype.ext
    change Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (A a a) = 1
    rw [← residue_one]
    exact (residue_eq_residue_iff (hA1 a a) (by rw [NormOneClass.norm_one])).2 (hdiag a)
  · apply Subtype.ext; apply Subtype.ext
    change Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (A a l) = 0
    rw [hlow a l hal, residue_zero]
  · induction hG using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, ⟨Gb, hGb, rfl⟩, rfl⟩ := hx
      rw [MvPolynomial.map_id, hAbar, ← map_substitution]
      exact Submodule.subset_span ⟨_, ⟨substitution Ab Gb,
        reduction_stable Z θ g hm hg1 hg0 hgd K1 hK1 hσ τ hτ hM' A1 hAM1 Gb hGb, rfl⟩, MvPolynomial.map_id _⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end CompletionRamification

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
