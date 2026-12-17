import Desingularization.SemistableReduction.WeightedGaussCompletion.ReducedRelations
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

namespace ResidueFieldFrameSetup
variable (Z : ReductionSetup p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
  (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})
  {M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K'} (hM' : IsLowerTriangularWithDiagIn K1 (fun a => Z.F.M a a) M')
  (hWi : MatrixDistLe M' Z.F.M 1)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem stabilizesSpan_reducedRelations_residueMatrix (σ : (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot ≃+* (simpleRootSetup Z θ g hm hg1 hg0 hgd).compositumClosureAdjoinRoot)
    (hσ : IsImageFixingIsometry (simpleRootSetup Z θ g hm hg1 hg0 hgd) σ)
    (A : Matrix (Fin (frameSetup Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).m)
      (Fin (frameSetup Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).m) KK)
    (hAK1 : ∀ a b, A a b ∈ (simpleRootSetup Z θ g hm hg1 hg0 hgd).baseClosureAdjoinRoot) (hA1 : ∀ a b, ‖A a b‖ ≤ 1)
    (hlow : ∀ a b, a < b → A a b = 0) (hdiag : ∀ a, ‖A a a - 1‖ < 1)
    (hAM : ∀ a l, (A * (frameSetup Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).M) a l =
      (σ ⟨(frameSetup Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).M a l,
        (frameSetup Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).coeffMatrix_mem a l⟩ : KK)) :
    StabilizesSpan (RingHom.id _) (reducedRelations Z θ g hm hg1 hg0 hgd K1 hK1 hM')
      ((frameSetup Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).residueMatrix (perfectSubfield_le_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1)
        A hAK1 hA1) := by
  obtain ⟨τ, hτ⟩ := exists_lift_of_isImageFixingIsometry Z θ g hm hg1 hg0 hgd K1 hK1 hσ
  have hex : ∀ a b : Fin Z.F.m, ∃ c : K1, subfieldEmbedding Z K1 c = A a b := fun a b => by
    have h := hAK1 a b
    rw [simpleRootSetup_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1] at h
    obtain ⟨c, hc, he⟩ := Subfield.mem_map.1 h
    exact ⟨⟨c, hc⟩, he⟩
  choose A1v hA1v using hex
  have hA1n : ∀ a b, ‖A1v a b‖ ≤ 1 := fun a b => by
    have : ‖subfieldEmbedding Z K1 (A1v a b)‖ ≤ 1 := by rw [hA1v]; exact hA1 a b
    exact this
  set A1 : Matrix (Fin Z.F.m) (Fin Z.F.m) (normValuationSubring K1) := fun a b => ⟨A1v a b, mem_normValuationSubring_iff.2 (hA1n a b)⟩
  have hAM' : ∀ a l : Fin Z.F.m, ∑ b, A a b * ((M' b l : Z.K') : KK) =
      (σ (subfieldToAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1 (frameMatrix hM' a l)) : KK) := fun a l => hAM a l
  have hAM1 : A1.map (normValuationSubring K1).subtype * frameMatrix hM' = (frameMatrix hM').map τ := by
    refine Matrix.ext fun a l => subfieldEmbedding_injective Z K1 ?_
    rw [Matrix.map_apply, hτ, Matrix.mul_apply, map_sum, ← hAM' a l]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, Matrix.map_apply]
    change subfieldEmbedding Z K1 (A1v a b) * _ = _
    rw [hA1v]; rfl
  set Ab := A1.map (IsLocalRing.residue (normValuationSubring K1))
  have hAbar : (frameSetup Z θ g hm hg1 hg0 hgd K1 hK1 M' hM' hWi).residueMatrix (perfectSubfield_le_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1)
      A hAK1 hA1 = Ab.map (residueFieldEquiv Z θ g hm hg1 hg0 hgd K1 hK1 : Desingularization.NonarchimedeanAnalysis.NormResidueField K1 →+* _) := by
    refine Matrix.ext fun a b => Subtype.ext (Subtype.ext ?_)
    change residue (A a b) = residueFieldMap Z K1 (IsLocalRing.residue (normValuationSubring K1) (A1 a b))
    have : IsLocalRing.residue (normValuationSubring K1) (A1 a b) = residue (A1v a b) := (residue_eq_isLocalRing_residue (hA1n a b)).symm
    rw [this, residueFieldMap_residue Z K1 _ (hA1n a b)]; exact congrArg residue (hA1v a b).symm
  refine ⟨⟨fun a => ?_, fun a l hal => ?_⟩, fun G hG => ?_⟩
  · apply Subtype.ext; apply Subtype.ext
    change residue (A a a) = 1
    rw [← residue_one]
    exact (residue_eq_residue_iff (hA1 a a) (by rw [norm_one])).2 (hdiag a)
  · apply Subtype.ext; apply Subtype.ext
    change residue (A a l) = 0
    rw [hlow a l hal, residue_zero]
  · induction hG using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, ⟨Gb, hGb, rfl⟩, rfl⟩ := hx
      rw [MvPolynomial.map_id, hAbar, ← map_linearSubst]
      exact Submodule.subset_span ⟨_, ⟨linearSubst Ab Gb,
        linearSubst_mem_initialReductions Z θ g hm hg1 hg0 hgd K1 hK1 hσ τ hτ hM' A1 hAM1 Gb hGb, rfl⟩, MvPolynomial.map_id _⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [_root_.map_smul]; exact Submodule.smul_mem _ _ hx

end ResidueFieldFrameSetup

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
