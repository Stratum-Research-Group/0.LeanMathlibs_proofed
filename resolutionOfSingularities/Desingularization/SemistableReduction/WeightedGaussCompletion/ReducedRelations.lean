import Desingularization.SemistableReduction.WeightedGaussCompletion.RestrictValuationRing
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

noncomputable def reducedRelations : Set (MvPolynomial (Fin Z.F.m)
    ((simpleRootSetup Z θ g hm hg1 hg0 hgd).intermediateResidueField (perfectSubfield_le_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1))) :=
  MvPolynomial.map (residueFieldEquiv Z θ g hm hg1 hg0 hgd K1 hK1 : Desingularization.NonarchimedeanAnalysis.NormResidueField K1 →+* _) '' initialReductions (frameMatrix hM') (relations Z K1)

theorem det_frameMatrix_ne_zero : (frameMatrix hM').det ≠ 0 := by
  refine det_ne_zero_of_lowerTriangular _ (fun a l h => Subtype.ext (hM'.2.1 a l h)) fun a h => ?_
  have e := congrArg Subtype.val h
  have e2 := hM'.1 a; simp only at e2
  simp only [frameMatrix, ZeroMemClass.coe_zero] at e
  rw [e2] at e; exact (Z.F.diag a).2 e

theorem boundedTotalDegree_reducedRelations : BoundedTotalDegree (reducedRelations Z θ g hm hg1 hg0 hgd K1 hK1 hM') := by
  obtain ⟨N, hN⟩ := boundedTotalDegree_initialReductions (frameMatrix hM') (isUnit_iff_ne_zero.2 (det_frameMatrix_ne_zero Z K1 hM')) (relations Z K1) Z.N
    fun G hG => hG.1
  exact ⟨N, by rintro _ ⟨Gb, hGb, rfl⟩; exact (totalDegree_map_le _ _).trans (hN Gb hGb)⟩

end ResidueFieldFrameSetup

theorem isPBasis_map {p : ℕ} {κ₁ κ₂ : Type u} [Field κ₁] [Field κ₂] (e : κ₁ ≃+* κ₂) {σ : Type}
    [Fintype σ] [DecidableEq σ] {v : σ → κ₁} (h : IsPBasis p v) : IsPBasis p (fun s => e (v s)) := by
  intro x
  obtain ⟨a, ha, huniq⟩ := h (e.symm x)
  refine ⟨fun I => e (a I), ?_, fun b hb => ?_⟩
  · have := congrArg e ha
    rw [RingEquiv.apply_symm_apply] at this
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_prod, map_pow]; simp only [map_pow]
  · have hb' : e.symm x = ∑ I, (∏ s, v s ^ (I s : ℕ)) * (e.symm (b I)) ^ p := by
      rw [hb, map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, map_prod, map_pow]; simp only [map_pow, RingEquiv.symm_apply_apply]
    have := huniq _ hb'
    funext I
    rw [← this]; simp

namespace ResidueFieldFrameSetup
variable (Z : ReductionSetup p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
  (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})
  {M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K'} (hM' : IsLowerTriangularWithDiagIn K1 (fun a => Z.F.M a a) M')
  (hWi : MatrixDistLe M' Z.F.M 1)

include hWi in
theorem isWound_reducedRelations (hWoundInvariance : IsWoundInvariance.{u} p) (hPB : OrthonormalPBasisTransfer.{u} p) (hW : IsWound (initialReductions Z.F.M Z.F.I))
    (hθ₀ : Z.θ₀ ∈ K1) (hsep : IsSeparable Z.Kc θ) : IsWound (reducedRelations Z θ g hm hg1 hg0 hgd K1 hK1 hM') :=
  isWound_map_ringEquiv _ _ (isWound_reductions_adjoin_root hWoundInvariance hPB Z hW θ K1 hK1 hθ₀ hsep M' hM' hWi)

theorem exists_isPBasis (hPB : OrthonormalPBasisTransfer.{u} p) (hsep : IsSeparable Z.Kc θ) :
    ∃ u : Fin Z.e → (simpleRootSetup Z θ g hm hg1 hg0 hgd).intermediateResidueField (perfectSubfield_le_baseClosureAdjoinRoot Z θ g hm hg1 hg0 hgd K1 hK1), IsPBasis p u := by
  have hle : Z.Kc ≤ K1 := hK1 ▸ le_sup_left
  have hopb := isOrthonormalPBasis_extensionBasis_adjoin hPB Z θ K1 hK1 hle hsep
  exact ⟨_, isPBasis_map (residueFieldEquiv Z θ g hm hg1 hg0 hgd K1 hK1) (isPBasis_residue_basisInValuationRing p hopb)⟩

end ResidueFieldFrameSetup

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
