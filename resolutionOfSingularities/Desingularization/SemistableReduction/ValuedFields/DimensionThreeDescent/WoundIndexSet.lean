import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.IntegerAutomorphism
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

noncomputable def indexSet : Set (MvPolynomial (Fin Z.F.m)
    ((mkScalar Z θ g hm hg1 hg0 hgd).residueField (span_le_kernel Z θ g hm hg1 hg0 hgd K1 hK1))) :=
  MvPolynomial.map (completionRamificationIndex Z θ g hm hg1 hg0 hgd K1 hK1 : residue K1 →+* _) '' Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction (submodule hM') (ideal Z K1)

theorem matrix_det : (submodule hM').det ≠ 0 := by
  refine det_ne_zero_of_lowerTriangular _ (fun a l h => Subtype.ext (hM'.2.1 a l h)) fun a h => ?_
  have e := congrArg Subtype.val h
  have e2 := hM'.1 a
  simp only at e2
  simp only [submodule, ZeroMemClass.coe_zero] at e
  rw [e2] at e
  exact (Z.F.diag a).2 e

theorem indexSet_bounded : BoundedDegree (indexSet Z θ g hm hg1 hg0 hgd K1 hK1 hM') := by
  obtain ⟨N, hN⟩ := bounded_reduction (submodule hM') (isUnit_iff_ne_zero.2 (matrix_det Z K1 hM')) (ideal Z K1) Z.N
    fun G hG => hG.1
  exact ⟨N, by rintro _ ⟨Gb, hGb, rfl⟩; exact (totalDegree_map_le _ _).trans (hN Gb hGb)⟩

end CompletionRamification

theorem isPullback_map {p : ℕ} {κ₁ κ₂ : Type u} [Field κ₁] [Field κ₂] (e : κ₁ ≃+* κ₂) {σ : Type}
    [Fintype σ] [DecidableEq σ] {v : σ → κ₁} (h : IsPullback p v) : IsPullback p (fun s => e (v s)) := by
  intro x
  obtain ⟨a, ha, huniq⟩ := h (e.symm x)
  refine ⟨fun I => e (a I), ?_, fun b hb => ?_⟩
  · have := congrArg e ha
    rw [RingEquiv.apply_symm_apply] at this
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_prod, map_pow]
    simp only [map_pow]
  · have hb' : e.symm x = ∑ I, (∏ s, v s ^ (I s : ℕ)) * (e.symm (b I)) ^ p := by
      rw [hb, map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, map_prod, map_pow]
      simp only [map_pow, RingEquiv.symm_apply_apply]
    have := huniq _ hb'
    funext I
    rw [← this]
    simp

namespace CompletionRamification
variable (Z : EndomorphismData p KK) (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
  (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) (K1 : Subfield Z.K')
  (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ})
  {M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K'} (hM' : IsFramedIn K1 (fun a => Z.F.M a a) M')
  (hWi : LiesWithin M' Z.F.M 1)

include hWi in
theorem isWound_indexSet (hTraceOfWound : traceOfWound.{u} p) (hPB : PullbackProperties.{u} p) (hW : IsWound (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction Z.F.M Z.F.I))
    (hθ₀ : Z.θ₀ ∈ K1) (hsep : IsSeparable Z.Kc θ) : IsWound (indexSet Z θ g hm hg1 hg0 hgd K1 hK1 hM') :=
  isWound_map _ _ (isWound_reduction_submodule hTraceOfWound hPB Z hW θ K1 hK1 hθ₀ hsep M' hM' hWi)

theorem exists_unit (hPB : PullbackProperties.{u} p) (hsep : IsSeparable Z.Kc θ) :
    ∃ u : Fin Z.e → (mkScalar Z θ g hm hg1 hg0 hgd).residueField (span_le_kernel Z θ g hm hg1 hg0 hgd K1 hK1), IsPullback p u := by
  have hle : Z.Kc ≤ K1 := hK1 ▸ le_sup_left
  have hopb := preimage_intermediate hPB Z θ K1 hK1 hle hsep
  exact ⟨_, isPullback_map (completionRamificationIndex Z θ g hm hg1 hg0 hgd K1 hK1) (isBounded_residue p hopb)⟩

end CompletionRamification

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
