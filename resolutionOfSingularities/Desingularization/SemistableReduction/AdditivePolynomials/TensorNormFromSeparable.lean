import Desingularization.SemistableReduction.AdditivePolynomials.UnitRegionDistance
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames MvPowerSeries Desingularization.SemistableReduction.AdditivePolynomials.TensorTransitionMatrix
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem tensorNormFromSeparable_of_existsTaylorMap {p : ℕ} [Fact p.Prime] (hOm : ExistsWeightedGaussCompletion.{u} p) (hTay : ExistsTaylorMap.{u} p)
    (hFI : TriangularFrameInvariance.{u} p) (hPB : OrthonormalPBasisTransfer.{u} p) (hCl : SeparableLocus.ClopenContainsSeparableLocus.{u} p) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) :
    UnipotentFrames.TensorNormFromSeparable.{u} p := by
  intro E Kb _ _ _ _ _ _ F T Kc e n b z hWin hT hKc hBP hz hzc hf
  obtain ⟨C₀, t₀, hC₀, ht₀, hW⟩ := (hasLinearDistanceBound_iff F e).mp hWin
  haveI : CharP Kb p := charP_of_injective_ringHom T.injective p
  obtain ⟨tay, htay0, htayz, htay, htayK⟩ := hTay Kb n (fun s => (z s : Kb)) hzc
  have hrep : ∀ x ∈ Kc, ∃ a : (Fin n → Fin p) → Kb, (∀ I, a I ∈ Kc) ∧
      x = ∑ I, (∏ s, (z s : Kb) ^ (I s : ℕ)) * a I ^ p := by
    intro x hx
    obtain ⟨a, ha⟩ := hz.1 ⟨x, hx⟩
    refine ⟨fun I => (a I : Kb), fun I => (a I).2, ?_⟩
    have := congrArg (fun y : Kc => (y : Kb)) ha
    simpa using this
  let S : TensorWindowData p E Kb Kc n :=
    { F := F, e := e, C₀ := C₀, t₀ := t₀, hC₀ := hC₀, ht₀ := ht₀, hW := hW, T := T,
      hT := hT, embedding_mem_of_mem := hBP, z := fun s => (z s : Kb), hz := hzc, b := b, hf := hf, taylor := tay,
      htay := htay, htay0 := htay0, htayz := htayz,
      hK := fun x hx I Ω _ ι₁ ι₂ hag => htayK Kc (fun s => (z s).2) hrep x hx I Ω ι₁ ι₂ hag }
  haveI : CompleteSpace Kc := hKc.completeSpace_coe
  haveI : CharP Kc p := Kc.subtype.charP Subtype.val_injective p
  haveI : IsUltrametricDist Kc :=
    ⟨fun x y w => IsUltrametricDist.dist_triangle_max (x : Kb) (y : Kb) (w : Kb)⟩
  letI iNA : NormedAlgebra Kc Kb :=
    { (inferInstance : Algebra Kc Kb) with
      norm_smul_le := fun c x => by rw [Algebra.smul_def, norm_mul]; exact le_rfl }
  have hfull : ∀ r : ℝ, 0 ≤ r → ∃ c : Kc, ‖c‖ = r := by
    intro r hr
    obtain ⟨x, hxP, hxr⟩ := F.onto r hr
    exact ⟨⟨T x, hBP x (Or.inr hxP)⟩, by show ‖T x‖ = r; rw [hT, hxr]⟩
  have hclo := S.isClopen_unitRegion hOm hAmb
  have e : (fun t : Kb ⊗[Kc] Kb => ‖Algebra.TensorProduct.lmul' (S := Kb) Kc t‖) =
      fun t => ‖tensorProductLift Kc (RingHom.id Kb) (RingHom.id Kb) (fun _ _ => rfl) t‖ := by
    funext t
    congr 1
  have hdiag : (fun t : Kb ⊗[Kc] Kb => ‖Algebra.TensorProduct.lmul' (S := Kb) Kc t‖) ∈ S.unitRegion := by
    rw [e]; exact S.norm_tensorProductLift_id_mem_unitRegion
  obtain ⟨s, hs, hsU⟩ := hCl Kc Kb S.unitRegion hfull hclo hdiag
  obtain ⟨θ, hθ, hsK1, hsepK1⟩ := exists_isSeparable_primitive_element_of_finset Kc s hs
  refine ⟨θ, Kc ⊔ Subfield.closure {θ}, hθ, rfl, fun ρ hρ => ?_⟩
  have hle : Kc ≤ Kc ⊔ Subfield.closure {θ} := le_sup_left
  have hz1 := hPB.2.1 Kb Kc (Kc ⊔ Subfield.closure {θ}) n z hle hz hzc hsepK1
  exact hFI Kb (Kc ⊔ Subfield.closure {θ}) n S.F.m (fun s => ⟨z s, hle (z s).2⟩) S.mappedMatrix hz1 hzc
    (fun a => ⟨hle (hBP _ (Or.inr (F.diag a).1)), (map_ne_zero T).mpr (F.diag a).2⟩)
    (fun a l h => by simp [TensorWindowData.mappedMatrix, S, F.tri a l h])
    (by
      intro Ω _ _ ι₁ ι₂ hiso hag
      have hagc : ∀ y ∈ Kc, ι₁ y = ι₂ y := fun y hy => hag y (hle hy)
      apply S.matrixDistLe_of_mem_unitRegion ι₁ ι₂ hagc
      apply hsU _ (norm_tensorProductLift_mem_tensorSpectrum Kc ι₁ ι₂ (fun x => (hiso x).1) (fun x => (hiso x).2) hagc)
      intro a ha
      show ‖tensorProductLift Kc ι₁ ι₂ hagc (a ⊗ₜ 1 - 1 ⊗ₜ a)‖ = 0
      rw [map_sub, tensorProductLift_tmul, tensorProductLift_tmul, map_one, map_one, mul_one, one_mul, hag a (hsK1 a ha),
        sub_self, norm_zero])
    ρ hρ

end Desingularization.SemistableReduction.AdditivePolynomials
