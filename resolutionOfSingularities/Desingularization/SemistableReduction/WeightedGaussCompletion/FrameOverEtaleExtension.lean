import Desingularization.SemistableReduction.WeightedGaussCompletion.FrameNearIdentity
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.SubfieldImageRadius

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem existsFrameOverEtaleExtension_of_distanceBoundOfWound {p : ℕ} [Fact p.Prime] (hDistanceBoundOfWound : UnipotentFrames.DistanceBoundOfWound.{u} p) (hTens : UnipotentFrames.TensorNormFromSeparable.{u} p)
    (hAmalgOrthoBasis : UnipotentFrames.AmalgamationPreservesOrthoPBasis.{u} p) (hD : UnipotentFrames.FrameDescendsFromImmediateExtension.{u} p) (hUn : SeparableSubextensionUnramified.{u} p) (hPB : OrthonormalPBasisTransfer.{u} p)
    (hLimitFrame : ExistsLimitFrameOfSphComplete.{u}) (hWoundInvariance : IsWoundInvariance.{u} p) (hNW : AlgClosedValuedFields.AdditivePolynomialDistReduction.{u} p) (hMI : AlgClosedValuedFields.ExistsMaximalImmediateExtension.{u}) :
    UnipotentFrames.ExistsFrameOverEtaleExtension.{u} p := by
  intro E Kb _ _ _ _ _ _ F T K'' Kc j e e' u'' s b θ₀ hwd hT hsph hP hu hus hTu hKc hsep hB
  obtain ⟨θ, g, hθ0, hmon, hco, hev, hder, hcl1, hsep1, happ⟩ :=
    exists_simpleRoot_generator_and_close_lowerTriangular_matrix hDistanceBoundOfWound hTens hUn hPB E Kb F T K'' Kc j e e' u'' s b θ₀ hwd hT hsph hP hu hus hTu hKc hsep hB
  have hle : Kc ⊔ Subfield.closure {θ₀} ≤ Kc ⊔ Subfield.closure {θ} :=
    sup_le le_sup_left (by rw [Subfield.closure_le, Set.singleton_subset_iff]; exact hθ0)
  have hB1 : ∀ x ∈ F.B, T x ∈ Kc ⊔ Subfield.closure {θ} := fun x hx => hle (hB x hx)
  obtain ⟨M', hM'⟩ := exists_frame_matrixDistLe_one hMI hLimitFrame hAmalgOrthoBasis hWoundInvariance hNW hD hPB E Kb F T K'' Kc j e e' u'' s b θ g hwd hT
    hsph hP hu hus hTu hKc hmon hco hev hder hcl1 hsep1 hB1 happ
  have hK''c : ∀ x ∈ K'', x ∈ Kc := fun x hx => by
    rw [← SetLike.mem_coe, hKc]
    exact subset_closure ((le_sup_left : K'' ≤ K'' ⊔ Subfield.closure (Set.range s)) hx)
  have hsc : ∀ i, s i ∈ Kc := fun i => by
    rw [← SetLike.mem_coe, hKc]
    exact subset_closure ((le_sup_right : Subfield.closure (Set.range s) ≤ K'' ⊔ _)
      (Subfield.subset_closure ⟨i, rfl⟩))
  have hlift : g ∈ Polynomial.lifts Kc.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have hn : g.coeff n ∈ Kc := by
      refine (sup_le (fun x hx => hK''c x hx) ?_ : K'' ⊔ Subfield.closure (Set.range s) ≤ Kc) (hco n).1
      rw [Subfield.closure_le]; rintro _ ⟨i, rfl⟩; exact hsc i
    exact ⟨⟨g.coeff n, hn⟩, rfl⟩
  obtain ⟨gc, hgc, -, hmc⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hmon
  refine ⟨θ, gc, Kc ⊔ Subfield.closure {θ}, rfl, hθ0, hmc, fun i => ?_, ?_, ?_, M', hM'⟩
  · show ‖((gc.coeff i : Kc) : Kb)‖ ≤ 1
    have : ((gc.coeff i : Kc) : Kb) = g.coeff i := by rw [← hgc, Polynomial.coeff_map]; rfl
    rw [this]; exact (hco i).2
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change (gc.map Kc.subtype).eval θ = 0
    rw [hgc]; exact hev
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change ‖((Polynomial.derivative gc).map Kc.subtype).eval θ‖ = 1
    rw [← Polynomial.derivative_map, hgc]; exact hder

end Desingularization.SemistableReduction.AdditivePolynomials
