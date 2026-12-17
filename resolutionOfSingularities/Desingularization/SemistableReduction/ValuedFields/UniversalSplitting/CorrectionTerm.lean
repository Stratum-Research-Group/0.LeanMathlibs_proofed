import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.CoordinateChange
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.StandardCoordinates
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} (Z : InitialData W) [CharP Z.E.Q p] [hp : Fact p.Prime]
  (hT : taylorExpansion.{u} p)

noncomputable def theta (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  TaylorExtension Z hT (Z.us (Sum.inl l)) - C (Z.κ (Y.T.u l))

noncomputable def chi (l : Fin (j + 1)) : series (j + 1) Z.E.Q := subst (initialExceptionalDivisor j Z.E.Q) (theta Z hT l)

omit [CharP Z.E.Q p] in
lemma unitPart_le (l : Fin (j + 1)) : ‖(Y.T.u l : P)‖ ≤ 1 :=
  (Y.T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 l

lemma correctionTerm_const (l : Fin (j + 1)) : MvPowerSeries.constantCoeff (theta Z hT l) = 0 := by
  rw [theta, map_sub, TaylorExtension, coordinateExpansion_const, constantCoeff_C, Z.us_eq.1 l, sub_self]

lemma correctionTerm_le (l : Fin (j + 1)) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (theta Z hT l)‖ ≤ 1 := by
  have h := coordinateExpansion_sub_le hT Z.Kb Z.ue Z.opb_e (Z.us (Sum.inl l)) I
  rw [Z.us_eq.1 l, Z.κ_iso] at h
  exact h.trans (unitPart_le l)

section
variable {tt : Fin (j + 1) → Y.T.K'} (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
  (htay : ∀ m, Y.tay' (tt m) = Y.β' m)
  (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial tt I * c I ^ p)
include htt htay hdec

theorem correctionTerm_eq (l : Fin (j + 1)) : theta Z hT l = subst (phi Z) (chi Z hT l) := by
  have hρ : HasSubst (rho Z) := hasSubst_zero (restriction_const Z)
  have hΦ : HasSubst (phi Z) := hasSubst_zero (coordinateChange_const Z)
  rw [chi, subst_comp_subst_apply (hasSubst_zero (errorSeries_const j Z.E.Q)) hΦ]
  have e : (fun s => subst (phi Z) (initialExceptionalDivisor j Z.E.Q s)) = rho Z := by
    funext s
    rcases s with s | s
    · simp only [initialExceptionalDivisor, Sum.elim_inl, rho]; rw [subst_X hΦ]
    · simp only [initialExceptionalDivisor, Sum.elim_inr, rho]; rw [← coe_substAlgHom hΦ, map_zero]
  rw [e]
  have hk : compositumField Z (Y.T.u l) = Z.us (Sum.inl l) := Subtype.ext (Z.us_eq.1 l).symm
  have h := truncation_thirdCoord_eq_self Z hT htt htay hdec (Y.T.u l)
  rw [hk] at h
  rw [theta, subst_sub hρ, subst_C, ← h]

end

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.StandardCoordinates
