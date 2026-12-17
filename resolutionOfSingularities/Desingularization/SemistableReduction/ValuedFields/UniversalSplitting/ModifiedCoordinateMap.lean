import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.CorrectionTerm
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.StandardCoordinates
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting

lemma norm_coeff_X_le {σ : Type} {Q : Type u} [NormedField Q] (s : σ) (I : σ →₀ ℕ) :
    ‖coeff I (X s : MvPowerSeries σ Q)‖ ≤ 1 := by
  classical
  rw [coeff_X]; split_ifs <;> simp

lemma errorSeries_isIntegral (j : ℕ) (Q : Type u) [NormedField Q] (s : Fin (j + 1) ⊕ Fin 1) : IntegralityCondition (initialExceptionalDivisor j Q s) := by
  intro I
  rcases s with s | s
  · exact norm_coeff_X_le s I
  · simp [initialExceptionalDivisor]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} (Z : InitialData W) [CharP Z.E.Q p] [hp : Fact p.Prime]
  (hT : taylorExpansion.{u} p)

noncomputable def thetaBaseChange (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  TaylorSeries Z hT (Z.ue (Sum.inl l)) - C (Z.E.i (Y.T.u l : P))

noncomputable def coordinateAlgebra : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (theta Z hT) fun _ => X (Sum.inr 0)

noncomputable def baseChangeCoordinateAlgebra : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (thetaBaseChange Z hT) fun _ => X (Sum.inr 0)

lemma modifiedCorrectionTerm_le (l : Fin (j + 1)) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (thetaBaseChange Z hT l)‖ ≤ 1 := by
  have h := coordinateExpansion_sub_le hT Z.Kb Z.us Z.opb_s (Z.ue (Sum.inl l)) I
  rw [Z.ue_eq.1 l, Z.E.iso] at h
  exact h.trans (unitPart_le l)

lemma coordMap_const (s : Fin (j + 1) ⊕ Fin 1) : MvPowerSeries.constantCoeff (coordinateAlgebra Z hT s) = 0 := by
  rcases s with s | s
  · exact correctionTerm_const Z hT s
  · simp [coordinateAlgebra]

lemma coordMap_le (s : Fin (j + 1) ⊕ Fin 1) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (coordinateAlgebra Z hT s)‖ ≤ 1 := by
  rcases s with s | s
  · exact correctionTerm_le Z hT s I
  · exact norm_coeff_X_le _ I

lemma modifiedCoordMap_le (s : Fin (j + 1) ⊕ Fin 1) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (baseChangeCoordinateAlgebra Z hT s)‖ ≤ 1 := by
  rcases s with s | s
  · exact modifiedCorrectionTerm_le Z hT s I
  · exact norm_coeff_X_le _ I

omit [CharP Z.E.Q p] hp in
lemma initialCoeff_eq : Z.us (Sum.inr 0) = Z.ue (Sum.inr 0) :=
  Subtype.ext ((Z.us_eq.2 0).trans (Z.ue_eq.2 0).symm)

theorem truncation_parameterShift (x : Z.Kb) : TaylorExtension Z hT x = subst (coordinateAlgebra Z hT) (TaylorSeries Z hT x) := by
  have hA : HasSubst (coordinateAlgebra Z hT) := hasSubst_zero (coordMap_const Z hT)
  have := eq_of_pBasis (τ := Fin (j + 1) ⊕ Fin 1) p Z.us Z.opb_s.1 (TaylorExtension Z hT)
    ((substAlgHom hA).toRingHom.comp (TaylorSeries Z hT)) ?_ ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom] using congrArg (fun F => F x) this
  · rintro (l | a)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [TaylorSeries, coordinateExpansion_generator, subst_add hA, subst_C, subst_X hA]
      simp only [coordinateAlgebra, Sum.elim_inl, theta]
      rw [Z.us_eq.1 l]; ring
    · have ha : a = 0 := Subsingleton.elim _ _
      subst ha
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [TaylorSeries, coordinateExpansion_generator, subst_add hA, subst_C, subst_X hA, initialCoeff_eq, TaylorExtension, coordinateExpansion_generator]
      rfl
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [constantCoeff_subst_zero (coordMap_const Z hT), TaylorExtension, TaylorSeries, coordinateExpansion_const, coordinateExpansion_const]

theorem coordMap_eq_modifiedCoordMap (w : Fin (j + 1) ⊕ Fin 1) : subst (coordinateAlgebra Z hT) (baseChangeCoordinateAlgebra Z hT w) = X w := by
  have hA : HasSubst (coordinateAlgebra Z hT) := hasSubst_zero (coordMap_const Z hT)
  rcases w with l | a
  · have h := truncation_parameterShift Z hT (Z.ue (Sum.inl l))
    have h2 : TaylorSeries Z hT (Z.ue (Sum.inl l)) = C (Z.E.i (Y.T.u l : P)) + thetaBaseChange Z hT l := by
      rw [thetaBaseChange]; ring
    rw [h2, subst_add hA, subst_C, TaylorExtension, coordinateExpansion_generator, Z.ue_eq.1 l] at h
    simp only [baseChangeCoordinateAlgebra, Sum.elim_inl]
    exact (add_left_cancel h).symm
  · have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    simp only [baseChangeCoordinateAlgebra, Sum.elim_inr]
    rw [subst_X hA]
    rfl

theorem coordMap_linear : ‖linearPart (coordinateAlgebra Z hT)‖ = 1 := by
  have h := HullPoints.linearPart_subst (coordMap_const Z hT) (baseChangeCoordinateAlgebra Z hT)
  have e : (fun a => subst (coordinateAlgebra Z hT) (baseChangeCoordinateAlgebra Z hT a)) = fun a => X a := funext (coordMap_eq_modifiedCoordMap Z hT)
  rw [e, linearPart_X] at h
  have h1 : ‖linearPart (coordinateAlgebra Z hT)‖ ≤ 1 := by
    unfold linearPart; exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton.norm_det_le_one _ fun a b => coordMap_le Z hT a _
  have h2 : ‖linearPart (baseChangeCoordinateAlgebra Z hT)‖ ≤ 1 := by
    unfold linearPart; exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton.norm_det_le_one _ fun a b => modifiedCoordMap_le Z hT a _
  have h3 : 1 = ‖linearPart (baseChangeCoordinateAlgebra Z hT)‖ * ‖linearPart (coordinateAlgebra Z hT)‖ := by rw [← norm_mul, ← h, norm_one]
  nlinarith [norm_nonneg (linearPart (coordinateAlgebra Z hT)), norm_nonneg (linearPart (baseChangeCoordinateAlgebra Z hT))]

lemma twist_eq_linear (a b : Fin (j + 1)) :
    coeff (Finsupp.single b 1) (chi Z hT a) = coeff (Finsupp.single (Sum.inl b) 1) (theta Z hT a) := by
  rw [chi, coeff_one_subst (errorSeries_const j Z.E.Q), Fintype.sum_sum_type]
  simp [initialExceptionalDivisor, coeff_X, Finsupp.single_left_inj (one_ne_zero (α := ℕ))]

theorem initialAutomorphism_twist : HullDynamics.autIdentityComponent (chi Z hT) := by
  refine ⟨⟨fun m => ⟨fun I => ?_, ?_⟩, ?_⟩, fun m => ?_⟩
  · exact TaylorPoints.coeff_subst_le (errorSeries_isIntegral j Z.E.Q) (errorSeries_const j Z.E.Q) (correctionTerm_le Z hT m) I
  · rw [chi, constantCoeff_subst_zero (errorSeries_const j Z.E.Q), correctionTerm_const]; simp
  · rw [HullPoints.constantCoeff_jacobian]
    have hF : ∀ b, coordinateAlgebra Z hT (Sum.inr b) = X (Sum.inr b) := fun b => by
      have hb : b = 0 := Subsingleton.elim _ _
      subst hb; rfl
    have e : linearPart (chi Z hT) = linearPart (coordinateAlgebra Z hT) := by
      rw [linearPart_elimination _ hF]
      unfold linearPart
      congr 1
      ext a b
      simp only [Matrix.of_apply, twist_eq_linear, coordinateAlgebra, Sum.elim_inl]
    rw [e, coordMap_linear]
  · rw [chi, constantCoeff_subst_zero (errorSeries_const j Z.E.Q), correctionTerm_const]

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.StandardCoordinates
