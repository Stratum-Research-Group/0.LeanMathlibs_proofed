import Desingularization.SemistableReduction.DerivationLifting.TaylorDifferenceAtLastZero
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.LastVariableCoordinates
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs

lemma norm_coeff_X_le {σ : Type} {Q : Type u} [NormedField Q] (s : σ) (I : σ →₀ ℕ) :
    ‖coeff I (X s : MvPowerSeries σ Q)‖ ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

lemma coeffsNormLeOne_lastVariableZeroSubst (j : ℕ) (Q : Type u) [NormedField Q] (s : Fin (j + 1) ⊕ Fin 1) : CoeffsNormLeOne (lastVariableZeroSubst j Q s) := by
  intro I
  rcases s with s | s
  · exact norm_coeff_X_le s I
  · simp [lastVariableZeroSubst]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) [CharP Z.E.Q p] [hp : Fact p.Prime]
  (hT : ExistsUniqueTaylorMap.{u} p)

noncomputable def coeffTaylorEmbeddedCoordsSubConst (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorCoeffBase Z hT (Z.ue (Sum.inl l)) - C (Z.E.i (Y.T.u l : P))

noncomputable def embeddedTaylorCoeffCoordsWithLast : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (embeddedTaylorCoeffCoordsSubConst Z hT) fun _ => X (Sum.inr 0)

noncomputable def coeffTaylorEmbeddedCoordsWithLast : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (coeffTaylorEmbeddedCoordsSubConst Z hT) fun _ => X (Sum.inr 0)

lemma norm_coeff_coeffTaylorEmbeddedCoordsSubConst_le (l : Fin (j + 1)) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (coeffTaylorEmbeddedCoordsSubConst Z hT l)‖ ≤ 1 := by
  have h := norm_coeff_taylorOfPBasis_sub_C_le hT Z.Kb Z.us Z.opb_s (Z.ue (Sum.inl l)) I
  rw [Z.ue_eq.1 l, Z.E.iso] at h
  exact h.trans (norm_baseCoords_le_one l)

lemma constantCoeff_embeddedTaylorCoeffCoordsWithLast (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (embeddedTaylorCoeffCoordsWithLast Z hT s) = 0 := by
  rcases s with s | s
  · exact constantCoeff_embeddedTaylorCoeffCoordsSubConst Z hT s
  · simp [embeddedTaylorCoeffCoordsWithLast]

lemma norm_coeff_embeddedTaylorCoeffCoordsWithLast_le (s : Fin (j + 1) ⊕ Fin 1) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (embeddedTaylorCoeffCoordsWithLast Z hT s)‖ ≤ 1 := by
  rcases s with s | s
  · exact norm_coeff_embeddedTaylorCoeffCoordsSubConst_le Z hT s I
  · exact norm_coeff_X_le _ I

lemma norm_coeff_coeffTaylorEmbeddedCoordsWithLast_le (s : Fin (j + 1) ⊕ Fin 1) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (coeffTaylorEmbeddedCoordsWithLast Z hT s)‖ ≤ 1 := by
  rcases s with s | s
  · exact norm_coeff_coeffTaylorEmbeddedCoordsSubConst_le Z hT s I
  · exact norm_coeff_X_le _ I

omit [CharP Z.E.Q p] hp in
lemma coeffBaseCoords_inr_eq_embeddedBaseCoords : Z.us (Sum.inr 0) = Z.ue (Sum.inr 0) :=
  Subtype.ext ((Z.us_eq.2 0).trans (Z.ue_eq.2 0).symm)

theorem taylorEmbeddedBase_eq_subst_taylorCoeffBase (x : Z.Kb) : taylorEmbeddedBase Z hT x = subst (embeddedTaylorCoeffCoordsWithLast Z hT) (taylorCoeffBase Z hT x) := by
  have hA : HasSubst (embeddedTaylorCoeffCoordsWithLast Z hT) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_embeddedTaylorCoeffCoordsWithLast Z hT)
  have := ringHom_ext_of_pBasis (τ := Fin (j + 1) ⊕ Fin 1) p Z.us Z.opb_s.1 (taylorEmbeddedBase Z hT)
    ((substAlgHom hA).toRingHom.comp (taylorCoeffBase Z hT)) ?_ ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom] using congrArg (fun F => F x) this
  · rintro (l | a)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [taylorCoeffBase, taylorOfPBasis_apply_coord, subst_add hA, subst_C, subst_X hA]
      simp only [embeddedTaylorCoeffCoordsWithLast, Sum.elim_inl, embeddedTaylorCoeffCoordsSubConst]
      rw [Z.us_eq.1 l]
      ring
    · have ha : a = 0 := Subsingleton.elim _ _
      subst ha
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [taylorCoeffBase, taylorOfPBasis_apply_coord, subst_add hA, subst_C, subst_X hA, coeffBaseCoords_inr_eq_embeddedBaseCoords, taylorEmbeddedBase, taylorOfPBasis_apply_coord]
      rfl
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_embeddedTaylorCoeffCoordsWithLast Z hT), taylorEmbeddedBase, taylorCoeffBase, constantCoeff_taylorOfPBasis, constantCoeff_taylorOfPBasis]

theorem subst_coeffTaylorEmbeddedCoordsWithLast_eq_X (w : Fin (j + 1) ⊕ Fin 1) : subst (embeddedTaylorCoeffCoordsWithLast Z hT) (coeffTaylorEmbeddedCoordsWithLast Z hT w) = X w := by
  have hA : HasSubst (embeddedTaylorCoeffCoordsWithLast Z hT) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_embeddedTaylorCoeffCoordsWithLast Z hT)
  rcases w with l | a
  · have h := taylorEmbeddedBase_eq_subst_taylorCoeffBase Z hT (Z.ue (Sum.inl l))
    have h2 : taylorCoeffBase Z hT (Z.ue (Sum.inl l)) = C (Z.E.i (Y.T.u l : P)) + coeffTaylorEmbeddedCoordsSubConst Z hT l := by
      rw [coeffTaylorEmbeddedCoordsSubConst]
      ring
    rw [h2, subst_add hA, subst_C, taylorEmbeddedBase, taylorOfPBasis_apply_coord, Z.ue_eq.1 l] at h
    simp only [coeffTaylorEmbeddedCoordsWithLast, Sum.elim_inl]
    exact (add_left_cancel h).symm
  · have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    simp only [coeffTaylorEmbeddedCoordsWithLast, Sum.elim_inr]
    rw [subst_X hA]
    rfl

theorem norm_jacobianAtOrigin_embeddedTaylorCoeffCoordsWithLast : ‖jacobianAtOrigin (embeddedTaylorCoeffCoordsWithLast Z hT)‖ = 1 := by
  have h := TateAlgebraEvaluation.jacobianAtOrigin_subst (constantCoeff_embeddedTaylorCoeffCoordsWithLast Z hT) (coeffTaylorEmbeddedCoordsWithLast Z hT)
  have e : (fun a => subst (embeddedTaylorCoeffCoordsWithLast Z hT) (coeffTaylorEmbeddedCoordsWithLast Z hT a)) = fun a => X a := funext (subst_coeffTaylorEmbeddedCoordsWithLast_eq_X Z hT)
  rw [e, jacobianAtOrigin_X] at h
  have h1 : ‖jacobianAtOrigin (embeddedTaylorCoeffCoordsWithLast Z hT)‖ ≤ 1 := by
    unfold jacobianAtOrigin
    exact Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.norm_det_le_one _ fun a b => norm_coeff_embeddedTaylorCoeffCoordsWithLast_le Z hT a _
  have h2 : ‖jacobianAtOrigin (coeffTaylorEmbeddedCoordsWithLast Z hT)‖ ≤ 1 := by
    unfold jacobianAtOrigin
    exact Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.norm_det_le_one _ fun a b => norm_coeff_coeffTaylorEmbeddedCoordsWithLast_le Z hT a _
  have h3 : 1 = ‖jacobianAtOrigin (coeffTaylorEmbeddedCoordsWithLast Z hT)‖ * ‖jacobianAtOrigin (embeddedTaylorCoeffCoordsWithLast Z hT)‖ := by rw [← norm_mul, ← h, norm_one]
  nlinarith [norm_nonneg (jacobianAtOrigin (embeddedTaylorCoeffCoordsWithLast Z hT)), norm_nonneg (jacobianAtOrigin (coeffTaylorEmbeddedCoordsWithLast Z hT))]

lemma coeff_single_one_coeffTaylorDiffAtLastZero (a b : Fin (j + 1)) :
    coeff (Finsupp.single b 1) (coeffTaylorDiffAtLastZero Z hT a) = coeff (Finsupp.single (Sum.inl b) 1) (embeddedTaylorCoeffCoordsSubConst Z hT a) := by
  rw [coeffTaylorDiffAtLastZero, coeff_single_one_subst (constantCoeff_lastVariableZeroSubst j Z.E.Q), Fintype.sum_sum_type]
  simp [lastVariableZeroSubst, coeff_X, Finsupp.single_left_inj (one_ne_zero (α := ℕ))]

theorem isAutFixingOrigin_coeffTaylorDiffAtLastZero : UniversalPolydiscs.IsAutFixingOrigin (coeffTaylorDiffAtLastZero Z hT) := by
  refine ⟨⟨fun m => ⟨fun I => ?_, ?_⟩, ?_⟩, fun m => ?_⟩
  · exact RestrictedSeries.norm_coeff_subst_le (coeffsNormLeOne_lastVariableZeroSubst j Z.E.Q) (constantCoeff_lastVariableZeroSubst j Z.E.Q) (norm_coeff_embeddedTaylorCoeffCoordsSubConst_le Z hT m) I
  · rw [coeffTaylorDiffAtLastZero, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_lastVariableZeroSubst j Z.E.Q), constantCoeff_embeddedTaylorCoeffCoordsSubConst]
    simp
  · rw [TateAlgebraEvaluation.constantCoeff_jacobian]
    have hF : ∀ b, embeddedTaylorCoeffCoordsWithLast Z hT (Sum.inr b) = X (Sum.inr b) := fun b => by
      have hb : b = 0 := Subsingleton.elim _ _
      subst hb
      rfl
    have e : jacobianAtOrigin (coeffTaylorDiffAtLastZero Z hT) = jacobianAtOrigin (embeddedTaylorCoeffCoordsWithLast Z hT) := by
      rw [jacobianAtOrigin_eq_det_of_fixes_inr _ hF]
      unfold jacobianAtOrigin
      congr 1
      ext a b
      simp only [Matrix.of_apply, coeff_single_one_coeffTaylorDiffAtLastZero, embeddedTaylorCoeffCoordsWithLast, Sum.elim_inl]
    rw [e, norm_jacobianAtOrigin_embeddedTaylorCoeffCoordsWithLast]
  · rw [coeffTaylorDiffAtLastZero, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_lastVariableZeroSubst j Z.E.Q), constantCoeff_embeddedTaylorCoeffCoordsSubConst]

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.LastVariableCoordinates
