import Desingularization.LogResolution.PolydiscSubstitutions.TaylorDifference
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows

lemma norm_coeff_X_le_one {σ : Type} {Q : Type u} [NormedField Q] (s : σ) (I : σ →₀ ℕ) :
    ‖coeff I (X s : MvPowerSeries σ Q)‖ ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

lemma coeffNormLeOne_substInrZero (j : ℕ) (Q : Type u) [NormedField Q] (s : Fin (j + 1) ⊕ Fin 1) : CoeffNormLeOne (substInrZero j Q s) := by
  intro I
  rcases s with s | s
  · exact norm_coeff_X_le_one s I
  · simp [substInrZero]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) [CharP Z.E.Q p] [hp : Fact p.Prime]
  (hT : ExistsUniqueTaylorMap.{u} p)

noncomputable def embeddedTaylorDifference (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorCoeffCoords Z hT (Z.ue (Sum.inl l)) - C (Z.E.i (Y.T.u l : P))

noncomputable def coeffTaylorDifferenceSumVar : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (coeffTaylorDifference Z hT) fun _ => X (Sum.inr 0)

noncomputable def embeddedTaylorDifferenceSumVar : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (embeddedTaylorDifference Z hT) fun _ => X (Sum.inr 0)

lemma norm_coeff_embeddedTaylorDifference_le_one (l : Fin (j + 1)) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (embeddedTaylorDifference Z hT l)‖ ≤ 1 := by
  have h := norm_coeff_taylorOfOrthonormalPBasis_sub_C_le hT Z.Kb Z.us Z.opb_s (Z.ue (Sum.inl l)) I
  rw [Z.ue_eq.1 l, Z.E.iso] at h
  exact h.trans (norm_baseCoords_le_one l)

lemma constantCoeff_coeffTaylorDifferenceSumVar (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (coeffTaylorDifferenceSumVar Z hT s) = 0 := by
  rcases s with s | s
  · exact constantCoeff_coeffTaylorDifference Z hT s
  · simp [coeffTaylorDifferenceSumVar]

lemma norm_coeff_coeffTaylorDifferenceSumVar_le_one (s : Fin (j + 1) ⊕ Fin 1) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (coeffTaylorDifferenceSumVar Z hT s)‖ ≤ 1 := by
  rcases s with s | s
  · exact norm_coeff_coeffTaylorDifference_le_one Z hT s I
  · exact norm_coeff_X_le_one _ I

lemma norm_coeff_embeddedTaylorDifferenceSumVar_le_one (s : Fin (j + 1) ⊕ Fin 1) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (embeddedTaylorDifferenceSumVar Z hT s)‖ ≤ 1 := by
  rcases s with s | s
  · exact norm_coeff_embeddedTaylorDifference_le_one Z hT s I
  · exact norm_coeff_X_le_one _ I

omit [CharP Z.E.Q p] hp in
lemma coeffBaseCoords_inr_zero : Z.us (Sum.inr 0) = Z.ue (Sum.inr 0) :=
  Subtype.ext ((Z.us_eq.2 0).trans (Z.ue_eq.2 0).symm)

theorem taylorEmbeddedCoords_eq_subst_taylorCoeffCoords (x : Z.Kb) : taylorEmbeddedCoords Z hT x = subst (coeffTaylorDifferenceSumVar Z hT) (taylorCoeffCoords Z hT x) := by
  have hA : HasSubst (coeffTaylorDifferenceSumVar Z hT) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_coeffTaylorDifferenceSumVar Z hT)
  have := ringHom_ext_of_pBasis (τ := Fin (j + 1) ⊕ Fin 1) p Z.us Z.opb_s.1 (taylorEmbeddedCoords Z hT)
    ((substAlgHom hA).toRingHom.comp (taylorCoeffCoords Z hT)) ?_ ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom] using congrArg (fun F => F x) this
  · rintro (l | a)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [taylorCoeffCoords, taylorOfOrthonormalPBasis_basis, subst_add hA, subst_C, subst_X hA]
      simp only [coeffTaylorDifferenceSumVar, Sum.elim_inl, coeffTaylorDifference]
      rw [Z.us_eq.1 l]
      ring
    · have ha : a = 0 := Subsingleton.elim _ _
      subst ha
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [taylorCoeffCoords, taylorOfOrthonormalPBasis_basis, subst_add hA, subst_C, subst_X hA, coeffBaseCoords_inr_zero, taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis]
      rfl
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_coeffTaylorDifferenceSumVar Z hT), taylorEmbeddedCoords, taylorCoeffCoords, constantCoeff_taylorOfOrthonormalPBasis, constantCoeff_taylorOfOrthonormalPBasis]

theorem subst_coeffTaylorDifferenceSumVar_embedded_eq_X (w : Fin (j + 1) ⊕ Fin 1) : subst (coeffTaylorDifferenceSumVar Z hT) (embeddedTaylorDifferenceSumVar Z hT w) = X w := by
  have hA : HasSubst (coeffTaylorDifferenceSumVar Z hT) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_coeffTaylorDifferenceSumVar Z hT)
  rcases w with l | a
  · have h := taylorEmbeddedCoords_eq_subst_taylorCoeffCoords Z hT (Z.ue (Sum.inl l))
    have h2 : taylorCoeffCoords Z hT (Z.ue (Sum.inl l)) = C (Z.E.i (Y.T.u l : P)) + embeddedTaylorDifference Z hT l := by
      rw [embeddedTaylorDifference]
      ring
    rw [h2, subst_add hA, subst_C, taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis, Z.ue_eq.1 l] at h
    simp only [embeddedTaylorDifferenceSumVar, Sum.elim_inl]
    exact (add_left_cancel h).symm
  · have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    simp only [embeddedTaylorDifferenceSumVar, Sum.elim_inr]
    rw [subst_X hA]
    rfl

theorem norm_jacobianAtOrigin_coeffTaylorDifferenceSumVar : ‖jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT)‖ = 1 := by
  have h := TranslationComposition.jacobianAtOrigin_subst (constantCoeff_coeffTaylorDifferenceSumVar Z hT) (embeddedTaylorDifferenceSumVar Z hT)
  have e : (fun a => subst (coeffTaylorDifferenceSumVar Z hT) (embeddedTaylorDifferenceSumVar Z hT a)) = fun a => X a := funext (subst_coeffTaylorDifferenceSumVar_embedded_eq_X Z hT)
  rw [e, jacobianAtOrigin_X] at h
  have h1 : ‖jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT)‖ ≤ 1 := by
    unfold jacobianAtOrigin
    exact Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.norm_det_le_one _ fun a b => norm_coeff_coeffTaylorDifferenceSumVar_le_one Z hT a _
  have h2 : ‖jacobianAtOrigin (embeddedTaylorDifferenceSumVar Z hT)‖ ≤ 1 := by
    unfold jacobianAtOrigin
    exact Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.norm_det_le_one _ fun a b => norm_coeff_embeddedTaylorDifferenceSumVar_le_one Z hT a _
  have h3 : 1 = ‖jacobianAtOrigin (embeddedTaylorDifferenceSumVar Z hT)‖ * ‖jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT)‖ := by rw [← norm_mul, ← h, norm_one]
  nlinarith [norm_nonneg (jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT)), norm_nonneg (jacobianAtOrigin (embeddedTaylorDifferenceSumVar Z hT))]

lemma coeff_single_one_taylorDifferenceAtZero (a b : Fin (j + 1)) :
    coeff (Finsupp.single b 1) (taylorDifferenceAtZero Z hT a) = coeff (Finsupp.single (Sum.inl b) 1) (coeffTaylorDifference Z hT a) := by
  rw [taylorDifferenceAtZero, coeff_single_one_subst (constantCoeff_substInrZero j Z.E.Q), Fintype.sum_sum_type]
  simp [substInrZero, coeff_X, Finsupp.single_left_inj (one_ne_zero (α := ℕ))]

theorem isAutFixingOrigin_taylorDifferenceAtZero : FiberSystems.IsAutFixingOrigin (taylorDifferenceAtZero Z hT) := by
  refine ⟨⟨fun m => ⟨fun I => ?_, ?_⟩, ?_⟩, fun m => ?_⟩
  · exact RestrictTaylor.norm_coeff_subst_le (coeffNormLeOne_substInrZero j Z.E.Q) (constantCoeff_substInrZero j Z.E.Q) (norm_coeff_coeffTaylorDifference_le_one Z hT m) I
  · rw [taylorDifferenceAtZero, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_substInrZero j Z.E.Q), constantCoeff_coeffTaylorDifference]
    simp
  · rw [TranslationComposition.constantCoeff_jacobian]
    have hF : ∀ b, coeffTaylorDifferenceSumVar Z hT (Sum.inr b) = X (Sum.inr b) := fun b => by
      have hb : b = 0 := Subsingleton.elim _ _
      subst hb
      rfl
    have e : jacobianAtOrigin (taylorDifferenceAtZero Z hT) = jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT) := by
      rw [jacobianAtOrigin_eq_det_of_apply_inr _ hF]
      unfold jacobianAtOrigin
      congr 1
      ext a b
      simp only [Matrix.of_apply, coeff_single_one_taylorDifferenceAtZero, coeffTaylorDifferenceSumVar, Sum.elim_inl]
    rw [e, norm_jacobianAtOrigin_coeffTaylorDifferenceSumVar]
  · rw [taylorDifferenceAtZero, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_substInrZero j Z.E.Q), constantCoeff_coeffTaylorDifference]

end
end Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
