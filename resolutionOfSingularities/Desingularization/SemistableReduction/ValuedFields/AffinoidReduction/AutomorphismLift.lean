import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.JacobianDeterminantGenerators
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SeparatingTranscendenceBasis
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.FrobeniusSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange

section
variable {R : Type u} [CommRing R] {n : ℕ}

noncomputable def inlMap (J : Fin n ⊕ Fin 0 →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => J (Sum.inl m)

lemma mapDomain_restrictInl (J : Fin n ⊕ Fin 0 →₀ ℕ) : Finsupp.mapDomain Sum.inl (inlMap J) = J := by
  ext x
  rcases x with m | z
  · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]; rfl
  · exact z.elim0

lemma coeff_subst_inl_zero (f : MvPowerSeries (Fin n) R) (J : Fin n ⊕ Fin 0 →₀ ℕ) :
    coeff J (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) R)) f) = coeff (inlMap J) f := by
  conv_lhs => rw [← mapDomain_restrictInl J]
  exact Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TensorApproximation.coeff_subst_inl f (inlMap J)

lemma restrictInl_zero : inlMap (0 : Fin n ⊕ Fin 0 →₀ ℕ) = 0 := by ext; rfl

lemma restrictInl_single (m : Fin n) : inlMap (Finsupp.single (Sum.inl m : Fin n ⊕ Fin 0) 1) = Finsupp.single m 1 := by
  ext m'; simp [inlMap, Finsupp.single_apply]

lemma hasSubst_inl : HasSubst (fun m : Fin n => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) R)) :=
  hasSubst_of_constantCoeff_zero (fun m => by simp)

end

section
variable {k K Q₀ Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q₀] [IsUltrametricDist Q₀]
  [Algebra k Q₀] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] {p n : ℕ}

theorem exists_automorphism_lift (hV : valuationCompatibleFiber k p) (hFV : fiberVolume k p) (hE : LargeAction k Q₀) (hQ : LargeAction k Q)
    (t : Fin n → K) (ht : IsSeparatingBasis k t) (η : K →ₐ[k] Q₀) (Φ : K →ₐ[k] series n Q₀) (hΦ : IsValuationCompatible p η Φ)
    (i : Q₀ →ₐ[k] Q) (hi : iso i) (g : Q ≃ₐ[k] Q) (hg : iso g) (hgη : ∀ h, g (i (η h)) = i (η h)) :
    ∃ τ' : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) Q, (∀ m, IntegralityCondition (τ' m) ∧ constantCoeff (τ' m) = 0) ∧
      (∀ h, subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) Q)) (map (i : Q₀ →+* Q) (Φ h)) =
        subst τ' (map (g : Q →+* Q) (map (i : Q₀ →+* Q) (Φ h)))) ∧
      ‖(Matrix.of fun l m : Fin n => coeff (Finsupp.single (Sum.inl m) 1) (τ' l)).det‖ = 1 := by
  classical
  have hR := Desingularization.SemistableReduction.RegularModels.HullDynamics.FirstOrderDerivations.isSeparable_bot t ht
  have hF0 : IsFibration ⊥ t η Φ := (hV K Q₀ n η Φ hΦ).1 t ht
  obtain ⟨Φ1, hΦ1, hF1⟩ := (hFV K Q₀ n ⊥ t η Φ hE hR hF0).1 Q i hi
  let Φg : K →ₐ[k] series n Q := (mapAlgHom (g : Q →ₐ[k] Q)).comp Φ1
  have hΦg : ∀ h, Φg h = map (g : Q →+* Q) (Φ1 h) := fun h => rfl
  have hctr : IsContraction ⊥ (i.comp η) Φg := by
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · rw [hΦg, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        hF1.ctr.const h]
      exact hgη h
    · rw [hΦg, coeff_map]
      exact (hg _).trans_le (hF1.ctr.contr h I)
    · rw [hΦg, hF1.ctr.cst b hb, map_C]
      exact congrArg C (hgη b)
  have hlin : Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun a => Φg (t a)) = g (Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Φ1 (t a)) := by
    unfold Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart
    change _ = (g : Q →+* Q) _
    rw [RingHom.map_det]
    congr 1
  have hFg : IsFibration ⊥ t (i.comp η) Φg :=
    ((hFV K Q n ⊥ t (i.comp η) Φ1 hQ hR hF1).2.2.1 Φg hctr).2 (by rw [hlin]; exact (hg _).symm.le)
  let Ψ2 : K →ₐ[k] MvPowerSeries (Fin n ⊕ Fin 0) Q :=
    ((substAlgHom (hasSubst_inl (R := Q) (n := n))).restrictScalars k).comp Φ1
  have hΨ2 : ∀ h, Ψ2 h = subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) Q)) (Φ1 h) :=
    fun h => by simp [Ψ2]
  have hctr2 : IsContraction ⊥ ((AlgHom.id k Q).comp (i.comp η)) Ψ2 := by
    rw [AlgHom.id_comp]
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · rw [hΨ2, ← coeff_zero_eq_constantCoeff_apply, coeff_subst_inl_zero, restrictInl_zero,
        coeff_zero_eq_constantCoeff_apply]
      exact hF1.ctr.const h
    · rw [hΨ2, coeff_subst_inl_zero]; exact hF1.ctr.contr h _
    · rw [hΨ2, hF1.ctr.cst b hb, subst_C]
  obtain ⟨τ', hτ', hτe⟩ := hFg.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin n ⊕ Fin 0) Ψ2 hctr2
  have hτe' : ∀ h, Ψ2 h = subst τ' (Φg h) := fun h => by rw [hτe h]; congr 1
  refine ⟨τ', hτ', fun h => ?_, ?_⟩
  · rw [← hΦ1 h, ← hΨ2, hτe' h]; rfl
  · have hτ1 : ∀ c, order 1 (τ' c) := fun c => order_eq_one_iff.2 (hτ' c).2
    have hmat : (Matrix.of fun a m : Fin n => coeff (Finsupp.single m 1) (Φ1 (t a))) =
        (Matrix.of fun a c : Fin n => coeff (Finsupp.single c 1) (Φg (t a))) *
          Matrix.of fun l m : Fin n => coeff (Finsupp.single (Sum.inl m) 1) (τ' l) := by
      ext a m
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have e1 := coeff_single_subst hτ1 (Φg (t a)) (Sum.inl m)
      rw [← hτe', hΨ2, coeff_subst_inl_zero, restrictInl_single] at e1
      exact e1
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul] at hdet
    have h1 : ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Φ1 (t a)‖ ≠ 0 := norm_ne_zero_iff.2 hF1.et
    have h2 : ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Φg (t a)‖ = ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Φ1 (t a)‖ := by
      rw [hlin]; exact hg _
    have h3 := congrArg norm hdet
    rw [norm_mul] at h3
    change ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Φ1 (t a)‖ = ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Φg (t a)‖ * _ at h3
    rw [h2] at h3
    field_simp at h3
    exact h3.symm

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerAction
