import Desingularization.FunctorialResolution.GeneralLinearTorsor.GenericMatrix
universe u

namespace Desingularization.FunctorialResolution.GeneralLinearTorsor

open MvPolynomial TensorProduct

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r : ℕ} {f : R}

abbrev GroupCoordinateRing (k : Type u) [Field k] (r : ℕ) := _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization k r (1 : k)

lemma glMap_glMap {D D' D'' : Type u} [CommRing D] [CommRing D'] [CommRing D''] [Algebra k D] [Algebra k D']
    [Algebra k D''] (Ψ : D' →ₐ[k] D'') (Φ : D →ₐ[k] D') (g : GL (Fin r) D) :
    Matrix.GeneralLinearGroup.map Ψ.toRingHom (Matrix.GeneralLinearGroup.map Φ.toRingHom g) =
      Matrix.GeneralLinearGroup.map (Ψ.comp Φ).toRingHom g := by
  ext i j
  rfl

lemma unitsMap_unitsMap {D D' D'' : Type u} [CommRing D] [CommRing D'] [CommRing D''] [Algebra k D] [Algebra k D']
    [Algebra k D''] (Ψ : D' →ₐ[k] D'') (Φ : D →ₐ[k] D') (v : Dˣ) :
    Units.map Ψ.toRingHom.toMonoidHom (Units.map Φ.toRingHom.toMonoidHom v) =
      Units.map (Ψ.comp Φ).toRingHom.toMonoidHom v := by
  exact Units.ext rfl

lemma representationEval_map {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k)) {D D' : Type u} [CommRing D]
    [CommRing D'] [Algebra k D] [Algebra k D'] (Φ : D →ₐ[k] D') (g₀ : GL (Fin r) D) (u v : Dˣ) (i j : Fin L) :
    Φ (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ g₀ u v i j) = _root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ (Matrix.GeneralLinearGroup.map Φ.toRingHom g₀)
      (Units.map Φ.toRingHom.toMonoidHom u) (Units.map Φ.toRingHom.toMonoidHom v) i j := by
  simp only [_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval, Matrix.map_apply]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext x
  rcases x with ij | ij | t
  · rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← map_inv]
    rfl
  · simp only [Sum.elim_inr]
    split_ifs
    · rfl
    · simp only [← map_inv]; rfl
    · rfl
    · simp only [← map_inv]; rfl

variable (k R r f)

abbrev TorsorProductRing := _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f ⊗[k] GroupCoordinateRing k r

abbrev includeTorsor : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] TorsorProductRing k R r f := Algebra.TensorProduct.includeLeft

abbrev includeGroup : GroupCoordinateRing k r →ₐ[k] TorsorProductRing k R r f := Algebra.TensorProduct.includeRight

variable {k R r f}

abbrev genericGL (g₀ : GL (Fin r) (GroupCoordinateRing k r)) : GL (Fin r) (TorsorProductRing k R r f) :=
  Matrix.GeneralLinearGroup.map (includeGroup k R r f).toRingHom g₀

abbrev genericUnit (v : (GroupCoordinateRing k r)ˣ) : (TorsorProductRing k R r f)ˣ := Units.map (includeGroup k R r f).toRingHom.toMonoidHom v

def coaction (g₀ : GL (Fin r) (GroupCoordinateRing k r)) (v : (GroupCoordinateRing k r)ˣ) : TorsorProductRing k R r f →ₐ[k] TorsorProductRing k R r f :=
  Algebra.TensorProduct.lift (glAction (includeTorsor k R r f) (genericGL g₀) (genericUnit v)) (includeGroup k R r f) (fun _ _ => Commute.all _ _)

lemma coaction_includeTorsor (g₀ : GL (Fin r) (GroupCoordinateRing k r)) (v : (GroupCoordinateRing k r)ˣ) :
    (coaction (f := f) g₀ v).comp (includeTorsor k R r f) = glAction (includeTorsor k R r f) (genericGL g₀) (genericUnit v) := by
  first
  | exact Algebra.TensorProduct.lift_comp_includeLeft _ _ _
  | exact AlgHom.ext fun x => by
      simp only [coaction, AlgHom.comp_apply, includeTorsor, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.lift_tmul, map_one, mul_one]

lemma coaction_includeGroup (g₀ : GL (Fin r) (GroupCoordinateRing k r)) (v : (GroupCoordinateRing k r)ˣ) :
    (coaction (f := f) g₀ v).comp (includeGroup k R r f) = includeGroup k R r f := by
  first
  | exact Algebra.TensorProduct.lift_comp_includeRight _ _ _
  | exact AlgHom.ext fun x => by
      simp only [coaction, AlgHom.comp_apply, includeGroup, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.lift_tmul, map_one, one_mul]

lemma coaction_comp (g₁ g₂ : GL (Fin r) (GroupCoordinateRing k r)) (v₁ v₂ : (GroupCoordinateRing k r)ˣ) :
    (coaction (f := f) g₁ v₁).comp (coaction g₂ v₂) = coaction (g₂ * g₁) (v₂ * v₁) := by
  apply Algebra.TensorProduct.ext
  · rw [AlgHom.comp_assoc, coaction_includeTorsor, comp_glAction, coaction_includeTorsor, glAction_glAction,
      coaction_includeTorsor]
    congr 1
    · rw [glMap_glMap, coaction_includeGroup, ← map_mul]
    · rw [unitsMap_unitsMap, coaction_includeGroup, ← map_mul]
  · apply AlgHom.ext
    intro x
    have h₁ := AlgHom.congr_fun (coaction_includeGroup (f := f) g₁ v₁) x
    have h₂ := AlgHom.congr_fun (coaction_includeGroup (f := f) g₂ v₂) x
    have h₃ := AlgHom.congr_fun (coaction_includeGroup (f := f) (g₂ * g₁) (v₂ * v₁)) x
    simp only [AlgHom.comp_apply] at h₁ h₂ h₃
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
    rw [show (Algebra.TensorProduct.includeRight x : TorsorProductRing k R r f) = includeGroup k R r f x from rfl,
      h₂, h₁, h₃]

lemma coaction_one : (coaction (f := f) (1 : GL (Fin r) (GroupCoordinateRing k r)) 1) = AlgHom.id k _ := by
  apply Algebra.TensorProduct.ext
  · rw [coaction_includeTorsor, AlgHom.id_comp]
    simp only [genericGL, genericUnit, map_one]
    exact glAction_one _
  · apply AlgHom.ext
    intro x
    have h := AlgHom.congr_fun (coaction_includeGroup (f := f) (1 : GL (Fin r) (GroupCoordinateRing k r)) 1) x
    simp only [AlgHom.comp_apply] at h
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.id_apply]
    exact h

lemma coaction_bijective (g₀ : GL (Fin r) (GroupCoordinateRing k r)) (v : (GroupCoordinateRing k r)ˣ) : Function.Bijective (coaction (f := f) g₀ v) := by
  have h₁ : ∀ x, coaction (f := f) g₀ v (coaction g₀⁻¹ v⁻¹ x) = x := fun x => by
    rw [← AlgHom.comp_apply, coaction_comp, inv_mul_cancel, inv_mul_cancel, coaction_one, AlgHom.id_apply]
  have h₂ : ∀ x, coaction (f := f) g₀⁻¹ v⁻¹ (coaction g₀ v x) = x := fun x => by
    rw [← AlgHom.comp_apply, coaction_comp, mul_inv_cancel, mul_inv_cancel, coaction_one, AlgHom.id_apply]
  exact ⟨Function.LeftInverse.injective h₂, Function.RightInverse.surjective h₁⟩

variable {L : ℕ} (c : MvPolynomial (Fin L) k →ₐ[k] _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)

abbrev InvariantImage := MvPolynomial (Fin L) k ⧸ RingHom.ker c.toRingHom

def invariantImageInclusion : InvariantImage c →ₐ[k] _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f := Ideal.Quotient.liftₐ (RingHom.ker c.toRingHom) c (fun _ ha => ha)

@[simp] lemma invariantImageInclusion_mk (x : MvPolynomial (Fin L) k) : invariantImageInclusion c (Ideal.Quotient.mk _ x) = c x := rfl

lemma invariantImageInclusion_toRingHom : (invariantImageInclusion c).toRingHom = RingHom.kerLift c.toRingHom := by
  exact Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

lemma invariantImageInclusion_injective : Function.Injective (invariantImageInclusion c) := by
  intro a b h
  apply RingHom.kerLift_injective c.toRingHom
  rw [← invariantImageInclusion_toRingHom]
  exact h

def tensorInclusion : InvariantImage c ⊗[k] GroupCoordinateRing k r →ₐ[k] TorsorProductRing k R r f := Algebra.TensorProduct.map (invariantImageInclusion c) (AlgHom.id k _)

lemma tensorInclusion_injective : Function.Injective (tensorInclusion c) := by
  have h : (tensorInclusion c).toLinearMap =
      LinearMap.rTensor (GroupCoordinateRing k r) (invariantImageInclusion c).toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := GroupCoordinateRing k r)
    (invariantImageInclusion c).toLinearMap (invariantImageInclusion_injective c)
  rw [← h] at hi
  exact hi

lemma tensorInclusion_includeLeft : (tensorInclusion c).comp Algebra.TensorProduct.includeLeft = (includeTorsor k R r f).comp (invariantImageInclusion c) := by
  exact AlgHom.ext fun x => by simp [tensorInclusion]

variable {N : ℕ} {κ : Fin L → MvPolynomial (Fin r × Fin r) R} {ρ : Matrix (Fin L) (Fin L) (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k)}

def coactionOnPolynomials (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k)) (g₀ : GL (Fin r) (GroupCoordinateRing k r)) (v : (GroupCoordinateRing k r)ˣ) :
    MvPolynomial (Fin L) k →ₐ[k] InvariantImage c ⊗[k] GroupCoordinateRing k r :=
  aeval fun i => ∑ j, Ideal.Quotient.mk _ (X j) ⊗ₜ[k] _root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ g₀ 1 v i j

lemma tensorInclusion_coactionOnPolynomials (hrep : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation ρ)
    (heq : ∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g g₀ : GL (Fin r) D), IsUnit (σ f) →
      _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval κ N σ (g * g₀⁻¹) = (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ g₀ 1 1).mulVec (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval κ N σ g))
    (hc : ∀ i, c (X i) = _root_.Desingularization.FunctorialResolution.GroupoidQuotient.orbitCoordinateValue f κ N i) (g₀ : GL (Fin r) (GroupCoordinateRing k r)) (v : (GroupCoordinateRing k r)ˣ) :
    (tensorInclusion c).comp (coactionOnPolynomials c ρ g₀ v) = (glAction (includeTorsor k R r f) (genericGL g₀) (genericUnit v)).comp c := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hc i, glAction_invariantCoordinate hrep heq]
  simp only [coactionOnPolynomials, MvPolynomial.aeval_X, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hρ := representationEval_map ρ (includeGroup k R r f) g₀ 1 v i j
  simp only [map_one] at hρ
  rw [← hρ, ← hc j]
  simp [tensorInclusion, Algebra.TensorProduct.tmul_mul_tmul]
  rfl

def EquivariantCoordinates (c : MvPolynomial (Fin L) k →ₐ[k] _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ)
    (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k)) : Prop :=
  _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation ρ ∧ (∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g g₀ : GL (Fin r) D), IsUnit (σ f) →
      _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval κ N σ (g * g₀⁻¹) = (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ g₀ 1 1).mulVec (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval κ N σ g)) ∧ ∀ i, c (X i) = _root_.Desingularization.FunctorialResolution.GroupoidQuotient.orbitCoordinateValue f κ N i

variable {c}

def coactionOnImage (H : EquivariantCoordinates c κ N ρ) (g₀ : GL (Fin r) (GroupCoordinateRing k r)) (v : (GroupCoordinateRing k r)ˣ) : InvariantImage c →ₐ[k] InvariantImage c ⊗[k] GroupCoordinateRing k r :=
  Ideal.Quotient.liftₐ _ (coactionOnPolynomials c ρ g₀ v) (fun a ha => tensorInclusion_injective c (by
    rw [map_zero, ← AlgHom.comp_apply, tensorInclusion_coactionOnPolynomials c H.1 H.2.1 H.2.2, AlgHom.comp_apply,
      show c a = 0 from ha, map_zero]))

lemma tensorInclusion_coactionOnImage (H : EquivariantCoordinates c κ N ρ) (g₀ : GL (Fin r) (GroupCoordinateRing k r)) (v : (GroupCoordinateRing k r)ˣ) (a : InvariantImage c) :
    tensorInclusion c (coactionOnImage H g₀ v a) = glAction (includeTorsor k R r f) (genericGL g₀) (genericUnit v) (invariantImageInclusion c a) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h := AlgHom.congr_fun (tensorInclusion_coactionOnPolynomials c H.1 H.2.1 H.2.2 g₀ v) x
  simp only [AlgHom.comp_apply] at h
  rw [invariantImageInclusion_mk]
  exact h

def invariantCoaction (H : EquivariantCoordinates c κ N ρ) (g₀ : GL (Fin r) (GroupCoordinateRing k r)) (v : (GroupCoordinateRing k r)ˣ) : InvariantImage c ⊗[k] GroupCoordinateRing k r →ₐ[k] InvariantImage c ⊗[k] GroupCoordinateRing k r :=
  Algebra.TensorProduct.lift (coactionOnImage H g₀ v) Algebra.TensorProduct.includeRight (fun _ _ => Commute.all _ _)

lemma tensorInclusion_comp_invariantCoaction (H : EquivariantCoordinates c κ N ρ) (g₀ : GL (Fin r) (GroupCoordinateRing k r)) (v : (GroupCoordinateRing k r)ˣ) :
    (tensorInclusion c).comp (invariantCoaction H g₀ v) = (coaction g₀ v).comp (tensorInclusion c) := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro a
    have h₁ := tensorInclusion_coactionOnImage H g₀ v a
    have h₂ := AlgHom.congr_fun (coaction_includeTorsor (f := f) g₀ v) (invariantImageInclusion c a)
    have h₃ := AlgHom.congr_fun (tensorInclusion_includeLeft c) a
    simp only [AlgHom.comp_apply] at h₂ h₃ ⊢
    rw [h₃, h₂, ← h₁]
    congr 1
    rw [invariantCoaction, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul]
    simp only [map_one, mul_one]
  · apply AlgHom.ext
    intro x
    have hx : tensorInclusion c ((1 : InvariantImage c) ⊗ₜ[k] x) = includeGroup k R r f x := by
      simp [tensorInclusion, includeGroup]
    have hg := AlgHom.congr_fun (coaction_includeGroup (f := f) g₀ v) x
    simp only [AlgHom.comp_apply] at hg
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply]
    rw [invariantCoaction, Algebra.TensorProduct.lift_tmul]
    simp only [map_one, one_mul, Algebra.TensorProduct.includeRight_apply]
    rw [hx, hg]

lemma tensorInclusion_invariantCoaction_apply (H : EquivariantCoordinates c κ N ρ) (g₀ : GL (Fin r) (GroupCoordinateRing k r)) (v : (GroupCoordinateRing k r)ˣ) (y : InvariantImage c ⊗[k] GroupCoordinateRing k r) :
    tensorInclusion c (invariantCoaction H g₀ v y) = coaction g₀ v (tensorInclusion c y) := by
  exact AlgHom.congr_fun (tensorInclusion_comp_invariantCoaction H g₀ v) y

lemma invariantCoaction_comp (H : EquivariantCoordinates c κ N ρ) (g₁ g₂ : GL (Fin r) (GroupCoordinateRing k r)) (v₁ v₂ : (GroupCoordinateRing k r)ˣ) :
    (invariantCoaction H g₁ v₁).comp (invariantCoaction H g₂ v₂) = invariantCoaction H (g₂ * g₁) (v₂ * v₁) := by
  apply AlgHom.ext
  intro y
  apply tensorInclusion_injective c
  rw [AlgHom.comp_apply, tensorInclusion_invariantCoaction_apply, tensorInclusion_invariantCoaction_apply,
    tensorInclusion_invariantCoaction_apply, ← AlgHom.comp_apply, coaction_comp]

lemma invariantCoaction_one (H : EquivariantCoordinates c κ N ρ) : invariantCoaction H (1 : GL (Fin r) (GroupCoordinateRing k r)) 1 = AlgHom.id k _ := by
  apply AlgHom.ext
  intro y
  apply tensorInclusion_injective c
  rw [tensorInclusion_invariantCoaction_apply, coaction_one, AlgHom.id_apply, AlgHom.id_apply]

lemma invariantCoaction_bijective (H : EquivariantCoordinates c κ N ρ) (g₀ : GL (Fin r) (GroupCoordinateRing k r)) (v : (GroupCoordinateRing k r)ˣ) :
    Function.Bijective (invariantCoaction H g₀ v) := by
  have h₁ : ∀ y, invariantCoaction H g₀ v (invariantCoaction H g₀⁻¹ v⁻¹ y) = y := fun y => by
    rw [← AlgHom.comp_apply, invariantCoaction_comp, inv_mul_cancel, inv_mul_cancel, invariantCoaction_one,
      AlgHom.id_apply]
  have h₂ : ∀ y, invariantCoaction H g₀⁻¹ v⁻¹ (invariantCoaction H g₀ v y) = y := fun y => by
    rw [← AlgHom.comp_apply, invariantCoaction_comp, mul_inv_cancel, mul_inv_cancel, invariantCoaction_one,
      AlgHom.id_apply]
  exact ⟨Function.LeftInverse.injective h₂, Function.RightInverse.surjective h₁⟩

end

end Desingularization.FunctorialResolution.GeneralLinearTorsor
