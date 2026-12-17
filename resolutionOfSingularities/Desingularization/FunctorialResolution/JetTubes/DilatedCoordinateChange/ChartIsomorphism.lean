import Mathlib
universe u v w

namespace Desingularization.FunctorialResolution.JetTubes.DilatedCoordinateChange

open MvPolynomial TensorProduct

noncomputable section

variable (k : Type u) [Field k] (B : Type v) [CommRing B] [Algebra k B] (ι σ : Type w) (cv : ι → B) (M : ℕ)

def substitution : MvPolynomial (ι ⊕ Unit) k →ₐ[k] MvPolynomial (Option (ι ⊕ σ)) B :=
  aeval (Sum.elim (fun l => C (cv l) + X none ^ M * X (some (Sum.inl l))) (fun _ => X none))

theorem substitution_parameter : substitution k B ι σ cv M (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k) = X none := by
  simp only [substitution, aeval_X, Sum.elim_inr]

theorem substitution_constant (l : ι) : substitution k B ι σ cv M (X (Sum.inl l)) = C (cv l) + X none ^ M * X (some (Sum.inl l)) := by
  simp only [substitution, aeval_X, Sum.elim_inl]

def parameterMap : Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k) →ₐ[k]
    Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B) :=
  IsLocalization.Away.liftAlgHom
    (f := (IsScalarTower.toAlgHom k (MvPolynomial (Option (ι ⊕ σ)) B)
      (Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B))).comp (substitution k B ι σ cv M))
    (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k) (by
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', substitution_parameter]
    exact IsLocalization.Away.algebraMap_isUnit _)

theorem parameterMap_algebraMap (p : MvPolynomial (ι ⊕ Unit) k) :
    parameterMap k B ι σ cv M (algebraMap (MvPolynomial (ι ⊕ Unit) k)
      (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) p) =
      algebraMap (MvPolynomial (Option (ι ⊕ σ)) B)
        (Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)) (substitution k B ι σ cv M p) := by
  rw [parameterMap, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

def parameterInverse : Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k) :=
  IsLocalization.Away.invSelf
    (S := Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))
    (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)

theorem parameter_mul_parameterInverse : algebraMap (MvPolynomial (ι ⊕ Unit) k)
    (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))
    (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k) * parameterInverse k ι = 1 := by
  exact IsLocalization.Away.mul_invSelf _

theorem parameterMap_parameter : parameterMap k B ι σ cv M (algebraMap (MvPolynomial (ι ⊕ Unit) k)
    (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))
    (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) =
    algebraMap (MvPolynomial (Option (ι ⊕ σ)) B)
      (Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)) (X none) := by
  rw [parameterMap_algebraMap, substitution_parameter]

theorem parameterMap_inverse_mul : parameterMap k B ι σ cv M (parameterInverse k ι) * parameterMap k B ι σ cv M (algebraMap (MvPolynomial (ι ⊕ Unit) k)
    (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))
    (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) = 1 := by
  rw [← map_mul, mul_comm, parameter_mul_parameterInverse, map_one]

def polynomialMap : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) →ₐ[k]
    Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B) :=
  aevalTower (parameterMap k B ι σ cv M) fun j => algebraMap (MvPolynomial (Option (ι ⊕ σ)) B)
    (Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)) (X (some (Sum.inr j)))

def baseMap : B →ₐ[k] Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B) :=
  (IsScalarTower.toAlgHom k (MvPolynomial (Option (ι ⊕ σ)) B)
    (Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B))).comp
    (IsScalarTower.toAlgHom k B (MvPolynomial (Option (ι ⊕ σ)) B))

def forwardMap : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B →ₐ[k]
    Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B) :=
  Algebra.TensorProduct.lift (polynomialMap k B ι σ cv M) (baseMap k B ι σ) fun _ _ => Commute.all _ _

theorem forwardMap_tmul (a : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)))
    (b : B) : forwardMap k B ι σ cv M (a ⊗ₜ[k] b) = polynomialMap k B ι σ cv M a * baseMap k B ι σ b := by
  simp only [forwardMap, Algebra.TensorProduct.lift_tmul]

theorem forwardMap_tmul_one (a : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) :
    forwardMap k B ι σ cv M (a ⊗ₜ[k] (1 : B)) = polynomialMap k B ι σ cv M a := by
  rw [forwardMap_tmul, map_one, mul_one]

theorem forwardMap_C (z : Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) :
    forwardMap k B ι σ cv M ((C z : MvPolynomial σ
      (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) ⊗ₜ[k] (1 : B)) =
      parameterMap k B ι σ cv M z := by
  rw [forwardMap_tmul_one, polynomialMap, aevalTower_C]

theorem forwardMap_X (j : σ) : forwardMap k B ι σ cv M ((X j : MvPolynomial σ
    (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) ⊗ₜ[k] (1 : B)) =
    algebraMap (MvPolynomial (Option (ι ⊕ σ)) B)
      (Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)) (X (some (Sum.inr j))) := by
  rw [forwardMap_tmul_one, polynomialMap, aevalTower_X]

theorem forwardMap_one_tmul (b : B) : forwardMap k B ι σ cv M ((1 : MvPolynomial σ
    (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) ⊗ₜ[k] b) =
    algebraMap (MvPolynomial (Option (ι ⊕ σ)) B)
      (Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)) (C b) := by
  rw [forwardMap_tmul, map_one, one_mul]
  rfl

def parameterElement : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B :=
  (C (algebraMap (MvPolynomial (ι ⊕ Unit) k)
    (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))
    (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) :
    MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) ⊗ₜ[k] (1 : B)

def inverseParameterElement : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B :=
  (C (parameterInverse k ι) :
    MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) ⊗ₜ[k] (1 : B)

def constantElement (l : ι) : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B :=
  (C (algebraMap (MvPolynomial (ι ⊕ Unit) k)
    (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) (X (Sum.inl l))) :
    MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) ⊗ₜ[k] (1 : B)

theorem parameterElement_mul_inverse : parameterElement k B ι σ * inverseParameterElement k B ι σ = 1 := by
  rw [parameterElement, inverseParameterElement, Algebra.TensorProduct.tmul_mul_tmul, ← C_mul,
    parameter_mul_parameterInverse, C_1, one_mul, Algebra.TensorProduct.one_def]

def inverseOnVariables : Option (ι ⊕ σ) →
    MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B
  | none => parameterElement k B ι σ
  | some (Sum.inl l) => inverseParameterElement k B ι σ ^ M * (constantElement k B ι σ l - (1 : MvPolynomial σ
      (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) ⊗ₜ[k] cv l)
  | some (Sum.inr j) => (X j : MvPolynomial σ
      (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) ⊗ₜ[k] (1 : B)

def inversePolynomialMap : MvPolynomial (Option (ι ⊕ σ)) B →+*
    MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B :=
  eval₂Hom (Algebra.TensorProduct.includeRight : B →ₐ[k]
    MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B).toRingHom
    (inverseOnVariables k B ι σ cv M)

theorem inversePolynomialMap_C (b : B) : inversePolynomialMap k B ι σ cv M (C b) = (1 : MvPolynomial σ
    (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) ⊗ₜ[k] b := by
  rw [inversePolynomialMap, eval₂Hom_C]
  rfl

theorem inversePolynomialMap_X (x : Option (ι ⊕ σ)) : inversePolynomialMap k B ι σ cv M (X x) = inverseOnVariables k B ι σ cv M x := by
  rw [inversePolynomialMap, eval₂Hom_X']

def inverseMap : Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B) →+*
    MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B :=
  IsLocalization.Away.lift (X none : MvPolynomial (Option (ι ⊕ σ)) B) (g := inversePolynomialMap k B ι σ cv M) (by
    rw [inversePolynomialMap_X]
    exact ⟨⟨_, _, parameterElement_mul_inverse k B ι σ, by rw [mul_comm]; exact parameterElement_mul_inverse k B ι σ⟩, rfl⟩)

theorem inverseMap_algebraMap (p : MvPolynomial (Option (ι ⊕ σ)) B) :
    inverseMap k B ι σ cv M (algebraMap (MvPolynomial (Option (ι ⊕ σ)) B)
      (Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)) p) = inversePolynomialMap k B ι σ cv M p := by
  rw [inverseMap, IsLocalization.Away.lift_eq]

theorem forwardMap_inverseMap (y : Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)) :
    forwardMap k B ι σ cv M (inverseMap k B ι σ cv M y) = y := by
  have hu : parameterMap k B ι σ cv M (parameterInverse k ι) *
      algebraMap (MvPolynomial (Option (ι ⊕ σ)) B) (Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)) (X none) = 1 := by
    rw [← parameterMap_parameter k B ι σ cv M, parameterMap_inverse_mul]
  have key : ((forwardMap k B ι σ cv M : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B →+* Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)).comp (inverseMap k B ι σ cv M)).comp
      (algebraMap (MvPolynomial (Option (ι ⊕ σ)) B) (Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B))) =
      (RingHom.id (Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B))).comp (algebraMap (MvPolynomial (Option (ι ⊕ σ)) B) (Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B))) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, RingHom.coe_coe, inverseMap_algebraMap, inversePolynomialMap_C,
        forwardMap_one_tmul, RingHom.id_apply]
    · intro x
      simp only [RingHom.comp_apply, RingHom.coe_coe, inverseMap_algebraMap, inversePolynomialMap_X,
        RingHom.id_apply]
      rcases x with _ | l | j
      · simp only [inverseOnVariables]
        rw [parameterElement, forwardMap_C, parameterMap_parameter]
      · simp only [inverseOnVariables]
        rw [map_mul, map_pow, map_sub, inverseParameterElement, forwardMap_C, constantElement, forwardMap_C,
          forwardMap_one_tmul, parameterMap_algebraMap, substitution_constant, map_add, map_mul, map_pow,
          add_sub_cancel_left, ← mul_assoc, ← mul_pow, hu, one_pow, one_mul]
      · simp only [inverseOnVariables]
        rw [forwardMap_X]
  have h := IsLocalization.ringHom_ext (Submonoid.powers (X none : MvPolynomial (Option (ι ⊕ σ)) B)) key
  exact DFunLike.congr_fun h y

theorem inverseMap_forwardMap_tmul_one (a : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) :
    inverseMap k B ι σ cv M (forwardMap k B ι σ cv M (a ⊗ₜ[k] (1 : B))) = a ⊗ₜ[k] (1 : B) := by
  have hsub : ∀ p : MvPolynomial (ι ⊕ Unit) k,
      inversePolynomialMap k B ι σ cv M (substitution k B ι σ cv M p) =
        (C (algebraMap (MvPolynomial (ι ⊕ Unit) k) (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) p) : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) ⊗ₜ[k] (1 : B) := by
    intro p
    have e : (inversePolynomialMap k B ι σ cv M).comp (substitution k B ι σ cv M : MvPolynomial (ι ⊕ Unit) k →+* _) =
        (Algebra.TensorProduct.includeLeftRingHom : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) →+* MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B).comp
          ((C : Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k) →+* MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))).comp (algebraMap (MvPolynomial (ι ⊕ Unit) k) (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)))) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, RingHom.coe_coe, Algebra.TensorProduct.includeLeftRingHom_apply]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, inversePolynomialMap_C,
          ← IsScalarTower.algebraMap_apply, ← MvPolynomial.algebraMap_apply, ← Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.algebraMap_apply']
      · intro x
        simp only [RingHom.comp_apply, RingHom.coe_coe, Algebra.TensorProduct.includeLeftRingHom_apply]
        rcases x with l | u
        · rw [substitution_constant, map_add, map_mul, map_pow, inversePolynomialMap_C, inversePolynomialMap_X,
            inversePolynomialMap_X]
          simp only [inverseOnVariables]
          rw [← mul_assoc, ← mul_pow, parameterElement_mul_inverse, one_pow, one_mul, add_sub_cancel]
          rfl
        · rw [substitution_parameter, inversePolynomialMap_X]
          simp only [inverseOnVariables]
          rfl
    exact DFunLike.congr_fun e p
  have hpar : ∀ z : Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k), inverseMap k B ι σ cv M (parameterMap k B ι σ cv M z) = (C z : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) ⊗ₜ[k] (1 : B) := by
    intro z
    have e : ((inverseMap k B ι σ cv M).comp (parameterMap k B ι σ cv M : Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k) →+* Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B))).comp
        (algebraMap (MvPolynomial (ι ⊕ Unit) k) (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) =
        ((Algebra.TensorProduct.includeLeftRingHom : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) →+* MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B).comp (C : Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k) →+* MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)))).comp
          (algebraMap (MvPolynomial (ι ⊕ Unit) k) (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) := by
      refine RingHom.ext fun p => ?_
      simp only [RingHom.comp_apply, RingHom.coe_coe, Algebra.TensorProduct.includeLeftRingHom_apply]
      rw [parameterMap_algebraMap, inverseMap_algebraMap, hsub]
    have h := IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) e
    exact DFunLike.congr_fun h z
  have e : (inverseMap k B ι σ cv M).comp (polynomialMap k B ι σ cv M : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) →+* Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)) =
      (Algebra.TensorProduct.includeLeftRingHom : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) →+* MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [RingHom.comp_apply, RingHom.coe_coe, Algebra.TensorProduct.includeLeftRingHom_apply]
      rw [polynomialMap, aevalTower_C, hpar]
    · intro j
      simp only [RingHom.comp_apply, RingHom.coe_coe, Algebra.TensorProduct.includeLeftRingHom_apply]
      rw [polynomialMap, aevalTower_X, inverseMap_algebraMap, inversePolynomialMap_X]
      simp only [inverseOnVariables]
  rw [forwardMap_tmul_one]
  exact DFunLike.congr_fun e a

theorem inverseMap_forwardMap (x : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B) :
    inverseMap k B ι σ cv M (forwardMap k B ι σ cv M x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    have hab : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) ⊗ₜ[k] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hab, map_mul, map_mul, inverseMap_forwardMap_tmul_one, forwardMap_one_tmul, inverseMap_algebraMap,
      inversePolynomialMap_C]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem exists_chart_isomorphism [Algebra.Smooth k B] [Nontrivial B] :
    ∃ φ : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) →+*
      Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B),
      (∀ p : MvPolynomial (ι ⊕ Unit) k, φ (C (algebraMap (MvPolynomial (ι ⊕ Unit) k)
        (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) p)) =
        algebraMap (MvPolynomial (Option (ι ⊕ σ)) B)
          (Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)) (substitution k B ι σ cv M p)) ∧
      (∀ j, φ (X j) = algebraMap (MvPolynomial (Option (ι ⊕ σ)) B)
        (Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)) (X (some (Sum.inr j)))) ∧
      φ.Smooth ∧ Function.Surjective (PrimeSpectrum.comap φ) := by
  have hfac : (polynomialMap k B ι σ cv M : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) →+* Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)) =
      (forwardMap k B ι σ cv M : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B →+* Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)).comp (algebraMap (MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) (MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B)) := by
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, RingHom.coe_coe, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, forwardMap_tmul_one]
  have hinv : (inverseMap k B ι σ cv M).comp (polynomialMap k B ι σ cv M : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) →+* Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)) =
      algebraMap (MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) (MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B) := by
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, RingHom.coe_coe, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    rw [← forwardMap_tmul_one, inverseMap_forwardMap_tmul_one]
  refine ⟨(polynomialMap k B ι σ cv M : MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) →+* Localization.Away (MvPolynomial.X none : MvPolynomial (Option (ι ⊕ σ)) B)), ?_, ?_, ?_, ?_⟩
  · intro p
    simp only [RingHom.coe_coe]
    rw [polynomialMap, aevalTower_C, parameterMap_algebraMap]
  · intro j
    simp only [RingHom.coe_coe]
    rw [polynomialMap, aevalTower_X]
  · rw [hfac]
    refine RingHom.Smooth.comp ?_ (RingHom.Smooth.of_bijective ?_)
    · rw [RingHom.smooth_algebraMap]
      infer_instance
    · refine ⟨fun x y hxy => ?_, fun y => ⟨inverseMap k B ι σ cv M y, forwardMap_inverseMap k B ι σ cv M y⟩⟩
      have := congrArg (inverseMap k B ι σ cv M) hxy
      simp only [RingHom.coe_coe] at this
      rwa [inverseMap_forwardMap, inverseMap_forwardMap] at this
  · intro q
    obtain ⟨q', hq'⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k))) (B := MvPolynomial σ (Localization.Away (MvPolynomial.X (Sum.inr ()) : MvPolynomial (ι ⊕ Unit) k)) ⊗[k] B) q
    refine ⟨PrimeSpectrum.comap (inverseMap k B ι σ cv M) q', ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply, hinv, hq']

end

end Desingularization.FunctorialResolution.JetTubes.DilatedCoordinateChange
