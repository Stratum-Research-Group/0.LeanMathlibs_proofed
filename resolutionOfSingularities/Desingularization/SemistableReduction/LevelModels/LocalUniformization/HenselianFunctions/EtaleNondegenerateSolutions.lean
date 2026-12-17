import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctions
open MvPolynomial TensorProduct
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselSolutions

noncomputable def jacobianDet {A : Type u} [CommRing A] {m : ℕ} (G : Fin m → MvPolynomial (Fin m) A) :
    MvPolynomial (Fin m) A := Matrix.det (Matrix.of fun i j => pderiv j (G i))

theorem aeval_jacobianDet {A C : Type u} [CommRing A] [CommRing C] [Algebra A C] {m : ℕ}
    (G : Fin m → MvPolynomial (Fin m) A) (y : Fin m → C) : aeval y (jacobianDet G) = (jacobian G y).det := by
  rw [jacobianDet, AlgHom.map_det]; rfl

theorem exists_etale_classifying_nondegenerate_solutions {A : Type u} [CommRing A] {m : ℕ} (G : Fin m → MvPolynomial (Fin m) A) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E) (ι : MvPolynomial (Fin m) A →ₐ[A] E),
      Algebra.Etale A E ∧
      (∀ (D : Type u) [CommRing D] (φ : MvPolynomial (Fin m) A →+* D), (∀ i, φ (G i) = 0) →
        IsUnit (φ (jacobianDet G)) → ∃ χ : E →+* D, ∀ p, χ (ι p) = φ p) ∧
      ∀ (D : Type u) [CommRing D] (χ χ' : E →+* D), (∀ p, χ (ι p) = χ' (ι p)) → χ = χ' := by
  classical
  let B := MvPolynomial (Fin m) A ⧸ Ideal.span (Set.range G)
  let d : B := Ideal.Quotient.mk _ (jacobianDet G)
  let E := Localization.Away d
  let P : Algebra.PreSubmersivePresentation A B (Fin m) (Fin m) :=
    .naive (v := G) id Function.injective_id
  have hP : P.jacobian = d := by
    rw [P.jacobian_eq_jacobiMatrix_det]
    have : P.jacobiMatrix = (Matrix.of fun i j => pderiv j (G i)).transpose := by
      ext i j : 1
      rw [P.jacobiMatrix_apply]; rfl
    rw [this, Matrix.det_transpose]
    simp only [Algebra.Generators.algebraMap_apply]
    have : (aeval P.val : MvPolynomial (Fin m) A →ₐ[A] B) = Ideal.Quotient.mkₐ A _ := by
      ext i; simp; rfl
    exact DFunLike.congr_fun this _
  let Q : Algebra.PreSubmersivePresentation B E Unit Unit := .localizationAway E d
  have hd : IsUnit (algebraMap B E d) := IsLocalization.Away.algebraMap_isUnit d
  let S : Algebra.SubmersivePresentation A E (Unit ⊕ Fin m) (Unit ⊕ Fin m) :=
    { Q.comp P with
      jacobian_isUnit := by
        show IsUnit (Q.comp P).jacobian
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, hP,
          Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
        exact hd.mul hd }
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 A E :=
    S.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  refine ⟨E, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom A B E).comp (Ideal.Quotient.mkₐ A _), inferInstance, ?_, ?_⟩
  · intro D _ φ h0 hu
    let ψ : B →+* D := Ideal.Quotient.lift _ φ fun a ha => by
      have : Ideal.span (Set.range G) ≤ RingHom.ker φ :=
        Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h0 i)
      exact this ha
    refine ⟨IsLocalization.Away.lift d (g := ψ) hu, fun p => ?_⟩
    exact IsLocalization.Away.lift_eq d (g := ψ) hu (Ideal.Quotient.mk _ p)
  · intro D _ χ χ' h
    refine IsLocalization.ringHom_ext (Submonoid.powers d) (Ideal.Quotient.ringHom_ext ?_)
    exact RingHom.ext h

theorem exists_isIdempotentElem_pow_mul_one_sub_eq_zero {A E F : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing E]
    [Algebra A E] [Algebra.Etale A E] [Field F] (φ : E →+* F)
    (hφ : Function.Injective (φ.comp (algebraMap A E))) (z : E) (hz : φ z = 0) :
    ∃ (ε : E) (n : ℕ), IsIdempotentElem ε ∧ φ ε = 0 ∧ z ^ n * (1 - ε) = 0 := by
  let L := FractionRing A
  have : Module.Finite L (L ⊗[A] E) := Algebra.FormallyUnramified.finite_of_free L _
  have : IsArtinianRing (L ⊗[A] E) := .of_finite L _
  let c := Algebra.TensorProduct.comm A L E
  let j : E →+* E ⊗[A] L := algebraMap E (E ⊗[A] L)
  obtain ⟨n, y, hy⟩ : ∃ (n : ℕ) (y : E ⊗[A] L), j z ^ (n + 1) * y = j z ^ n := by
    obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd (c.symm (j z)) (1 : L ⊗[A] E)
    refine ⟨n, c y, ?_⟩
    have := congrArg c hy
    simpa only [smul_eq_mul, map_mul, map_pow, AlgEquiv.apply_symm_apply, map_one, mul_one] using this
  have hk : ∀ k, j z ^ (n + 1) * (j z * y) ^ k = j z ^ (n + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => linear_combination (j z * (j z * y) ^ k) * hy + ih
  set e := (j z * y) ^ (n + 1) with he
  have hee : e * e = e := by
    have := hk (n + 1)
    rw [← he] at this
    calc e * e = y ^ (n + 1) * (j z ^ (n + 1) * e) := by rw [he]; ring
      _ = e := by rw [this, he]; ring
  have hint : IsIntegral E e :=
    ⟨Polynomial.X ^ 2 - Polynomial.X, by monicity!, by simp [sq, hee]⟩
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeLeft_injective (S := A) (IsFractionRing.injective A L)
  obtain ⟨ε, hε⟩ : ∃ ε, j ε = e := by
    obtain ⟨x, hx⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
      (R := A) (S := E) (B := L)).2 ⟨e, hint⟩
    have hx' : Algebra.TensorProduct.map (AlgHom.id E E) (integralClosure A L).val x = e :=
      congrArg Subtype.val hx
    rw [← hx']
    clear hx hx'
    induction x with
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | tmul x y =>
      obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (K := L) y.2
      refine ⟨a • x, ?_⟩
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.coe_val, ← ha]
      rw [Algebra.algebraMap_eq_smul_one a, ← TensorProduct.smul_tmul]
      rfl
  refine ⟨ε, n + 1, hj (by rw [map_mul, hε, hee]), ?_, hj ?_⟩
  · let _ : Algebra A F := (φ.comp (algebraMap A E)).toAlgebra
    let φ' : E →ₐ[A] F := { φ with commutes' := fun _ => rfl }
    let l : L →ₐ[A] F := IsFractionRing.liftAlgHom (g := Algebra.ofId A F) hφ
    let Φ := Algebra.TensorProduct.productMap φ' l
    have hΦ : ∀ x, Φ (j x) = φ x := fun x => by
      show Φ (x ⊗ₜ 1) = _
      simp [Φ, φ']
    rw [← hΦ, hε, he, map_pow, map_mul, hΦ, hz]; simp
  · rw [map_mul, map_sub, hε, map_pow, map_one, map_zero, mul_sub, hk, mul_one, sub_self]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselSolutions
