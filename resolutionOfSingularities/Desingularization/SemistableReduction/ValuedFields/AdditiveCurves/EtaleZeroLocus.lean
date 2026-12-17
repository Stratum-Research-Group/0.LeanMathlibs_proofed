import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormBounds
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton

open MvPolynomial

section
variable {E C : Type*} [CommRing E] [CommRing C] [Algebra E C] {j : ℕ}

theorem aeval_add_of_sq_eq_zero (y x : Fin j → C) (hx : ∀ m m', x m * x m' = 0)
    (q : MvPolynomial (Fin j) E) :
    aeval (y + x) q = aeval y q + ∑ m, aeval y (pderiv m q) * x m := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X, Pi.add_apply, Derivation.leibniz, pderiv_X, smul_eq_mul,
      map_add, Pi.single_apply]
    have h1 : (∑ m, aeval y (pderiv m p) * x m) * x n = 0 := by
      rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun m _ => by rw [mul_assoc, hx, mul_zero]
    have h2 : ∑ m, (aeval y p * aeval y (if n = m then (1 : MvPolynomial (Fin j) E) else 0) +
        y n * aeval y (pderiv m p)) * x m =
        aeval y p * x n + y n * ∑ m, aeval y (pderiv m p) * x m := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · exact Finset.sum_congr rfl fun m _ => by ring
    rw [h2]
    linear_combination h1

end

section
universe u
variable {E : Type u} [Field E] {j : ℕ} (g : Fin j → MvPolynomial (Fin j) E)

noncomputable def jacobianPolynomial : MvPolynomial (Fin j) E := (Matrix.of fun i m => pderiv m (g i)).det

abbrev leftQuotient := MvPolynomial (Fin j) E ⧸ Ideal.span (Set.range g)

abbrev rightQuotient := Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range g)) (jacobianPolynomial g))

noncomputable def ballProjection : MvPolynomial (Fin j) E →ₐ[E] rightQuotient g :=
  (IsScalarTower.toAlgHom E (leftQuotient g) (rightQuotient g)).comp (Ideal.Quotient.mkₐ E _)

theorem projection_apply_generator (i : Fin j) : ballProjection g (g i) = 0 := by
  simp only [ballProjection, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self i)), map_zero]

theorem isUnit_det_jacobian : IsUnit (ballProjection g (jacobianPolynomial g)) := by
  show IsUnit (algebraMap (leftQuotient g) (rightQuotient g) (Ideal.Quotient.mk _ (jacobianPolynomial g)))
  exact IsLocalization.Away.algebraMap_isUnit _

theorem algHom_pi {C : Type*} [CommRing C] [Algebra E C] (φ : rightQuotient g →ₐ[E] C)
    (q : MvPolynomial (Fin j) E) : φ (ballProjection g q) = aeval (fun m => φ (ballProjection g (X m))) q := by
  rw [← AlgHom.comp_apply, MvPolynomial.aeval_unique (φ.comp (ballProjection g))]; rfl

theorem algHom_ext_pi {C : Type*} [CommRing C] [Algebra E C] {φ₁ φ₂ : rightQuotient g →ₐ[E] C}
    (h : ∀ m, φ₁ (ballProjection g (X m)) = φ₂ (ballProjection g (X m))) : φ₁ = φ₂ := by
  have h1 : φ₁.comp (ballProjection g) = φ₂.comp (ballProjection g) := MvPolynomial.algHom_ext h
  have h2 : φ₁.comp (IsScalarTower.toAlgHom E (leftQuotient g) (rightQuotient g)) =
      φ₂.comp (IsScalarTower.toAlgHom E (leftQuotient g) (rightQuotient g)) := by
    apply Ideal.Quotient.algHom_ext
    exact h1
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (Ideal.Quotient.mk (Ideal.span (Set.range g)) (jacobianPolynomial g)))
  exact congrArg AlgHom.toRingHom h2

theorem isUnramified : Algebra.FormallyUnramified E (rightQuotient g) := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro C _ _ I hI φ₁ φ₂ e
  apply algHom_ext_pi
  intro m0
  let y : Fin j → C := fun m => φ₂ (ballProjection g (X m))
  let x : Fin j → C := fun m => φ₁ (ballProjection g (X m)) - φ₂ (ballProjection g (X m))
  have hxI : ∀ m, x m ∈ I := by
    intro m
    have := congrArg (fun φ => φ (ballProjection g (X m))) e
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    exact Ideal.Quotient.eq.1 this
  have hxx : ∀ m m', x m * x m' = 0 := by
    intro m m'
    have : x m * x m' ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul (hxI m) (hxI m')
    rw [hI] at this; exact this
  have hsum : ∀ i, ∑ m, aeval y (pderiv m (g i)) * x m = 0 := by
    intro i
    have := aeval_add_of_sq_eq_zero y x hxx (g i)
    have e1 : aeval (y + x) (g i) = φ₁ (ballProjection g (g i)) := by
      have hyx : y + x = fun m => φ₁ (ballProjection g (X m)) := by funext m; simp [y, x]
      rw [algHom_pi g φ₁, hyx]
    have e2 : aeval y (g i) = φ₂ (ballProjection g (g i)) := (algHom_pi g φ₂ _).symm
    rw [e1, e2, projection_apply_generator, map_zero, map_zero, zero_add] at this
    exact this.symm
  set M : Matrix (Fin j) (Fin j) C := Matrix.of fun i m => aeval y (pderiv m (g i)) with hM
  have hdet : IsUnit M.det := by
    have : M.det = φ₂ (ballProjection g (jacobianPolynomial g)) := by
      rw [algHom_pi g φ₂]; unfold jacobianPolynomial; rw [AlgHom.map_det]; rfl
    rw [this]; exact (isUnit_det_jacobian g).map φ₂
  have hMx : M.mulVec x = 0 := funext fun i => hsum i
  have hx0 : ∀ m, x m = 0 := by
    have := congrArg (fun v => M.adjugate.mulVec v) hMx
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    intro m
    have h := congrFun this m
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    exact (hdet.mul_right_eq_zero).1 h
  have := hx0 m0
  simp only [x, sub_eq_zero] at this
  exact this

noncomputable def evalBall {P : Type*} [Field P] [Algebra E P] (a : Fin j → P)
    (ha : ∀ i, aeval a (g i) = 0)
    (hJ : (Matrix.of fun i m => aeval a (pderiv m (g i))).det ≠ 0) : rightQuotient g →ₐ[E] P :=
  IsLocalization.liftAlgHom (M := Submonoid.powers
    (Ideal.Quotient.mk (Ideal.span (Set.range g)) (jacobianPolynomial g)))
    (f := Ideal.Quotient.liftₐ (Ideal.span (Set.range g)) (aeval a) (fun q hq => by
      have : Ideal.span (Set.range g) ≤ RingHom.ker (aeval a : MvPolynomial (Fin j) E →ₐ[E] P) := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact (RingHom.mem_ker).2 (ha i)
      exact (RingHom.mem_ker).1 (this hq)))
    (by
      rintro ⟨_, n, rfl⟩
      show IsUnit ((Ideal.Quotient.liftₐ _ _ _) ((Ideal.Quotient.mk _ (jacobianPolynomial g)) ^ n))
      rw [map_pow]
      apply IsUnit.pow
      simp only [Ideal.Quotient.liftₐ_apply]
      rw [isUnit_iff_ne_zero]
      erw [Ideal.Quotient.lift_mk]
      unfold jacobianPolynomial
      change (aeval a) (Matrix.of fun i m => pderiv m (g i)).det ≠ 0
      rw [AlgHom.map_det]
      exact hJ)

theorem eval_X {P : Type*} [Field P] [Algebra E P] (a : Fin j → P) (ha hJ) (m : Fin j) :
    evalBall g a ha hJ (ballProjection g (X m)) = a m := by
  simp [evalBall, ballProjection, IsLocalization.lift_eq]
  erw [Ideal.Quotient.lift_mk]
  simp

theorem isEtale_zeroLocus {P : Type*} [Field P] [Algebra E P] :
    {a : Fin j → P | (∀ i, aeval a (g i) = 0) ∧
      (Matrix.of fun i m => aeval a (pderiv m (g i))).det ≠ 0}.Finite ∧
    ∀ a : Fin j → P, (∀ i, aeval a (g i) = 0) →
      (Matrix.of fun i m => aeval a (pderiv m (g i))).det ≠ 0 → ∀ m, IsSeparable E (a m) := by
  haveI := isUnramified g
  haveI : Module.Finite E (rightQuotient g) := Algebra.FormallyUnramified.finite_of_free E (rightQuotient g)
  haveI : Algebra.FormallyEtale E (rightQuotient g) := Algebra.FormallyEtale.of_formallyUnramified_of_field E _
  refine ⟨?_, ?_⟩
  · let F : {a : Fin j → P | (∀ i, aeval a (g i) = 0) ∧
        (Matrix.of fun i m => aeval a (pderiv m (g i))).det ≠ 0} → (rightQuotient g →ₐ[E] P) :=
      fun a => evalBall g a.1 a.2.1 a.2.2
    have hF : Function.Injective F := by
      intro a b hab
      apply Subtype.ext; funext m
      have := congrArg (fun φ => φ (ballProjection g (X m))) hab
      simp only [F, eval_X] at this
      exact this
    haveI := Finite.of_injective F hF
    exact Set.toFinite _
  · intro a ha hJ m
    let φ := evalBall g a ha hJ
    haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
    have h1 : a m = Ideal.kerLiftAlg φ (Ideal.Quotient.mk _ (ballProjection g (X m))) := by
      rw [Ideal.kerLiftAlg_mk, eval_X]
    rw [h1]
    exact (isSeparable_map_iff _ (Ideal.kerLiftAlg_injective φ)).2
      (Algebra.IsSeparable.isSeparable E _)

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton
