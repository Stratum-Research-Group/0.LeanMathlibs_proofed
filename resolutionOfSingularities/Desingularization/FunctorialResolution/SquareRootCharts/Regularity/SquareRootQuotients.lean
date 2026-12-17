import Mathlib
namespace Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotients
universe u

section

open MvPolynomial

variable (T : Type u) [CommRing T]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootIdeal {r : ℕ} (a : Fin r → T) : Ideal (MvPolynomial (Fin r) T) :=
  Ideal.span (Set.range fun D : Fin r => (X D : MvPolynomial (Fin r) T) ^ 2 - C (a D))

abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient {r : ℕ} (a : Fin r → T) : Type u := MvPolynomial (Fin r) T ⧸ _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootIdeal T a

variable {T}

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial {r : ℕ} (a : Fin (r + 1) → T) : Polynomial (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T (Fin.tail a)) :=
  Polynomial.X ^ 2 - Polynomial.C (algebraMap T (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T (Fin.tail a)) (a 0))

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial_monic {r : ℕ} (a : Fin (r + 1) → T) : (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial a).Monic :=
  Polynomial.monic_X_pow_sub_C _ (by norm_num)

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.mk_X_sq_eq_algebraMap {r : ℕ} (a : Fin r → T) (D : Fin r) :
    (Ideal.Quotient.mk (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootIdeal T a) (X D)) ^ 2 = algebraMap T (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T a) (a D) := by
  have h : algebraMap T (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T a) (a D) = Ideal.Quotient.mk (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootIdeal T a) (C (a D)) := rfl
  rw [h, ← sub_eq_zero, ← map_pow, ← RingHom.map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨D, rfl⟩

variable {r : ℕ} (a : Fin (r + 1) → T)

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootValues : Fin (r + 1) → AdjoinRoot (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial a) :=
  Fin.cases (AdjoinRoot.root _) (fun i => AdjoinRoot.of _ (Ideal.Quotient.mk _ (X i)))

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.algebraMap_adjoinRoot_eq_of (t : T) : algebraMap T (AdjoinRoot (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial a)) t =
    AdjoinRoot.of _ (algebraMap T (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T (Fin.tail a)) t) := by
  rw [AdjoinRoot.algebraMap_eq']; rfl

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientToAdjoinRoot : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T a →ₐ[T] AdjoinRoot (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial a) :=
  Ideal.Quotient.liftₐ _ (aeval (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootValues a)) (by
    have hle : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootIdeal T a ≤ RingHom.ker (aeval (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootValues a)).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨D, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      refine Fin.cases ?_ (fun i => ?_) D
      · have h := AdjoinRoot.eval₂_root (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial a)
        simp only [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_pow, aeval_X, aeval_C,
          _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootValues, Fin.cases_zero, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.algebraMap_adjoinRoot_eq_of]
        exact h
      · change aeval (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootValues a) (X i.succ ^ 2 - C (a i.succ)) = 0
        rw [map_sub, map_pow, aeval_X, aeval_C]
        simp only [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootValues, Fin.cases_succ]
        rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.algebraMap_adjoinRoot_eq_of, ← map_pow, ← RingHom.map_sub, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.mk_X_sq_eq_algebraMap (Fin.tail a) i,
          show Fin.tail a i = a i.succ from rfl, sub_self, map_zero]
    exact fun x hx => hle hx)

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientTailMap : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T (Fin.tail a) →ₐ[T] _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T a :=
  Ideal.Quotient.liftₐ _ (aeval fun i => Ideal.Quotient.mk (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootIdeal T a) (X i.succ)) (by
    have hle : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootIdeal T (Fin.tail a) ≤
        RingHom.ker (aeval fun i => Ideal.Quotient.mk (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootIdeal T a) (X i.succ)).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨D, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_pow, aeval_X, aeval_C]
      rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.mk_X_sq_eq_algebraMap a D.succ]
      exact sub_self _
    exact fun x hx => hle hx)

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotientRingHom : AdjoinRoot (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial a) →+* _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T a :=
  AdjoinRoot.lift (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientTailMap a).toRingHom (Ideal.Quotient.mk _ (X 0)) (by
    simp only [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.mk_X_sq_eq_algebraMap a 0, sub_self])

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotient : AdjoinRoot (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial a) →ₐ[T] _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T a :=
  { _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotientRingHom a with
    commutes' := fun t => by
      change _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotientRingHom a (algebraMap T _ t) = _
      rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.algebraMap_adjoinRoot_eq_of, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotientRingHom, AdjoinRoot.lift_of]
      exact (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientTailMap a).commutes t }

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientToAdjoinRoot_mk (p : MvPolynomial (Fin (r + 1)) T) :
    _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientToAdjoinRoot a (Ideal.Quotient.mk _ p) = aeval (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootValues a) p := rfl

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientTailMap_mk (p : MvPolynomial (Fin r) T) :
    _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientTailMap a (Ideal.Quotient.mk _ p) = aeval (fun i => Ideal.Quotient.mk (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootIdeal T a) (X i.succ)) p := rfl

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotient_root : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotient a (AdjoinRoot.root _) = Ideal.Quotient.mk _ (X 0) := by
  change _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotientRingHom a _ = _
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotientRingHom, AdjoinRoot.lift_root]

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotient_of (x : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T (Fin.tail a)) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotient a (AdjoinRoot.of _ x) = _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientTailMap a x := by
  change _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotientRingHom a _ = _
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotientRingHom, AdjoinRoot.lift_of]
  rfl

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotient_comp_squareRootQuotientToAdjoinRoot : (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotient a).comp (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientToAdjoinRoot a) = AlgHom.id T _ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientToAdjoinRoot_mk, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootValues, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotient_root]
  · simp [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientToAdjoinRoot_mk, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootValues, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotient_of, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientTailMap_mk]

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientToAdjoinRoot_comp_adjoinRootToSquareRootQuotient : (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientToAdjoinRoot a).comp (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotient a) = AlgHom.id T _ := by
  apply AdjoinRoot.algHom_ext'
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    simp [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientToAdjoinRoot_mk, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootValues, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotient_of, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientTailMap_mk]
  · simp [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientToAdjoinRoot_mk, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootValues, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotient_root]

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientEquivAdjoinRoot : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T a ≃ₐ[T] AdjoinRoot (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial a) :=
  AlgEquiv.ofAlgHom (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientToAdjoinRoot a) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotient a) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientToAdjoinRoot_comp_adjoinRootToSquareRootQuotient a) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.adjoinRootToSquareRootQuotient_comp_squareRootQuotientToAdjoinRoot a)

omit a in
theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotient_flat : ∀ (r : ℕ) (a : Fin r → T), Module.Flat T (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T a)
  | 0, a => by
    have h : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootIdeal T a = ⊥ := by rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootIdeal, Set.range_eq_empty, Ideal.span_empty]
    exact Module.Flat.of_linearEquiv
      ((Ideal.quotientEquivAlgOfEq T h).trans (AlgEquiv.quotientBot T _)).toLinearEquiv
  | r + 1, a => by
    haveI := squareRootQuotient_flat r (Fin.tail a)
    haveI : Module.Free (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T (Fin.tail a)) (AdjoinRoot (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial a)) :=
      (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial_monic a).free_adjoinRoot
    haveI : Module.Flat T (AdjoinRoot (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.headSquareRootPolynomial a)) := Module.Flat.trans T (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient T (Fin.tail a)) _
    exact Module.Flat.of_linearEquiv (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotientEquivAdjoinRoot a).toLinearEquiv

end

end Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotients
