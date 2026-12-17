import Mathlib
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotients
universe u

section

open MvPolynomial

variable (T : Type u) [CommRing T]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicIdeal {r : ℕ} (p : Fin r → Polynomial T) : Ideal (MvPolynomial (Fin r) T) :=
  Ideal.span (Set.range fun D : Fin r => Polynomial.aeval (X D : MvPolynomial (Fin r) T) (p D))

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient {r : ℕ} (p : Fin r → Polynomial T) : Type u := MvPolynomial (Fin r) T ⧸ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicIdeal T p

variable {T}

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.headPolynomial {r : ℕ} (p : Fin (r + 1) → Polynomial T) : Polynomial (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T (Fin.tail p)) :=
  (p 0).map (algebraMap T (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T (Fin.tail p)))

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.aeval_mk_X_eq_zero {r : ℕ} (p : Fin r → Polynomial T) (D : Fin r) :
    Polynomial.aeval (Ideal.Quotient.mk (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicIdeal T p) (X D)) (p D) = 0 := by
  have h := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ T (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicIdeal T p)) (X D) (p D)
  rw [Ideal.Quotient.mkₐ_eq_mk] at h
  rw [h, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨D, rfl⟩

variable {r : ℕ} (p : Fin (r + 1) → Polynomial T)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootValues : Fin (r + 1) → AdjoinRoot (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.headPolynomial p) :=
  Fin.cases (AdjoinRoot.root _) (fun i => AdjoinRoot.of _ (Ideal.Quotient.mk _ (X i)))

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientToAdjoinRoot : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T p →ₐ[T] AdjoinRoot (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.headPolynomial p) :=
  Ideal.Quotient.liftₐ _ (aeval (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootValues p)) (by
    have hle : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicIdeal T p ≤ RingHom.ker (aeval (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootValues p)).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨D, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change aeval (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootValues p) (Polynomial.aeval (X D) (p D)) = 0
      rw [← Polynomial.aeval_algHom_apply, aeval_X]
      refine Fin.cases ?_ (fun i => ?_) D
      · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootValues, Fin.cases_zero]
        rw [← Polynomial.aeval_map_algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T (Fin.tail p)), AdjoinRoot.aeval_eq,
          AdjoinRoot.mk_self]
      · simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootValues, Fin.cases_succ]
        have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom T (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T (Fin.tail p))
          (AdjoinRoot (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.headPolynomial p))) (Ideal.Quotient.mk _ (X i)) (p i.succ)
        rw [IsScalarTower.coe_toAlgHom'] at h
        rw [← AdjoinRoot.algebraMap_eq, h, show p i.succ = Fin.tail p i from rfl, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.aeval_mk_X_eq_zero, map_zero]
    exact fun x hx => hle hx)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientTailMap : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T (Fin.tail p) →ₐ[T] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T p :=
  Ideal.Quotient.liftₐ _ (aeval fun i => Ideal.Quotient.mk (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicIdeal T p) (X i.succ)) (by
    have hle : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicIdeal T (Fin.tail p) ≤
        RingHom.ker (aeval fun i => Ideal.Quotient.mk (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicIdeal T p) (X i.succ)).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨D, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change aeval _ (Polynomial.aeval (X D) (Fin.tail p D)) = 0
      rw [← Polynomial.aeval_algHom_apply, aeval_X]
      exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.aeval_mk_X_eq_zero p D.succ
    exact fun x hx => hle hx)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientTailMap_comp_algebraMap : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientTailMap p).toRingHom.comp (algebraMap T (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T (Fin.tail p))) =
    algebraMap T (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T p) := RingHom.ext fun t => (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientTailMap p).commutes t

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotientRingHom : AdjoinRoot (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.headPolynomial p) →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T p :=
  AdjoinRoot.lift (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientTailMap p).toRingHom (Ideal.Quotient.mk _ (X 0)) (by
    rw [Polynomial.eval₂_map, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientTailMap_comp_algebraMap, ← Polynomial.aeval_def]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.aeval_mk_X_eq_zero p 0)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotient : AdjoinRoot (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.headPolynomial p) →ₐ[T] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T p :=
  { _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotientRingHom p with
    commutes' := fun t => by
      change _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotientRingHom p (algebraMap T _ t) = _
      rw [AdjoinRoot.algebraMap_eq', _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotientRingHom]
      change AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ (algebraMap T (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T (Fin.tail p)) t)) = _
      rw [AdjoinRoot.lift_of]
      exact (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientTailMap p).commutes t }

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientToAdjoinRoot_mk (q : MvPolynomial (Fin (r + 1)) T) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientToAdjoinRoot p (Ideal.Quotient.mk _ q) = aeval (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootValues p) q := rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientTailMap_mk (q : MvPolynomial (Fin r) T) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientTailMap p (Ideal.Quotient.mk _ q) = aeval (fun i => Ideal.Quotient.mk (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicIdeal T p) (X i.succ)) q := rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotient_root : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotient p (AdjoinRoot.root _) = Ideal.Quotient.mk _ (X 0) := by
  change _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotientRingHom p _ = _
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotientRingHom, AdjoinRoot.lift_root]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotient_of (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T (Fin.tail p)) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotient p (AdjoinRoot.of _ x) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientTailMap p x := by
  change _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotientRingHom p _ = _
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotientRingHom, AdjoinRoot.lift_of]
  rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotient_comp_monicQuotientToAdjoinRoot : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotient p).comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientToAdjoinRoot p) = AlgHom.id T _ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientToAdjoinRoot_mk, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootValues, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotient_root]
  · simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientToAdjoinRoot_mk, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootValues, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotient_of, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientTailMap_mk]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientToAdjoinRoot_comp_adjoinRootToMonicQuotient : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientToAdjoinRoot p).comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotient p) = AlgHom.id T _ := by
  apply AdjoinRoot.algHom_ext'
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientToAdjoinRoot_mk, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootValues, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotient_of, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientTailMap_mk]
  · simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientToAdjoinRoot_mk, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootValues, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotient_root]

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientEquivAdjoinRoot : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T p ≃ₐ[T] AdjoinRoot (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.headPolynomial p) :=
  AlgEquiv.ofAlgHom (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientToAdjoinRoot p) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotient p) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientToAdjoinRoot_comp_adjoinRootToMonicQuotient p) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.adjoinRootToMonicQuotient_comp_monicQuotientToAdjoinRoot p)

omit p in
theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotient_flat : ∀ (r : ℕ) (p : Fin r → Polynomial T), (∀ D, (p D).Monic) → Module.Flat T (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T p)
  | 0, p, _ => by
    have h : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicIdeal T p = ⊥ := by rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicIdeal, Set.range_eq_empty, Ideal.span_empty]
    exact Module.Flat.of_linearEquiv
      ((Ideal.quotientEquivAlgOfEq T h).trans (AlgEquiv.quotientBot T _)).toLinearEquiv
  | r + 1, p, hp => by
    haveI := monicQuotient_flat r (Fin.tail p) (fun D => hp D.succ)
    haveI : Module.Free (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T (Fin.tail p)) (AdjoinRoot (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.headPolynomial p)) :=
      ((hp 0).map _).free_adjoinRoot
    haveI : Module.Flat T (AdjoinRoot (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.headPolynomial p)) := Module.Flat.trans T (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotient T (Fin.tail p)) _
    exact Module.Flat.of_linearEquiv (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.monicQuotientEquivAdjoinRoot p).toLinearEquiv

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.MonicQuotients
