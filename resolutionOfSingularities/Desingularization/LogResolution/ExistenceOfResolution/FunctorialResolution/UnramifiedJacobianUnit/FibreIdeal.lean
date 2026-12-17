import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.JacobianDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.DifferentialModulo
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.FibreIdeal
section

open TrivSqZeroExt

variable {n n' : ℕ} {S S' : Type*} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_comp_eq_zero (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (Φ : S →+* S') (I : Ideal S')
    (N : Submodule (S' ⧸ I) (Fin n' → S' ⧸ I)) (h : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' I N (Φ (C.coord i)) = 0) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' I N (Φ s) = 0 := by
  let _ := C.τ.toAlgebra
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  let f0 : S →+* TrivSqZeroExt (S' ⧸ I) ((Fin n' → S' ⧸ I) ⧸ N) :=
    (inlHom (S' ⧸ I) ((Fin n' → S' ⧸ I) ⧸ N)).comp ((Ideal.Quotient.mk I).comp Φ)
  let _ : Algebra (MvPolynomial (Fin n) ℤ) (TrivSqZeroExt (S' ⧸ I) ((Fin n' → S' ⧸ I) ⧸ N)) :=
    (f0.comp C.τ).toAlgebra
  have key : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero C' I N).comp Φ).comp C.τ = f0.comp C.τ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [show (MvPolynomial.C r : MvPolynomial (Fin n) ℤ) = (r : MvPolynomial (Fin n) ℤ) from by simp]
      simp only [map_intCast]
    · intro m
      have hm := h m
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord] at hm
      ext
      · simp [f0]
      · simp [f0, hm]
  let g1 : S →ₐ[MvPolynomial (Fin n) ℤ] TrivSqZeroExt (S' ⧸ I) ((Fin n' → S' ⧸ I) ⧸ N) :=
    { (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero C' I N).comp Φ with commutes' := fun r => RingHom.congr_fun key r }
  let g2 : S →ₐ[MvPolynomial (Fin n) ℤ] TrivSqZeroExt (S' ⧸ I) ((Fin n' → S' ⧸ I) ⧸ N) :=
    { f0 with commutes' := fun r => rfl }
  have hg := Algebra.FormallyUnramified.ext'
    (TrivSqZeroExt.fstHom ℤ (S' ⧸ I) ((Fin n' → S' ⧸ I) ⧸ N)).toRingHom
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.isNilpotent_ker_fst g1 g2 (fun x => by simp [g1, g2, f0])
  have h2 := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hg s)
  simpa [g1, g2, f0] using h2

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal (p : ℕ) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') : Ideal S' := Ideal.span {C'.equation p}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_fibreFunction_eq_zero {p : ℕ} (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (N : Submodule (S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') (Fin n' → S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C'))
    (h : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') N (L.Φ (C.coord i)) = 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') N (C'.equation p) = 0 := by
  have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_comp_eq_zero C C' L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') N h (C.equation p)
  rw [L.map_relation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_mul] at h0
  have hF : Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') (C'.equation p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [hF, zero_smul, add_zero] at h0
  exact ((L.v_unit.map (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C'))).smul_eq_zero).1 h0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero_fibreIdeal_eq_zero {p : ℕ} (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (N : Submodule (S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') (Fin n' → S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C'))
    (h : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') N (L.Φ (C.coord i)) = 0) : ∀ a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') N a = 0 := by
  intro a ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  have hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') N (C'.equation p) = 0 := by
    ext
    · simpa using Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_fibreFunction_eq_zero C C' L N h]
  rw [map_mul, hF, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_coord_eq_zero {p : ℕ} (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (φq : (S ⧸ Ideal.span {C.equation p}) →+* (S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C'))
    (hφ : φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp L.Φ) (hU : φq.FormallyUnramified)
    (N : Submodule (S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') (Fin n' → S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C'))
    (h : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') N (L.Φ (C.coord i)) = 0) (l : Fin n') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') N (C'.coord l) = 0 := by
  let _ := φq.toAlgebra
  have _ : Algebra.FormallyUnramified (S ⧸ Ideal.span {C.equation p}) (S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') := hU
  let psiQ := Ideal.Quotient.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') N) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero_fibreIdeal_eq_zero C C' L N h)
  let _ : Algebra (S ⧸ Ideal.span {C.equation p})
      (TrivSqZeroExt (S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') ((Fin n' → S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') ⧸ N)) :=
    ((inlHom (S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') ((Fin n' → S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') ⧸ N)).comp φq).toAlgebra
  have hc : ∀ q, psiQ (φq q) = inl (φq q) := by
    intro q
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hs := RingHom.congr_fun hφ s
    simp only [RingHom.comp_apply] at hs
    rw [hs]
    ext
    · simp [psiQ]
    · simpa [psiQ] using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_comp_eq_zero C C' L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') N h s
  let g1 : (S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') →ₐ[S ⧸ Ideal.span {C.equation p}]
      TrivSqZeroExt (S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') ((Fin n' → S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') ⧸ N) :=
    { psiQ with commutes' := hc }
  let g2 : (S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') →ₐ[S ⧸ Ideal.span {C.equation p}]
      TrivSqZeroExt (S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') ((Fin n' → S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') ⧸ N) :=
    { inlHom (S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') ((Fin n' → S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') ⧸ N) with commutes' := fun q => rfl }
  have e1 : ∀ s, g1 (Ideal.Quotient.mk _ s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') N s :=
    fun s => Ideal.Quotient.lift_mk _ _ _
  have e2 : ∀ x, g2 x = inl x := fun _ => rfl
  have hg := Algebra.FormallyUnramified.ext'
    (TrivSqZeroExt.fstHom ℤ (S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') ((Fin n' → S' ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.fibreIdeal p C') ⧸ N)).toRingHom
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.isNilpotent_ker_fst g1 g2 (fun x => by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      change (g1 (Ideal.Quotient.mk _ s)).fst = (g2 (Ideal.Quotient.mk _ s)).fst
      rw [e1, e2]
      simp)
  have h2 := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hg (Ideal.Quotient.mk _ (C'.coord l)))
  rw [e1, e2] at h2
  simpa using h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.FibreIdeal
