import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.PartialDerivatives
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivative
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.DualDerivations
open KaehlerDifferential TrivSqZeroExt

universe u w

section

variable {p : ℕ} {n : ℕ} {S S' : Type w} [CommRing S] [CommRing S'] {K : Type w} [Field K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv_one (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (l : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C l 1 = 0 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv_zero (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (l : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C l 0 = 0 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (Φ : S →+* S') (r : S' →+* K) (i : Fin n) : S →+* TrivSqZeroExt K K where
  toFun s := inl (r (Φ s)) + inr (r (Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C i s)))
  map_one' := by ext <;> simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv_one]
  map_mul' x y := by
    ext
    · simp
    · simp only [snd_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv_mul, map_add, map_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        snd_add, snd_inl, snd_inr, fst_add, fst_inl, fst_inr, zero_add, add_zero, mul_add, add_mul]
      ring
  map_zero' := by ext <;> simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv_zero]
  map_add' x y := by ext <;> simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap_fst (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (Φ : S →+* S') (r : S' →+* K) (i : Fin n) (s : S) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap C Φ r i s).fst = r (Φ s) := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap_snd (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (Φ : S →+* S') (r : S' →+* K) (i : Fin n) (s : S) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap C Φ r i s).snd = r (Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C i s)) := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap_char (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (Φ : S →+* S') (r : S' →+* K) (hr : r (p : S') = 0) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap C Φ r i (p : S) = 0 := by
  have hn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv C i (p : S) = 0 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv, Derivation.map_natCast]
  ext
  · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap]
    simpa using hr
  · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap, hn]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMapModChar (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (Φ : S →+* S') (r : S' →+* K) (hr : r (p : S') = 0) (i : Fin n) :
    (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* TrivSqZeroExt K K :=
  Ideal.Quotient.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap C Φ r i) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap_char C Φ r hr i, mul_zero])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.residueMapModChar (r : S' →+* K) (hr : r (p : S') = 0) : (S' ⧸ Ideal.span {((p : ℕ) : S')}) →+* K :=
  Ideal.Quotient.lift _ r (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hr, mul_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.exists_dual_derivation (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (Φ : S →+* S') (r : S' →+* K) (hr : r (p : S') = 0)
    (φb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* (S' ⧸ Ideal.span {((p : ℕ) : S')}))
    (hφb : φb.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ) (hsm : φb.FormallySmooth) (i : Fin n) :
    ∃ E : S' → K, (∀ x y, E (x + y) = E x + E y) ∧ (∀ x y, E (x * y) = r x * E y + r y * E x) ∧
      ∀ j, E (Φ (C.coord j)) = if j = i then 1 else 0 := by
  set R := S ⧸ Ideal.span {((p : ℕ) : S)}
  set A := S' ⧸ Ideal.span {((p : ℕ) : S')}
  let ρb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMapModChar C Φ r hr i
  letI : Algebra R A := φb.toAlgebra
  letI : Algebra R (TrivSqZeroExt K K) := ρb.toAlgebra
  letI : Algebra R K := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.fstRingHom K).comp ρb).toAlgebra
  haveI : Algebra.FormallySmooth R A := hsm
  have hcomm : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.residueMapModChar r hr).comp φb = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.fstRingHom K).comp ρb := by
    apply Ideal.Quotient.ringHom_ext
    ext s
    have h1 := RingHom.congr_fun hφb s
    simp only [RingHom.comp_apply] at h1 ⊢
    rw [h1]
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.residueMapModChar r hr (Ideal.Quotient.mk _ (Φ s)) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap C Φ r i s).fst
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap_fst]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.residueMapModChar]
  let f : A →ₐ[R] K := { _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.residueMapModChar r hr with commutes' := fun x => RingHom.congr_fun hcomm x }
  let g : TrivSqZeroExt K K →ₐ[R] K := { _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.fstRingHom K with commutes' := fun _ => rfl }
  have hg : Function.Surjective g := fun s => ⟨inl s, rfl⟩
  have hg' : IsNilpotent (RingHom.ker (g : TrivSqZeroExt K K →+* K)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.isNilpotent_ker_fstRingHom K
  let h := Algebra.FormallySmooth.liftOfSurjective f g hg hg'
  have hfst : ∀ a, (h a).fst = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.residueMapModChar r hr a := fun a =>
    Algebra.FormallySmooth.liftOfSurjective_apply f g hg hg' a
  refine ⟨fun s => (h (Ideal.Quotient.mk _ s)).snd, fun x y => by simp, fun x y => ?_, fun j => ?_⟩
  · simp only [map_mul, snd_mul, hfst, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.residueMapModChar, Ideal.Quotient.lift_mk]
    ring
  · have h1 : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S')}) (Φ (C.coord j)) =
        algebraMap R A (Ideal.Quotient.mk _ (C.coord j)) := (RingHom.congr_fun hφb (C.coord j)).symm
    simp only
    rw [h1, h.commutes]
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap C Φ r i (C.coord j)).snd = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.dualNumberMap_snd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.partialDeriv_coordinate]
    split_ifs <;> simp

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogCoordinates.DualDerivations
