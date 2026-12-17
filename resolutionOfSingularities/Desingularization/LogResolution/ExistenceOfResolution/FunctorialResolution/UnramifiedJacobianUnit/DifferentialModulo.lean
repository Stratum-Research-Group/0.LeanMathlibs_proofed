import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivative
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Unramified.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.DifferentialModulo
section

open TrivSqZeroExt

variable {n' : ℕ} {S' : Type*} [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.isNilpotent_ker_fst {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] :
    IsNilpotent (RingHom.ker ((TrivSqZeroExt.fstHom ℤ R M).toRingHom)) := by
  refine ⟨2, ?_⟩
  rw [pow_two, Ideal.zero_eq_bot, ← le_bot_iff, Ideal.mul_le]
  intro r hr s hs
  have hr' : r.fst = 0 := hr
  have hs' : s.fst = 0 := hs
  rw [Ideal.mem_bot]
  ext
  · simp [hr']
  · simp [hr', hs']

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (I : Ideal S') (N : Submodule (S' ⧸ I) (Fin n' → S' ⧸ I)) (s : S') :
    (Fin n' → S' ⧸ I) ⧸ N :=
  Submodule.Quotient.mk (fun l => Ideal.Quotient.mk I (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l s))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.partialDeriv_zero (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (l : Fin n') : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l 0 = 0 := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_add C' l 0 0
  simp only [add_zero] at h
  exact left_eq_add.mp h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_add (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (I : Ideal S') (N : Submodule (S' ⧸ I) (Fin n' → S' ⧸ I)) (x y : S') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' I N (x + y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' I N x + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' I N y := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo, ← Submodule.Quotient.mk_add]
  congr 1
  funext l
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_mul (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (I : Ideal S') (N : Submodule (S' ⧸ I) (Fin n' → S' ⧸ I)) (x y : S') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' I N (x * y) = Ideal.Quotient.mk I x • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' I N y + Ideal.Quotient.mk I y • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' I N x := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
  congr 1
  funext l
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_one (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (I : Ideal S') (N : Submodule (S' ⧸ I) (Fin n' → S' ⧸ I)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' I N 1 = 0 := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_one, map_zero]
  exact (Submodule.Quotient.mk_eq_zero N).2 N.zero_mem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_zero (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (I : Ideal S') (N : Submodule (S' ⧸ I) (Fin n' → S' ⧸ I)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' I N 0 = 0 := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.partialDeriv_zero, map_zero]
  exact (Submodule.Quotient.mk_eq_zero N).2 N.zero_mem

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (I : Ideal S') (N : Submodule (S' ⧸ I) (Fin n' → S' ⧸ I)) :
    S' →+* TrivSqZeroExt (S' ⧸ I) ((Fin n' → S' ⧸ I) ⧸ N) where
  toFun s := inl (Ideal.Quotient.mk I s) + inr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' I N s)
  map_one' := by
    ext
    · simp
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_one]
  map_mul' x y := by
    ext
    · simp
    · simp only [snd_mul, snd_add, snd_inl, snd_inr, fst_add, fst_inl, fst_inr, add_zero, zero_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_mul,
        op_smul_eq_smul]
  map_zero' := by
    ext
    · simp
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_zero]
  map_add' x y := by
    ext
    · simp
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo_add]

@[simp] theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero_fst (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (I : Ideal S') (N : Submodule (S' ⧸ I) (Fin n' → S' ⧸ I)) (s : S') :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero C' I N s).fst = Ideal.Quotient.mk I s := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero]

@[simp] theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero_snd (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (I : Ideal S') (N : Submodule (S' ⧸ I) (Fin n' → S' ⧸ I)) (s : S') :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero C' I N s).snd = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.differentialModulo C' I N s := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.toSquareZero]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedJacobianUnit.DifferentialModulo
