import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivative
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.DerivationHom
section

open TrivSqZeroExt

universe w v

variable {n : ℕ} {S : Type w} [CommRing S] {N : Type v} [CommRing N]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (f : S →+* N) (c : Fin n → N) : S →+* TrivSqZeroExt N N where
  toFun s := inl (f s) + inr (∑ l, f (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C l s) * c l)
  map_one' := by
    ext <;> simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_one]
  map_mul' x y := by
    ext
    · simp
    · have hs : ∀ a b : TrivSqZeroExt N N, (a * b).snd = a.fst * b.snd + b.fst * a.snd := fun a b => by
        rw [snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring
      rw [hs]
      simp only [fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, add_zero, zero_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_mul, map_add,
        map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun l _ => by ring
  map_zero' := by
    ext <;> simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv]
  map_add' x y := by
    ext
    · simp
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_add, add_mul, Finset.sum_add_distrib]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_fst (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (f : S →+* N) (c : Fin n → N) (s : S) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom C f c s).fst = f s := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_snd (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (f : S →+* N) (c : Fin n → N) (s : S) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom C f c s).snd = ∑ l, f (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C l s) * c l := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_snd_coordinate (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (f : S →+* N) (c : Fin n → N) (m : Fin n) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom C f c (C.coord m)).snd = c m := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_snd]
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv_coord]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.ringHom_ext_of_fst_coordinates (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (η₁ η₂ : S →+* TrivSqZeroExt N N)
    (hf : ∀ s, (η₁ s).fst = (η₂ s).fst) (hτ : η₁.comp C.τ = η₂.comp C.τ) : η₁ = η₂ := by
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) ℤ) (TrivSqZeroExt N N) := (η₁.comp C.τ).toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  let g₁ : S →ₐ[MvPolynomial (Fin n) ℤ] TrivSqZeroExt N N := { η₁ with commutes' := fun r => rfl }
  let g₂ : S →ₐ[MvPolynomial (Fin n) ℤ] TrivSqZeroExt N N :=
    { η₂ with commutes' := fun r => (RingHom.congr_fun hτ r).symm }
  have h := Algebra.FormallyUnramified.ext' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.fstRingHom N) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.isNilpotent_ker_fstRingHom N) g₁ g₂ hf
  exact RingHom.ext fun s => AlgHom.congr_fun h s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.snd_eq_sum_partial_derivatives (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (f : S →+* N) (η : S →+* TrivSqZeroExt N N) (hf : ∀ s, (η s).fst = f s) (s : S) :
    (η s).snd = ∑ l, f (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C l s) * (η (C.coord l)).snd := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.ringHom_ext_of_fst_coordinates C η (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom C f (fun l => (η (C.coord l)).snd)) (fun s => by rw [hf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_fst]) ?_
  · have := congrArg TrivSqZeroExt.snd (RingHom.congr_fun h s)
    rw [this, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_snd]
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply]
      rw [eq_intCast MvPolynomial.C r, map_intCast, map_intCast, map_intCast]
    · intro m
      simp only [RingHom.comp_apply]
      change η (C.coord m) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom C f _ (C.coord m)
      ext
      · rw [hf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_fst]
      · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.derivationHom_snd_coordinate]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartDimensionComparison.DerivationHom
