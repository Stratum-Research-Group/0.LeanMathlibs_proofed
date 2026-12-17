import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.IndependenceOfCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.NoetherianAndFlat
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.RegularSequence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.RingTheory.Flat.TorsionFree
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.IndependenceOfCoordinates
section
open scoped TensorProduct

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.map_zmod_eq_zero_of_aeval_coords_mem_span {Λ : Type*} [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] {n : ℕ} {T : Type*}
    [CommRing T] [Algebra Λ T] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) (hft : (algebraMap Λ T).FiniteType) (p : ℕ) [hp : Fact p.Prime]
    (r : Ideal T) [r.IsPrime] (hpr : (p : T) ∈ r) (l : Fin n) (hl1 : 1 ≤ C.α l) (hlr : C.coord l ∈ r)
    (φ : Λ →+* ZMod p) (R : MvPolynomial {j // j ≠ l} Λ)
    (hR : ∃ m ∉ r, m * MvPolynomial.aeval (R := Λ) (fun j : {j // j ≠ l} => C.coord j.1) R ∈ Ideal.span {C.equation p}) :
    MvPolynomial.map φ R = 0 := by
  classical
  obtain ⟨m, hm, hmR⟩ := hR
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmR
  obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.exists_boundaryMonomial_eq_coord_mul C l hl1
  letI : Algebra (MvPolynomial (Fin n) ℤ) T := C.τ.toAlgebra
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.flat_coordinates M C hft
  let ρ : MvPolynomial (Fin n) ℤ →+* MvPolynomial {j // j ≠ l} (ZMod p) :=
    MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial {j // j ≠ l} (ZMod p)))
      (fun i => if h : i = l then 0 else MvPolynomial.X ⟨i, h⟩)
  letI : Algebra (MvPolynomial (Fin n) ℤ) (MvPolynomial {j // j ≠ l} (ZMod p)) := ρ.toAlgebra
  let iR : T →ₐ[MvPolynomial (Fin n) ℤ] (MvPolynomial {j // j ≠ l} (ZMod p)) ⊗[MvPolynomial (Fin n) ℤ] T :=
    Algebra.TensorProduct.includeRight
  let aL := algebraMap (MvPolynomial {j // j ≠ l} (ZMod p))
    ((MvPolynomial {j // j ≠ l} (ZMod p)) ⊗[MvPolynomial (Fin n) ℤ] T)
  have hτ : ∀ c, iR (C.τ c) = aL (ρ c) := by
    intro c
    have h1 : iR (algebraMap (MvPolynomial (Fin n) ℤ) T c) = algebraMap (MvPolynomial (Fin n) ℤ) _ c :=
      iR.commutes c
    exact h1.trans rfl
  have htl : iR (C.coord l) = 0 := by
    rw [show C.coord l = C.τ (MvPolynomial.X l) from rfl, hτ]
    simp [ρ]
  have hpz : iR (p : T) = 0 := by
    rw [map_natCast, ← map_natCast aL p, CharP.cast_eq_zero, map_zero]
  have hFF : iR (C.equation p) = 0 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, hw, map_sub, map_mul, map_mul, htl, hpz]; ring
  have hy : iR (MvPolynomial.aeval (R := Λ) (fun j : {j // j ≠ l} => C.coord j.1) R) =
      aL (MvPolynomial.map φ R) := by
    have h : iR.toRingHom.comp (MvPolynomial.aeval (R := Λ) (fun j : {j // j ≠ l} => C.coord j.1)).toRingHom =
        aL.comp (MvPolynomial.map φ) := by
      apply MvPolynomial.ringHom_ext
      · intro x
        have := IsLocalization.ringHom_ext M (j := (iR.toRingHom.comp
            (MvPolynomial.aeval (R := Λ) (fun j : {j // j ≠ l} => C.coord j.1)).toRingHom).comp MvPolynomial.C)
          (k := (aL.comp (MvPolynomial.map φ)).comp MvPolynomial.C) (RingHom.ext_int _ _)
        exact RingHom.congr_fun this x
      · intro j
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
          MvPolynomial.map_X]
        rw [show C.coord j.1 = C.τ (MvPolynomial.X j.1) from rfl, hτ]
        simp [ρ, j.2]
    exact RingHom.congr_fun h R
  have hzero : (MvPolynomial.map φ R) • iR m = 0 := by
    rw [Algebra.smul_def, ← hy, ← map_mul, mul_comm, ← ha, map_mul, hFF, mul_zero]
  by_contra hne
  have hreg : IsSMulRegular ((MvPolynomial {j // j ≠ l} (ZMod p)) ⊗[MvPolynomial (Fin n) ℤ] T)
      (MvPolynomial.map φ R) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hne)
  have hm0 : iR m = 0 :=
    hreg (show (MvPolynomial.map φ R) • iR m = (MvPolynomial.map φ R) • 0 by rw [hzero, smul_zero])
  haveI : CharP (T ⧸ r) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk r), Ideal.Quotient.eq_zero_iff_mem]; exact hpr)
  let z0 : ZMod p →+* T ⧸ r := ZMod.castHom (dvd_refl p) (T ⧸ r)
  let f0r : MvPolynomial {j // j ≠ l} (ZMod p) →+* T ⧸ r :=
    MvPolynomial.eval₂Hom z0 (fun j => Ideal.Quotient.mk r (C.coord j.1))
  have hf0 : ∀ c, f0r (ρ c) = Ideal.Quotient.mk r (C.τ c) := by
    intro c
    have h : f0r.comp ρ = (Ideal.Quotient.mk r).comp C.τ := by
      apply MvPolynomial.ringHom_ext
      · intro x
        exact RingHom.congr_fun (RingHom.ext_int ((f0r.comp ρ).comp MvPolynomial.C)
          (((Ideal.Quotient.mk r).comp C.τ).comp MvPolynomial.C)) x
      · intro i
        by_cases hi : i = l
        · subst hi
          simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_X', dif_pos rfl, map_zero]
          exact ((Ideal.Quotient.eq_zero_iff_mem).mpr hlr).symm
        · simp [ρ, f0r, hi, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord]
    exact RingHom.congr_fun h c
  let f0 : MvPolynomial {j // j ≠ l} (ZMod p) →ₐ[MvPolynomial (Fin n) ℤ] T ⧸ r :=
    { f0r with commutes' := fun c => hf0 c }
  let g0 : T →ₐ[MvPolynomial (Fin n) ℤ] T ⧸ r :=
    { Ideal.Quotient.mk r with commutes' := fun _ => rfl }
  let θ := Algebra.TensorProduct.lift f0 g0 (fun _ _ => Commute.all _ _)
  have hθ : θ (iR m) = Ideal.Quotient.mk r m := by
    simp [θ, iR, g0]
  rw [hm0, map_zero] at hθ
  exact hm ((Ideal.Quotient.eq_zero_iff_mem).mp hθ.symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.algebraicIndependent_coords_of_mem_prime {Λ : Type*} [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] {n : ℕ} {T D : Type*}
    [CommRing T] [CommRing D] [IsDomain D] [Algebra Λ T] [Algebra Λ D]
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) (hft : (algebraMap Λ T).FiniteType) (p : ℕ) [hp : Fact p.Prime]
    (r : Ideal T) [r.IsPrime] (hpr : (p : T) ∈ r) (l : Fin n) (hl1 : 1 ≤ C.α l) (hlr : C.coord l ∈ r)
    (γ : T →ₐ[Λ] D) (hker : ∀ y, γ y = 0 → ∃ m ∉ r, m * y ∈ Ideal.span {C.equation p}) (hpD : γ (p : T) ≠ 0) :
    AlgebraicIndependent Λ (fun j : {j // j ≠ l} => γ (C.coord j.1)) := by
  have hunitT : ∀ x : Λ, IsUnit x → algebraMap Λ T x ∉ r := fun x hx h =>
    Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ h (hx.map _))
  have hM : ∀ m ∈ M, ¬ (p : ℤ) ∣ m := by
    intro m hm ⟨k, hk⟩
    apply hunitT _ (IsLocalization.map_units Λ (⟨m, hm⟩ : M))
    rw [algebraMap_int_eq, eq_intCast, map_intCast]
    change ((m : ℤ) : T) ∈ r
    rw [hk]
    push_cast
    exact Ideal.mul_mem_right _ _ hpr
  obtain ⟨φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.exists_ringHom_zmod_ker_le_span_p Λ M p hM
  have h0M : (0 : ℤ) ∉ M := by
    intro h0
    apply hunitT _ (IsLocalization.map_units Λ (⟨0, h0⟩ : M))
    simp
  haveI : IsDomain Λ :=
    IsLocalization.isDomain_of_le_nonZeroDivisors Λ (le_nonZeroDivisors_of_noZeroDivisors h0M)
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.isNoetherianRing_of_isLocalization_int Λ M
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.algebraicIndependent_of_coeff_mem_span _ (p : Λ)
  · intro h
    exact hunitT _ (Ideal.span_singleton_eq_top.mp h) (by rw [map_natCast]; exact hpr)
  · simpa using hpD
  · intro R hR s
    have h1 : γ (MvPolynomial.aeval (R := Λ) (fun j : {j // j ≠ l} => C.coord j.1) R) = 0 := by
      rw [← hR]
      exact congrArg (fun F => F R) (MvPolynomial.comp_aeval (R := Λ) (fun j : {j // j ≠ l} => C.coord j.1) γ)
    obtain ⟨m, hm, hmem⟩ := hker _ h1
    have hz := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.map_zmod_eq_zero_of_aeval_coords_mem_span M C hft p r hpr l hl1 hlr φ R ⟨m, hm, hmem⟩
    apply hφ
    rw [← MvPolynomial.coeff_map, hz, MvPolynomial.coeff_zero_apply]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.IndependenceOfCoordinates
