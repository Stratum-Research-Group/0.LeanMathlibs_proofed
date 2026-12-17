import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.Flatness
section

open Algebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.flat_of_formallySmooth_of_essFiniteType {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [FormallySmooth R S] [EssFiniteType R S] : Module.Flat R S := by
  obtain ⟨m, g, hg⟩ := (FiniteType.iff_quotient_mvPolynomial''
    (R := R) (S := EssFiniteType.subalgebra R S)).mp inferInstance
  let f : MvPolynomial (Fin m) R →ₐ[R] S := (IsScalarTower.toAlgHom R _ S).comp g
  let M : Submonoid (MvPolynomial (Fin m) R) := (IsUnit.submonoid S).comap f.toRingHom
  have hf : ∀ y : M, IsUnit (f y) := fun y => y.2
  let φ : Localization M →ₐ[R] S := IsLocalization.liftAlgHom (M := M) (f := f) hf
  have hφ : Function.Surjective φ := by
    intro s
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (EssFiniteType.submonoid R S) s
    obtain ⟨a', rfl⟩ := hg a
    obtain ⟨b', hb'⟩ := hg (b : EssFiniteType.subalgebra R S)
    have hbM : b' ∈ M := by
      show IsUnit (f b')
      simp only [f, AlgHom.comp_apply, hb']
      exact b.2
    refine ⟨IsLocalization.mk' (Localization M) a' ⟨b', hbM⟩, ?_⟩
    simp only [φ, IsLocalization.liftAlgHom_apply]
    rw [IsLocalization.lift_mk'_spec]
    have e1 : f.toRingHom a' = algebraMap _ S (g a') := rfl
    have e2 : f.toRingHom b' = algebraMap _ S (b : EssFiniteType.subalgebra R S) := by
      rw [← hb']; rfl
    rw [e1, e2]
    exact (IsLocalization.mk'_spec' S (g a') b).symm
  exact FormallySmooth.flat_of_algHom_of_isNoetherianRing φ hφ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_span_of_algebraMap_mul_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (c x : R) (hcx : ∀ a b : R, c * a = x * b → x ∣ a) {y z : S}
    (h : algebraMap R S c * y = algebraMap R S x * z) : y ∈ Ideal.span {algebraMap R S x} := by
  let f : Fin 2 → R := ![c, -x]
  let w : Fin 2 → S := ![y, z]
  have hsum : ∑ i, f i • w i = 0 := by
    simp only [Fin.sum_univ_two, f, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.smul_def, map_neg, neg_mul, h, add_neg_cancel]
  obtain ⟨k, a, y', hx, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := S)
    (f := f) (x := w) (by convert hsum using 0)
  have hy : y = ∑ j, a 0 j • y' j := hx 0
  rw [hy]
  refine Ideal.sum_mem _ (fun j _ => ?_)
  have h0 := hz j
  simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul] at h0
  obtain ⟨d, hd⟩ := hcx (a 0 j) (a 1 j) (by rw [← sub_eq_zero, ← h0]; ring)
  rw [hd, Algebra.smul_def, map_mul, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_span_X_of_intCast_mul_eq {n : ℕ} {S : Type*} [CommRing S] (τ : MvPolynomial (Fin n) ℤ →+* S)
    (hτ : τ.Flat) (l : Fin n) (c : ℤ) (hc : c ≠ 0) {y z : S}
    (h : (c : S) * y = τ (MvPolynomial.X l) * z) : y ∈ Ideal.span {τ (MvPolynomial.X l)} := by
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S := τ.toAlgebra
  have : Module.Flat (MvPolynomial (Fin n) ℤ) S := hτ
  have hndvd : ¬ (MvPolynomial.X l : MvPolynomial (Fin n) ℤ) ∣ MvPolynomial.C c := by
    rw [← MvPolynomial.monomial_zero', MvPolynomial.X_dvd_monomial]
    simp [hc]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_span_of_algebraMap_mul_eq (R := MvPolynomial (Fin n) ℤ) (MvPolynomial.C c) (MvPolynomial.X l)
    (fun a b hab => ?_) (z := z) ?_
  · exact (MvPolynomial.X_dvd_mul_iff.mp ⟨b, hab⟩).resolve_left hndvd
  · show τ (MvPolynomial.C c) * y = τ (MvPolynomial.X l) * z
    rw [eq_intCast MvPolynomial.C c, map_intCast]
    exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.flat_of_formallyEtale_of_essFiniteType {n : ℕ} {S : Type*} [CommRing S] (τ : MvPolynomial (Fin n) ℤ →+* S)
    (h1 : τ.FormallyEtale) (h2 : τ.EssFiniteType) : τ.Flat := by
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S := τ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := h1
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S := h2
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.flat_of_formallySmooth_of_essFiniteType (R := MvPolynomial (Fin n) ℤ) (S := S)

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.Flatness
