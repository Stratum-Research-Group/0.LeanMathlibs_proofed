import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Unramified.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.EtaleDifferentials
section
open KaehlerDifferential

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.kaehler_subsingleton_of_localization {R S' Bx : Type*} [CommRing R] [CommRing S'] [CommRing Bx] [Algebra R S'] [Algebra S' Bx]
    [Algebra R Bx] [IsScalarTower R S' Bx] [Algebra.FormallyUnramified R S']
    (hg : ∀ y : Bx, ∃ s m : S', IsUnit (algebraMap S' Bx m) ∧ algebraMap S' Bx m * y = algebraMap S' Bx s) :
    Subsingleton Ω[Bx⁄R] := by
  have hzero : ∀ s : S', D R Bx (algebraMap S' Bx s) = 0 := by
    intro s
    rw [← KaehlerDifferential.map_D R R S' Bx, Subsingleton.elim (D R S' s) 0, map_zero]
  have hD : ∀ y : Bx, D R Bx y = 0 := by
    intro y
    obtain ⟨s, m, hu, he⟩ := hg y
    have h := congrArg (D R Bx) he
    rw [Derivation.leibniz, hzero, hzero, smul_zero, add_zero] at h
    exact (hu.smul_eq_zero).1 h
  rw [← Submodule.subsingleton_iff Bx, ← subsingleton_iff_bot_eq_top,
    ← KaehlerDifferential.span_range_derivation, eq_comm, Submodule.span_eq_bot]
  rintro _ ⟨y, rfl⟩
  exact hD y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.span_eq_top_of_etale {Λ S' Bx : Type*} [CommRing Λ] [CommRing S'] [CommRing Bx] [Algebra Λ S'] [Algebra Λ Bx]
    {n : ℕ} (t' : Fin n → S') (g : S' →ₐ[Λ] Bx)
    (hE : (MvPolynomial.aeval (R := Λ) t').toRingHom.FormallyEtale)
    (hg : ∀ y : Bx, ∃ s m : S', IsUnit (g m) ∧ g m * y = g s) :
    Submodule.span Bx (Set.range fun k => D Λ Bx (g (t' k))) = ⊤ := by
  letI : Algebra (MvPolynomial (Fin n) Λ) S' := (MvPolynomial.aeval (R := Λ) t').toRingHom.toAlgebra
  letI : Algebra S' Bx := g.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) Λ) Bx := (g.comp (MvPolynomial.aeval (R := Λ) t')).toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) Λ) S' Bx := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower Λ (MvPolynomial (Fin n) Λ) Bx := IsScalarTower.of_algebraMap_eq (fun c => by
    change _ = g (MvPolynomial.aeval t' (MvPolynomial.C c))
    rw [MvPolynomial.aeval_C, AlgHom.commutes])
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) Λ) S' := hE
  have : Subsingleton Ω[Bx⁄MvPolynomial (Fin n) Λ] := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.kaehler_subsingleton_of_localization (R := MvPolynomial (Fin n) Λ) hg
  set N := Submodule.span Bx (Set.range fun k => D Λ Bx (g (t' k)))
  have hmap : ∀ y : Ω[MvPolynomial (Fin n) Λ⁄Λ],
      KaehlerDifferential.map Λ Λ (MvPolynomial (Fin n) Λ) Bx y ∈ N := by
    intro y
    have hy : y ∈ Submodule.span (MvPolynomial (Fin n) Λ)
        (Set.range (KaehlerDifferential.mvPolynomialBasis Λ (Fin n))) := by
      rw [(KaehlerDifferential.mvPolynomialBasis Λ (Fin n)).span_eq]; trivial
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D]
      exact Submodule.subset_span ⟨i, by
        change _ = D Λ Bx (g (MvPolynomial.aeval t' (MvPolynomial.X i)))
        rw [MvPolynomial.aeval_X]⟩
    | zero => rw [map_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
    | smul a x _ hx =>
      rw [LinearMap.map_smul, ← algebraMap_smul Bx a]
      exact N.smul_mem _ hx
  rw [eq_top_iff]
  rintro ω -
  have hk : ω ∈ LinearMap.ker (KaehlerDifferential.map Λ (MvPolynomial (Fin n) Λ) Bx Bx) := by
    rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
  rw [← KaehlerDifferential.range_mapBaseChange] at hk
  obtain ⟨x, rfl⟩ := hk
  induction x using TensorProduct.inductionOn with
  | tmul b y => rw [KaehlerDifferential.mapBaseChange_tmul]; exact N.smul_mem b (hmap y)
  | add x y hx hy => rw [map_add]; exact N.add_mem hx hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.mem_span_of_invertible_matrix {Bx Ω : Type*} [CommRing Bx] [AddCommGroup Ω] [Module Bx Ω] {n : ℕ} (v w : Fin n → Ω)
    (Mx : Matrix (Fin n) (Fin n) Bx) (hw : ∀ i, w i = ∑ k, Mx i k • v k) (hdet : IsUnit Mx.det) (k : Fin n) :
    v k ∈ Submodule.span Bx (Set.range w) := by
  have key : ∑ i, Mx.adjugate k i • w i = Mx.det • v k := by
    simp_rw [hw, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hmul : ∀ j, ∑ i, Mx.adjugate k i * Mx i j = (Mx.adjugate * Mx) k j := fun j => by
      rw [Matrix.mul_apply]
    simp_rw [hmul, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hmem : Mx.det • v k ∈ Submodule.span Bx (Set.range w) := by
    rw [← key]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h := Submodule.smul_mem _ (↑hdet.unit⁻¹ : Bx) hmem
  rwa [smul_smul, IsUnit.val_inv_mul, one_smul] at h

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.EtaleDifferentials
