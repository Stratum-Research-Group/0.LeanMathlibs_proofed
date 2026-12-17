import Mathlib
open Algebra MvPolynomial
open scoped TensorProduct
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology

theorem firstCotangentHomology_subsingleton_comp_of_flat (R : Type u) (S T : Type u) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Module.Flat S T] (h1 : Subsingleton (H1Cotangent R S)) (h2 : Subsingleton (H1Cotangent S T)) :
    Subsingleton (H1Cotangent R T) := by
  have key : ∀ x : H1Cotangent R T, x = 0 := by
    intro x
    obtain ⟨z, rfl⟩ := (H1Cotangent.exact_liftBaseChange_map_of_flat R S T x).1 (Subsingleton.elim _ _)
    have hz : z = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [hz, map_zero]
  exact ⟨fun x y => by rw [key x, key y]⟩

theorem firstCotangentHomology_subsingleton_localization (R : Type u) {S : Type u} (T : Type u) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] (M : Submonoid S) [IsLocalization M T] (h1 : Subsingleton (H1Cotangent R S)) :
    Subsingleton (H1Cotangent R T) := by
  have key : ∀ x : H1Cotangent R T, x = 0 := by
    intro x
    obtain ⟨⟨y, m⟩, hy⟩ := IsLocalizedModule.surj M (H1Cotangent.map R R S T) x
    rw [Subsingleton.elim y 0, map_zero] at hy
    exact (IsLocalizedModule.smul_inj (H1Cotangent.map R R S T) m _ _).1 (by rw [hy, smul_zero])
  exact ⟨fun x y => by rw [key x, key y]⟩

theorem firstCotangentHomology_subsingleton_hypersurface {R : Type u} {S : Type u} {ι : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    (P : Generators R S ι) (F : MvPolynomial ι R) (hk : RingHom.ker (aeval P.val : MvPolynomial ι R →ₐ[R] S) = Ideal.span {F})
    (i : ι) (hi : aeval P.val (pderiv i F) ≠ 0) : Subsingleton (H1Cotangent R S) := by
  have hk' : P.ker = Ideal.span {F} := P.ker_eq_ker_aeval_val.trans hk
  have hF : aeval P.val F = 0 := by
    have : F ∈ RingHom.ker (aeval P.val : MvPolynomial ι R →ₐ[R] S) := by
      rw [hk]; exact Ideal.mem_span_singleton_self F
    exact this
  suffices h : Subsingleton P.toExtension.H1Cotangent from P.equivH1Cotangent.toEquiv.subsingleton_congr.1 h
  rw [Extension.subsingleton_h1Cotangent, injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨y, hy⟩, rfl⟩ := Extension.Cotangent.mk_surjective x
  rw [Extension.cotangentComplex_mk] at hx
  have h0 := congrArg (fun z => P.cotangentSpaceBasis.repr z i) hx
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
  obtain ⟨g, hg⟩ : ∃ g : MvPolynomial ι R, g * F = (y : MvPolynomial ι R) :=
    Ideal.mem_span_singleton'.1 (show (y : MvPolynomial ι R) ∈ Ideal.span {F} from hk' ▸ hy)
  have h1 : aeval P.val (pderiv i (y : MvPolynomial ι R)) = 0 := by
    rw [← P.cotangentSpaceBasis_repr_one_tmul]; exact h0
  rw [← hg, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hF, zero_mul, add_zero] at h1
  have hg0 : aeval P.val g = 0 := (mul_eq_zero.1 h1).resolve_right hi
  have hg1 : g ∈ Ideal.span {F} := by rw [← hk]; exact hg0
  rw [Extension.Cotangent.mk_eq_zero_iff]
  have h2 : g * F ∈ (Ideal.span {F} : Ideal (MvPolynomial ι R)) ^ 2 := by
    rw [sq]; exact Ideal.mul_mem_mul hg1 (Ideal.mem_span_singleton_self F)
  rw [hg, ← hk'] at h2
  exact h2

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CotangentHomology
