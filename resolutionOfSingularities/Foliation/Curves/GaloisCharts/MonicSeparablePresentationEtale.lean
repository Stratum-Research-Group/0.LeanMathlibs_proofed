import Mathlib

open Polynomial

namespace Foliation.Curves.GaloisCharts

theorem etale_of_monic_coprime_derivative {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (f : R[X]) (hf : f.Monic) (hcop : IsCoprime f (derivative f)) (x : S)
    (hx : aeval x f = 0) (hgen : Algebra.adjoin R {x} = ⊤)
    (hker : ∀ p : R[X], aeval x p = 0 → f ∣ p) : Algebra.Etale R S := by
  obtain ⟨a, b, hab⟩ := hcop
  let P : StandardEtalePair R := ⟨f, hf, 1, ⟨b, a, 1, by rw [one_pow]; linear_combination hab⟩⟩
  have hP : P.HasMap x := ⟨hx, by simp [P]⟩
  have hXgen : Algebra.adjoin R {P.X} = ⊤ := by
    set A0 := Algebra.adjoin R {P.X}
    have h0 : P.HasMap (⟨P.X, Algebra.self_mem_adjoin_singleton R P.X⟩ : A0) := by
      refine ⟨?_, by simp [P]⟩
      apply Subtype.ext
      have := P.hasMap_X.1
      rw [Polynomial.aeval_subalgebra_coe]
      simpa using this
    have hcomp := P.hom_ext (f := A0.val.comp (P.lift _ h0)) (g := AlgHom.id R P.Ring) (by simp)
    rw [eq_top_iff]
    intro y _
    have := congrArg (fun φ : P.Ring →ₐ[R] P.Ring => φ y) hcomp
    simp only [AlgHom.comp_apply, Subalgebra.coe_val, AlgHom.id_apply] at this
    rw [← this]
    exact (P.lift _ h0 y).2
  have hinj : Function.Injective (P.lift x hP) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hy' : y ∈ Algebra.adjoin R {P.X} := hXgen ▸ Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
    obtain ⟨p, rfl⟩ := hy'
    have hp : aeval x p = 0 := by
      rw [← hy]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← Polynomial.aeval_algHom_apply, P.lift_X]
    obtain ⟨q, rfl⟩ := hker p hp
    have h1 := P.hasMap_X.1
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.map_mul]
    rw [show aeval P.X f = 0 from h1, zero_mul]
  have hsurj : Function.Surjective (P.lift x hP) := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨P.X, P.lift_X x hP⟩
  let e : P.Ring ≃ₐ[R] S := AlgEquiv.ofBijective _ ⟨hinj, hsurj⟩
  have : Algebra.IsStandardEtale R S := Algebra.IsStandardEtale.of_equiv e
  infer_instance

end Foliation.Curves.GaloisCharts
