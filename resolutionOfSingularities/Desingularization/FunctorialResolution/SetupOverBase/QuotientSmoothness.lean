import Desingularization.FunctorialResolution.SetupOverBase.StepConditions
universe u

namespace Desingularization.FunctorialResolution.SetupOverBase

open Desingularization.FunctorialResolution.GroupoidSmoothness

theorem quotientSmoothOfSmoothMap : QuotientSmoothOfSmoothMap.{u} := by
  intro k _ A C _ _ _ _ _ _ hAC IS hk
  have hsm : Algebra.Smooth A C := RingHom.smooth_algebraMap.mp hAC
  have hB : Algebra.Smooth (A ⧸ IS) (C ⧸ IS.map (algebraMap A C)) :=
    Algebra.Smooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C IS).symm
  have : IsScalarTower k (A ⧸ IS) (C ⧸ IS.map (algebraMap A C)) := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [IsScalarTower.algebraMap_apply k C (C ⧸ IS.map (algebraMap A C)),
      IsScalarTower.algebraMap_apply k A C, IsScalarTower.algebraMap_apply k A (A ⧸ IS)]
    rfl
  exact Algebra.Smooth.comp k (A ⧸ IS) _

private lemma pow_mem_range_of_mem_adjoin {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP R p] (e : ℕ) (hk : ∀ c : k, ∃ d : k, d ^ p ^ e = c)
    {x : R} (hx : x ∈ Algebra.adjoin k (Set.range fun y : R => y ^ p ^ e)) :
    ∃ y : R, y ^ p ^ e = x := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact hz
  | algebraMap c =>
    obtain ⟨d, rfl⟩ := hk c
    exact ⟨algebraMap k R d, by rw [map_pow]⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', add_pow_char_pow a' b' p e⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' * b', mul_pow a' b' _⟩

theorem frobeniusImageSmooth : FrobeniusImageSmooth.{u} := by
  intro k _ _ p _ _ A _ _ IS hprime hsm e
  haveI := hprime
  set R := A ⧸ IS
  haveI : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  set S := powerSubalgebra k IS (p ^ e)
  have hk : ∀ c : k, ∃ d : k, d ^ p ^ e = c := fun c =>
    ⟨(iterateFrobeniusEquiv k p e).symm c, by
      rw [← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]⟩
  let F : R →+* S := (iterateFrobenius R p e).codRestrict S fun x =>
    Algebra.subset_adjoin ⟨x, rfl⟩
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      have h : x ^ p ^ e = y ^ p ^ e := congrArg Subtype.val hxy
      have h0 : (x - y) ^ p ^ e = 0 := by rw [sub_pow_char_pow, h, sub_self]
      exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero e (Fact.out : p.Prime).ne_zero) |>.mp h0)
    · rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := pow_mem_range_of_mem_adjoin p e hk hz
      exact ⟨y, rfl⟩
  let φ : k →+* k := (iterateFrobeniusEquiv k p e).symm.toRingHom
  have hcomp : F.comp ((algebraMap k R).comp φ) = algebraMap k S := by
    ext c
    change (algebraMap k R ((iterateFrobeniusEquiv k p e).symm c)) ^ p ^ e = algebraMap k R c
    rw [← map_pow, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]
  have hS : (algebraMap k S).Smooth := by
    rw [← hcomp]
    have hφ : φ.Smooth :=
      RingHom.Smooth.of_bijective (f := φ) (iterateFrobeniusEquiv k p e).symm.bijective
    exact (hφ.comp (RingHom.smooth_algebraMap.mpr hsm)).comp (RingHom.Smooth.of_bijective hF)
  have : Algebra.Smooth k S := RingHom.smooth_algebraMap.mp hS
  exact ⟨inferInstance, this⟩

end Desingularization.FunctorialResolution.SetupOverBase
