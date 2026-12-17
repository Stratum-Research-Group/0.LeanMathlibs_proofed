import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.ScaleRoots
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.NormalizationSectionsComparison
open Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.integralClosureEquiv_of_birational {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (hinj : Function.Injective (algebraMap A B))
    (hnzd : ∀ a ∈ nonZeroDivisors A, algebraMap A B a ∈ nonZeroDivisors B)
    (hbir : ∀ b : B, ∃ a ∈ nonZeroDivisors A, ∃ c : A, algebraMap A B a * b = algebraMap A B c)
    (hnorm : ∀ a ∈ nonZeroDivisors A, ∀ (c : A) (m : ℕ) (r : ℕ → A),
      c ^ m + ∑ i ∈ Finset.range m, r (m - i) * a ^ (m - i) * c ^ i = 0 →
      ∃ b : B, algebraMap A B a * b = algebraMap A B c) :
    Nonempty (integralClosure A B ≃ₐ[A] integralClosure A (FractionRing A)) := by
  classical
  let M : Submonoid B := (nonZeroDivisors A).map (algebraMap A B)
  have hM : M ≤ nonZeroDivisors B := by
    rintro _ ⟨a, ha, rfl⟩
    exact hnzd a ha
  let L := Localization M
  have hBL : Function.Injective (algebraMap B L) := IsLocalization.injective L hM
  have hAL : algebraMap A L = (algebraMap B L).comp (algebraMap A B) :=
    IsScalarTower.algebraMap_eq A B L
  have hloc : IsLocalization (nonZeroDivisors A) L := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
    · rw [hAL, RingHom.comp_apply]
      exact IsLocalization.map_units L (⟨algebraMap A B y, ⟨y, y.2, rfl⟩⟩ : M)
    · obtain ⟨⟨x1, ⟨_, a0, ha0, rfl⟩⟩, hx⟩ := IsLocalization.surj M z
      obtain ⟨a1, ha1, c, hc⟩ := hbir x1
      refine ⟨⟨c, ⟨a0 * a1, mul_mem ha0 ha1⟩⟩, ?_⟩
      simp only [hAL, RingHom.comp_apply] at hx ⊢
      rw [map_mul, map_mul, ← mul_assoc, hx, ← map_mul, mul_comm, hc]
    · refine ⟨1, ?_⟩
      rw [hAL, RingHom.comp_apply, RingHom.comp_apply] at hxy
      rw [hinj (hBL hxy)]
  let e : FractionRing A ≃ₐ[A] L :=
    IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) L
  let j : B →ₐ[A] FractionRing A := e.symm.toAlgHom.comp (IsScalarTower.toAlgHom A B L)
  have hj : Function.Injective j := e.symm.injective.comp hBL
  let f : integralClosure A B →ₐ[A] integralClosure A (FractionRing A) :=
    (j.comp (integralClosure A B).val).codRestrict (integralClosure A (FractionRing A))
      (fun x => x.2.map j)
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => Subtype.ext (hj (congrArg Subtype.val hxy)), fun q => ?_⟩
    obtain ⟨⟨c, a⟩, hq⟩ := IsLocalization.surj (nonZeroDivisors A) (q : FractionRing A)
    obtain ⟨p, hp, hpq⟩ := q.2
    have h0 : eval c (scaleRoots p (a : A)) = 0 := by
      apply IsFractionRing.injective A (FractionRing A)
      rw [map_zero, ← eval₂_hom, ← hq, mul_comm, scaleRoots_eval₂_mul, hpq, mul_zero]
    rw [eval_eq_sum_range, natDegree_scaleRoots, Finset.sum_range_succ, coeff_scaleRoots,
      hp.coeff_natDegree, Nat.sub_self, pow_zero, one_mul, one_mul, add_comm] at h0
    obtain ⟨b, hb⟩ := hnorm a a.2 c p.natDegree (fun k => p.coeff (p.natDegree - k)) (by
      rw [← h0]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ p.natDegree := (Finset.mem_range.mp hi).le
      rw [coeff_scaleRoots, Nat.sub_sub_self hi'])
    have hjb : j b = q := by
      have hu : IsUnit (algebraMap A (FractionRing A) a) := IsLocalization.map_units _ a
      apply hu.mul_left_cancel
      have := congrArg j hb
      rw [map_mul, AlgHom.commutes, AlgHom.commutes] at this
      rw [this, ← hq, mul_comm]
    have hbi : IsIntegral A b := (isIntegral_algHom_iff j hj).mp (hjb ▸ q.2)
    exact ⟨⟨b, hbi⟩, Subtype.ext hjb⟩
  exact ⟨AlgEquiv.ofBijective f hf⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationSectionsComparison.NormalizationSectionsComparison
