import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.CanonicalNormalization

theorem exists_integralClosure_equiv {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (hinj : Function.Injective (algebraMap A B))
    (hnzd : ∀ a ∈ nonZeroDivisors A, algebraMap A B a ∈ nonZeroDivisors B)
    (hbir : ∀ b : B, ∃ a ∈ nonZeroDivisors A, ∃ c : A, algebraMap A B a * b = algebraMap A B c)
    (hnorm : ∀ a ∈ nonZeroDivisors A, ∀ (c : A) (m : ℕ) (r : ℕ → A),
      c ^ m + ∑ i ∈ Finset.range m, r (m - i) * a ^ (m - i) * c ^ i = 0 →
      ∃ b : B, algebraMap A B a * b = algebraMap A B c) :
    Nonempty (integralClosure A B ≃ₐ[A] integralClosure A (FractionRing A)) := by
  classical
  choose d hd n hn using hbir
  have key : ∀ (b : B) (a : A) (ha : a ∈ nonZeroDivisors A) (c : A),
      algebraMap A B a * b = algebraMap A B c →
      IsLocalization.mk' (FractionRing A) (n b) ⟨d b, hd b⟩ =
        IsLocalization.mk' (FractionRing A) c ⟨a, ha⟩ := by
    intro b a ha c hc
    rw [IsLocalization.mk'_eq_iff_eq]
    have h : a * n b = d b * c := hinj (by
      rw [map_mul, map_mul, ← hn b, ← hc]; ring)
    exact congrArg _ h
  let f : B →ₐ[A] FractionRing A :=
    { toFun := fun b => IsLocalization.mk' (FractionRing A) (n b) ⟨d b, hd b⟩
      map_one' := by
        rw [key 1 1 (one_mem _) 1 (by simp)]
        exact (IsLocalization.mk'_one (FractionRing A) (1 : A)).trans (map_one _)
      map_mul' := by
        intro x y
        rw [key (x * y) (d x * d y) (mul_mem (hd x) (hd y)) (n x * n y)
          (by rw [map_mul, map_mul, ← hn x, ← hn y]; ring)]
        exact IsLocalization.mk'_mul (FractionRing A) (n x) (n y) ⟨d x, hd x⟩ ⟨d y, hd y⟩
      map_zero' := by
        rw [key 0 1 (one_mem _) 0 (by simp)]
        exact IsLocalization.mk'_zero _
      map_add' := by
        intro x y
        rw [key (x + y) (d x * d y) (mul_mem (hd x) (hd y)) (n x * d y + n y * d x)
          (by rw [map_add, map_mul, map_mul, map_mul, ← hn x, ← hn y]; ring)]
        exact IsLocalization.mk'_add (n x) (n y) ⟨d x, hd x⟩ ⟨d y, hd y⟩
      commutes' := by
        intro r
        rw [key (algebraMap A B r) 1 (one_mem _) r (by simp)]
        exact IsLocalization.mk'_one (FractionRing A) r }
  have hf : ∀ b, f b = IsLocalization.mk' (FractionRing A) (n b) ⟨d b, hd b⟩ := fun _ => rfl
  have finj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    rw [hf, IsLocalization.mk'_eq_zero_iff] at hb
    obtain ⟨⟨m, hm⟩, hmb⟩ := hb
    have h1 : n b = 0 := (mul_left_mem_nonZeroDivisors_eq_zero_iff hm).mp hmb
    have h2 : algebraMap A B (d b) * b = 0 := by rw [hn b, h1, map_zero]
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff (hnzd _ (hd b))).mp h2
  have hsurj : ∀ x : FractionRing A, IsIntegral A x → ∃ b : B, f b = x := by
    intro x hx
    obtain ⟨⟨c, ⟨a, ha⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
    obtain ⟨p, hpm, hp⟩ := hx
    have h1 := scaleRoots_aeval_eq_zero (r := a) (show aeval (IsLocalization.mk'
      (FractionRing A) c ⟨a, ha⟩) p = 0 from hp)
    rw [IsLocalization.mk'_spec' (FractionRing A) c ⟨a, ha⟩,
      aeval_algebraMap_apply_eq_algebraMap_eval] at h1
    have h2 : (p.scaleRoots a).eval c = 0 :=
      IsFractionRing.injective A (FractionRing A) (h1.trans (map_zero _).symm)
    obtain ⟨b, hb⟩ := hnorm a ha c p.natDegree (fun j => p.coeff (p.natDegree - j)) (by
      refine Eq.trans ?_ h2
      rw [eval_eq_sum_range, natDegree_scaleRoots, Finset.sum_range_succ, coeff_scaleRoots,
        tsub_self, pow_zero, hpm.coeff_natDegree, one_mul, one_mul, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      simp only [coeff_scaleRoots, Nat.sub_sub_self hi.le])
    exact ⟨b, (hf b).trans (key b a ha c hb)⟩
  refine ⟨AlgEquiv.ofBijective f.mapIntegralClosure ⟨?_, ?_⟩⟩
  · intro x y hxy
    apply Subtype.ext
    apply finj
    exact congrArg Subtype.val hxy
  · rintro ⟨x, hx⟩
    obtain ⟨b, hb⟩ := hsurj x ((mem_integralClosure_iff A _).mp hx)
    have hbi : IsIntegral A b := by
      rw [← isIntegral_algHom_iff f finj, hb]
      exact (mem_integralClosure_iff A _).mp hx
    exact ⟨⟨b, (mem_integralClosure_iff A B).mpr hbi⟩, Subtype.ext hb⟩

end Desingularization.FunctorialResolution.CanonicalNormalization
