import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.Generators
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.IntegralWeightZero
open Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.isIntegralElem_of_weight_zero {A B R : Type u} [CommRing A] [CommRing B] [CommRing R] (𝒜 : ℤ → AddSubgroup R) [GradedRing 𝒜]
    (F : A →+* R) (f : B →+* R) (hF : ∀ a, (DirectSum.decompose 𝒜 (F a) 0 : R) ∈ f.range) (s : R) (hs0 : s ∈ 𝒜 0)
    (hint : F.IsIntegralElem s) : f.IsIntegralElem s := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨X, monic_X, Subsingleton.elim _ _⟩
  obtain ⟨p, hpm, hp⟩ := hint
  set n := p.natDegree
  let a : ℕ → R := fun i => (DirectSum.decompose 𝒜 (F (p.coeff i)) 0 : R)
  let p0 : R[X] := X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)
  have hmon : p0.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hlift : p0 ∈ lifts f := by
    refine Subsemiring.add_mem _ (X_pow_mem_lifts f n) (Subsemiring.sum_mem _ fun i _ => ?_)
    obtain ⟨b, hb⟩ := hF (p.coeff i)
    refine Subsemiring.mul_mem _ ?_ (X_pow_mem_lifts f _)
    rw [show a i = f b from hb.symm]
    exact C_mem_lifts f b
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift hmon
  refine ⟨q, hqm, ?_⟩
  rw [← eval_map, hq]
  have hpow : ∀ i : ℕ, s ^ i ∈ 𝒜 0 := fun i => by
    have := SetLike.pow_mem_graded i hs0
    rwa [smul_zero] at this
  have hcomp : ∀ y : R, ∀ i : ℕ, (DirectSum.decompose 𝒜 (y * s ^ i) 0 : R) = (DirectSum.decompose 𝒜 y 0 : R) * s ^ i :=
    fun y i => by
      have := DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 (i := 0) (a := y) (hpow i)
      rwa [zero_add] at this
  have h0 := congrArg (fun y => (DirectSum.decompose 𝒜 y 0 : R)) hp
  simp only [eval₂_eq_sum_range, DirectSum.decompose_sum, DirectSum.decompose_zero, DirectSum.zero_apply,
    ZeroMemClass.coe_zero] at h0
  rw [DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum] at h0
  simp only [hcomp] at h0
  rw [Finset.sum_range_succ, hpm.coeff_natDegree, map_one,
    DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem, one_mul] at h0
  simp only [p0, eval_add, eval_finsetSum, eval_pow, eval_X, eval_mul, eval_C]
  rw [Fin.sum_univ_eq_sum_range (fun i => a i * s ^ i) n, add_comm]
  exact h0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.mem_range_of_isIntegralElem_normal {C R : Type u} [CommRing C] [CommRing R] (g : C →+* R) (hg : Function.Injective g) (τ : C)
    (hgτ : g τ ∈ nonZeroDivisors R)
    (hnorm : ∀ x : Localization.Away τ, IsIntegral C x → x ∈ (algebraMap C (Localization.Away τ)).range)
    (s : R) (hs : g.IsIntegralElem s) (N : ℕ) (c : C) (hc : g τ ^ N * s = g c) : s ∈ g.range := by
  have hτ : τ ∈ nonZeroDivisors C := comap_nonZeroDivisors_le_of_injective hg hgτ
  obtain ⟨q, hqm, hq⟩ := hs
  set k := q.natDegree
  have hrel : ∑ i ∈ Finset.range (k + 1), q.coeff i * c ^ i * τ ^ (N * (k - i)) = 0 := by
    apply hg
    rw [map_zero, map_sum]
    have e : ∀ i ∈ Finset.range (k + 1), g (q.coeff i * c ^ i * τ ^ (N * (k - i))) =
        g τ ^ (N * k) * (g (q.coeff i) * s ^ i) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [map_mul, map_mul, map_pow, map_pow, ← hc, mul_pow, ← pow_mul,
        show N * k = N * i + N * (k - i) by rw [← Nat.mul_add, Nat.add_sub_cancel' hik], pow_add]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← eval₂_eq_sum_range, hq, mul_zero]
  set L := Localization.Away τ
  let x : L := IsLocalization.mk' L c (⟨τ ^ N, N, rfl⟩ : Submonoid.powers τ)
  have hx : x * algebraMap C L (τ ^ N) = algebraMap C L c := IsLocalization.mk'_spec _ _ _
  have hu : IsUnit (algebraMap C L (τ ^ N)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit τ).pow N
  have hxint : IsIntegral C x := by
    refine ⟨q, hqm, ?_⟩
    have h2 : algebraMap C L (τ ^ N) ^ k * eval₂ (algebraMap C L) x q = 0 := by
      rw [eval₂_eq_sum_range, Finset.mul_sum]
      have e : ∀ i ∈ Finset.range (k + 1), algebraMap C L (τ ^ N) ^ k * (algebraMap C L (q.coeff i) * x ^ i) =
          algebraMap C L (q.coeff i * c ^ i * τ ^ (N * (k - i))) := by
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [map_mul, map_mul, map_pow, map_pow, ← hx, pow_mul, map_pow,
          show k = i + (k - i) by rw [Nat.add_sub_cancel' hik]]
        rw [Nat.add_sub_cancel_left]
        simp only [map_pow]
        ring
      rw [Finset.sum_congr rfl e, ← map_sum, hrel, map_zero]
    exact (hu.pow k).mul_right_eq_zero.1 h2
  obtain ⟨c0, hc0⟩ := hnorm x hxint
  have hcc : c = c0 * τ ^ N := by
    apply IsLocalization.injective L (M := Submonoid.powers τ) (Submonoid.powers_le.2 hτ)
    rw [map_mul, hc0, hx]
  refine ⟨c0, ?_⟩
  have hgN : g τ ^ N ∈ nonZeroDivisors R := pow_mem hgτ N
  have h3 : (s - g c0) * g τ ^ N = 0 := by
    rw [sub_mul, mul_comm s, hc, hcc, map_mul, map_pow, sub_self]
  exact (sub_eq_zero.1 ((mul_right_mem_nonZeroDivisors_eq_zero_iff hgN).1 h3)).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.IntegralWeightZero
