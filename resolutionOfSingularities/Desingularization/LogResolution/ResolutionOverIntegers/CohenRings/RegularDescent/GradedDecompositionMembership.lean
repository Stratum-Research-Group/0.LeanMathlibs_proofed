import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousLogChartResidueCoords
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open IsLocalRing DirectSum

section
variable (p : ℕ) [hp : Fact p.Prime] {A : Type*} [CommRing A] {j : ℕ} {σ : Type*} [SetLike σ A]
  [AddSubgroupClass σ A] (𝒜 : (Fin (j + 1) → ℤ) → σ) [GradedRing 𝒜]

theorem exists_decompose_not_mem {mm : Ideal A} {s : A} (hs : s ∉ mm) : ∃ l, (decompose 𝒜 s l : A) ∉ mm := by
  classical
  by_contra h
  push_neg at h
  apply hs
  rw [← sum_support_decompose 𝒜 s]
  exact Ideal.sum_mem _ fun l _ => h l

theorem proj_apply_of_mem {x : A} {l : Fin (j + 1) → ℤ} (hx : x ∈ 𝒜 l) (m : Fin (j + 1) → ℤ) :
    GradedRing.proj 𝒜 m x = if l = m then x else 0 := by
  rw [GradedRing.proj_apply]
  split_ifs with h
  · subst h
    exact decompose_of_mem_same 𝒜 hx
  · exact decompose_of_mem_ne 𝒜 hx h

theorem eq_of_nsmul_eq {l l' : Fin (j + 1) → ℤ} (h : p • l = p • l') : l = l' := by
  funext i
  have h1 := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul] at h1
  exact mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero) h1

theorem monomial_mem {D : ℕ} (h : Fin D → A) (lh : Fin D → Fin (j + 1) → ℤ) (hh : ∀ i, h i ∈ 𝒜 (lh i))
    (a : Fin D → Fin p) : NilpotentLifting.monomial h a ∈ 𝒜 (∑ i, (a i : ℕ) • lh i) := by
  unfold NilpotentLifting.monomial
  exact SetLike.prod_pow_mem_graded 𝒜 lh h (fun i => (a i : ℕ)) (fun i _ => hh i)

theorem sub_sum_pow_mul_monomial_not_mem (mm : Ideal A) [mm.IsPrime] (hmm : mm.IsHomogeneous 𝒜) (hp0 : (p : A) ∈ mm)
    (d : ℤ) (hd : d ≠ 0) (hdiv : ∀ (l : Fin (j + 1) → ℤ) (a : A), a ∈ 𝒜 l → a ∉ mm → d ∣ l (Fin.last j))
    {ν : A} {wν : Fin (j + 1) → ℤ} (hν : ν ∈ 𝒜 wν) (hνd : wν (Fin.last j) = d) (hνm : ν ∉ mm)
    {D : ℕ} (h : Fin D → A) (lh : Fin D → Fin (j + 1) → ℤ) (hh : ∀ i, h i ∈ 𝒜 (lh i))
    (hh0 : ∀ i, lh i (Fin.last j) = 0) (s : A) (hs : s ∉ mm) (g : (Fin D → Fin p) → A) :
    s ^ p * ν - ∑ a, g a ^ p * NilpotentLifting.monomial h a ∉ mm := by
  classical
  intro hE
  haveI : CharP (A ⧸ mm) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk mm), Ideal.Quotient.eq_zero_iff_mem]; exact hp0)
  obtain ⟨l0, hl0⟩ := exists_decompose_not_mem 𝒜 hs
  set E' : A := (∑ l ∈ (decompose 𝒜 s).support, (decompose 𝒜 s l : A) ^ p * ν) -
    ∑ a, ∑ l ∈ (decompose 𝒜 (g a)).support, (decompose 𝒜 (g a) l : A) ^ p * NilpotentLifting.monomial h a with hE'
  have hpow : ∀ y : A, (Ideal.Quotient.mk mm y) ^ p =
      ∑ l ∈ (decompose 𝒜 y).support, (Ideal.Quotient.mk mm (decompose 𝒜 y l : A)) ^ p := by
    intro y
    conv_lhs => rw [← sum_support_decompose 𝒜 y]
    rw [map_sum, sum_pow_char]
  have hEE : Ideal.Quotient.mk mm E' =
      Ideal.Quotient.mk mm (s ^ p * ν - ∑ a, g a ^ p * NilpotentLifting.monomial h a) := by
    rw [hE']
    simp only [map_sub, map_sum, map_mul, map_pow]
    rw [hpow s, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hpow (g a), Finset.sum_mul]
  have hE'm : E' ∈ mm := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hEE, Ideal.Quotient.eq_zero_iff_mem]
    exact hE
  set w0 : Fin (j + 1) → ℤ := p • l0 + wν with hw0
  have hcomp : GradedRing.proj 𝒜 w0 E' ∈ mm := by
    rw [GradedRing.proj_apply]
    exact hmm w0 hE'm
  have hterm1 : ∀ l, (decompose 𝒜 s l : A) ^ p * ν ∈ 𝒜 (p • l + wν) := fun l =>
    SetLike.mul_mem_graded (SetLike.pow_mem_graded p (SetLike.coe_mem _)) hν
  have hterm2 : ∀ a l, (decompose 𝒜 (g a) l : A) ^ p * NilpotentLifting.monomial h a ∈
      𝒜 (p • l + ∑ i, (a i : ℕ) • lh i) :=
    fun a l => SetLike.mul_mem_graded (SetLike.pow_mem_graded p (SetLike.coe_mem _))
      (monomial_mem p 𝒜 h lh hh a)
  have hl0s : l0 ∈ (decompose 𝒜 s).support := by
    rw [DFinsupp.mem_support_iff]
    intro h0
    apply hl0
    rw [h0]
    exact mm.zero_mem
  have h1 : GradedRing.proj 𝒜 w0 (∑ l ∈ (decompose 𝒜 s).support, (decompose 𝒜 s l : A) ^ p * ν) =
      (decompose 𝒜 s l0 : A) ^ p * ν := by
    rw [map_sum, Finset.sum_eq_single l0]
    · rw [proj_apply_of_mem 𝒜 (hterm1 l0), if_pos rfl]
    · intro l _ hl
      rw [proj_apply_of_mem 𝒜 (hterm1 l), if_neg]
      intro heq
      exact hl (eq_of_nsmul_eq p (add_right_cancel heq))
    · intro h'
      exact absurd hl0s h'
  have h2 : GradedRing.proj 𝒜 w0 (∑ a, ∑ l ∈ (decompose 𝒜 (g a)).support,
      (decompose 𝒜 (g a) l : A) ^ p * NilpotentLifting.monomial h a) ∈ mm := by
    rw [map_sum]
    refine Ideal.sum_mem _ fun a _ => ?_
    rw [map_sum]
    refine Ideal.sum_mem _ fun l _ => ?_
    rw [proj_apply_of_mem 𝒜 (hterm2 a l)]
    split_ifs with heq
    · refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ?_ p hp.out.pos)
      by_contra hg
      obtain ⟨k, hk⟩ := hdiv l _ (SetLike.coe_mem _) hg
      obtain ⟨k0, hk0⟩ := hdiv l0 _ (SetLike.coe_mem _) hl0
      have hlast := congrFun heq (Fin.last j)
      simp only [hw0, Pi.add_apply, Pi.smul_apply, Finset.sum_apply] at hlast
      simp only [nsmul_eq_mul, hh0, mul_zero, Finset.sum_const_zero, add_zero, hνd, hk, hk0] at hlast
      have e1 : d * ((p : ℤ) * (k - k0) - 1) = 0 := by linear_combination hlast
      rcases mul_eq_zero.1 e1 with h0 | h0
      · exact hd h0
      · have e2 : (p : ℤ) * (k - k0) = 1 := by linarith
        have e3 := Int.eq_one_of_mul_eq_one_right (by exact_mod_cast (Nat.zero_le p)) e2
        have : p = 1 := by exact_mod_cast e3
        exact hp.out.one_lt.ne' this
    · exact mm.zero_mem
  rw [hE', map_sub, h1] at hcomp
  have h3 : (decompose 𝒜 s l0 : A) ^ p * ν ∈ mm := by
    have := mm.add_mem hcomp h2
    rwa [sub_add_cancel] at this
  rcases Ideal.IsPrime.mem_or_mem ‹_› h3 with h4 | h4
  · exact hl0 (Ideal.IsPrime.mem_of_pow_mem ‹_› p h4)
  · exact hνm h4

end

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
