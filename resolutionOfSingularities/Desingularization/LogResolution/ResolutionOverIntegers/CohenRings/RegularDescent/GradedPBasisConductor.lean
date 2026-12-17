import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisConductor
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousPBasis

open DirectSum

section

variable (p : ℕ) [hp : Fact p.Prime] {C : Type*} [CommRing C] [CharP C p] {D : ℕ} (t : Fin D → C)
  {j : ℕ} {σ : Type*} [SetLike σ C] [AddSubgroupClass σ C] (𝒞 : (Fin j → ℤ) → σ) [GradedRing 𝒞]
  (w : Fin D → Fin j → ℤ)

def monomialWeight (a : Fin D → Fin p) : Fin j → ℤ := ∑ i, (a i : ℕ) • w i

theorem monomial_mem_monomialWeight (ht : ∀ i, t i ∈ 𝒞 (w i)) (a : Fin D → Fin p) : NilpotentLifting.monomial t a ∈ 𝒞 (monomialWeight p w a) := by
  unfold NilpotentLifting.monomial monomialWeight
  exact SetLike.prod_pow_mem_graded 𝒞 w t (fun i => (a i : ℕ)) (fun i _ => ht i)

theorem eq_of_nsmul_eq_nsmul {l l' : Fin j → ℤ} (h : p • l = p • l') : l = l' := by
  funext i
  have h1 := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul] at h1
  exact mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero) h1

theorem coe_decompose_of_mem_eq_ite {x : C} {d : Fin j → ℤ} (hx : x ∈ 𝒞 d) (m : Fin j → ℤ) :
    (decompose 𝒞 x m : C) = if d = m then x else 0 := by
  split_ifs with h
  · subst h; exact decompose_of_mem_same 𝒞 hx
  · exact decompose_of_mem_ne 𝒞 hx h

open Classical in
noncomputable def twistedComponent (c : (Fin D → Fin p) → C) (m : Fin j → ℤ) : (Fin D → Fin p) → C := fun a =>
  ∑ l ∈ (decompose 𝒞 (c a)).support, if p • l + monomialWeight p w a = m then (decompose 𝒞 (c a) l : C) else 0

theorem decompose_pBasisSum (ht : ∀ i, t i ∈ 𝒞 (w i)) (c : (Fin D → Fin p) → C) (m : Fin j → ℤ) :
    (decompose 𝒞 (pBasisSum p t c) m : C) = pBasisSum p t (twistedComponent p 𝒞 w c m) := by
  classical
  have h1 : pBasisSum p t c = ∑ a, ∑ l ∈ (decompose 𝒞 (c a)).support,
      (decompose 𝒞 (c a) l : C) ^ p * NilpotentLifting.monomial t a := by
    unfold pBasisSum
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [← sum_support_decompose 𝒞 (c a)]
    rw [sum_pow_char, Finset.sum_mul]
  rw [h1, ← GradedRing.proj_apply, map_sum]
  unfold pBasisSum twistedComponent
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, sum_pow_char, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hmem : (decompose 𝒞 (c a) l : C) ^ p * NilpotentLifting.monomial t a ∈ 𝒞 (p • l + monomialWeight p w a) :=
    SetLike.mul_mem_graded (SetLike.pow_mem_graded p (SetLike.coe_mem _)) (monomial_mem_monomialWeight p t 𝒞 w ht a)
  rw [GradedRing.proj_apply, coe_decompose_of_mem_eq_ite 𝒞 hmem]
  split_ifs
  · rfl
  · rw [zero_pow hp.out.ne_zero, zero_mul]

theorem decompose_pow_nsmul_eq_pow (x : C) (l : Fin j → ℤ) :
    (decompose 𝒞 (x ^ p) (p • l) : C) = (decompose 𝒞 x l : C) ^ p := by
  classical
  conv_lhs => rw [← sum_support_decompose 𝒞 x]
  rw [sum_pow_char, ← GradedRing.proj_apply, map_sum]
  have h2 : ∀ l' ∈ (decompose 𝒞 x).support, GradedRing.proj 𝒞 (p • l) ((decompose 𝒞 x l' : C) ^ p) =
      if l' = l then (decompose 𝒞 x l' : C) ^ p else 0 := by
    intro l' _
    rw [GradedRing.proj_apply, coe_decompose_of_mem_eq_ite 𝒞 (SetLike.pow_mem_graded p (SetLike.coe_mem _))]
    by_cases h : l' = l
    · simp [h]
    · rw [if_neg (fun h' => h (eq_of_nsmul_eq_nsmul p h')), if_neg h]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [DFinsupp.notMem_support_iff.1 h, ZeroMemClass.coe_zero, zero_pow hp.out.ne_zero]

theorem conductor_isHomogeneous (ht : ∀ i, t i ∈ 𝒞 (w i)) : Ideal.IsHomogeneous 𝒞 (conductor p t) := by
  classical
  intro l a ha
  refine (Submodule.mem_iInf _).2 fun y => ?_
  have hy : y ∈ imageMulPowSubmonoid p t (decompose 𝒞 a l : C) := by
    rw [← sum_support_decompose 𝒞 y]
    refine AddSubmonoid.sum_mem _ fun m _ => ?_
    obtain ⟨c, hc⟩ := (Submodule.mem_iInf _).1 ha (decompose 𝒞 y m : C)
    refine ⟨twistedComponent p 𝒞 w c (p • l + m), ?_⟩
    rw [← decompose_pBasisSum p t 𝒞 w ht, ← hc, coe_decompose_mul_add_of_right_mem 𝒞 (SetLike.coe_mem _),
      decompose_pow_nsmul_eq_pow]
  exact hy

theorem annihilator_pBasisKernel_isHomogeneous (ht : ∀ i, t i ∈ 𝒞 (w i)) : Ideal.IsHomogeneous 𝒞 (pBasisKernel p t).annihilator := by
  classical
  intro l r hr
  rw [Submodule.mem_annihilator] at hr ⊢
  intro c hc
  funext a
  show (decompose 𝒞 r l : C) * c a = 0
  rw [← sum_support_decompose 𝒞 (c a), Finset.mul_sum]
  refine Finset.sum_eq_zero fun l'' hl'' => ?_
  set m := p • l'' + monomialWeight p w a
  have hcm : twistedComponent p 𝒞 w c m ∈ pBasisKernel p t := by
    show pBasisSum p t _ = 0
    rw [← decompose_pBasisSum p t 𝒞 w ht]
    have : pBasisSum p t c = 0 := hc
    rw [this, decompose_zero]; rfl
  have h1 := congrFun (hr _ hcm) a
  have h2 : twistedComponent p 𝒞 w c m a = (decompose 𝒞 (c a) l'' : C) := by
    unfold twistedComponent
    rw [Finset.sum_eq_single l'']
    · rw [if_pos rfl]
    · intro l' _ hne
      rw [if_neg]
      intro h'
      exact hne (eq_of_nsmul_eq_nsmul p (add_right_cancel h'))
    · intro hn; exact absurd hl'' hn
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
  rw [h2] at h1
  have h3 := coe_decompose_mul_add_of_right_mem 𝒞 (a := r) (i := l) (SetLike.coe_mem (decompose 𝒞 (c a) l''))
  rw [h1, decompose_zero] at h3
  exact h3.symm

end

end HomogeneousPBasis
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
