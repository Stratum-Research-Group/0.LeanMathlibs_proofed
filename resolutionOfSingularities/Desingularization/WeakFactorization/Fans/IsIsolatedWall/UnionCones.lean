import Desingularization.WeakFactorization.Fans.IsIsolatedWall.UpperSides
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.IsIsolatedWall
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans Desingularization.WeakFactorization.WallGeometry

variable {m : ℕ} {Δ₀ Δ Δ' : RegularFan m} {S : SimplicialFan (m + 1)} {F : (Fin (m + 1) → ℚ) → ℚ}
  {σ : Finset (Fin (m + 1) → ℤ)} {β : (Fin (m + 1) → ℤ) → ℚ} {a b c : ℚ}

variable (hW : IsIsolatedWall Δ₀ Δ Δ' S F σ β a b c)
include hW

theorem union_mem_cones {η K : Finset (Fin (m + 1) → ℤ)} {t dir : ℚ} (hη : IsUpperCone S F t η) (hKσ : K ⊆ σ) (hKη : K ⊆ η)
    (hdir : dir = 1 ∨ dir = -1) (hsign : ∀ u ∈ σ, u ∉ K → 0 ≤ dir * β u)
    (hslope : ∀ ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ, ∀ s : ℚ, 0 < s →
      dir * (ℓ vertical - c) ≥ 0 → dir * (ℓ vertical - t) ≤ 0 → a ≤ ℓ vertical ∧ ℓ vertical ≤ b) :
    η ∪ σ ∈ S.cones := by
  have sum_toRatVec_mem_rationalCone_of_subset : ∀ {A B : Finset (Fin (m + 1) → ℤ)}, A ⊆ B →
      ∑ u ∈ A, toRatVec u ∈ rationalCone B := by
    intro A B h
    refine ⟨fun v => if v ∈ A then 1 else 0, fun v => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h]
    rfl
  obtain ⟨hηS, -, hηmax⟩ := hη
  have hσS : σ ∈ S.cones := hW.circuit.1
  obtain ⟨σ₀, hσ₀, hover⟩ := hW.projective.lies_over η hηS
  obtain ⟨ℓσ, hℓσ, hℓσv⟩ := hW.exists_linear_slope_eq
  set p : Fin (m + 1) → ℚ := ∑ u ∈ η, toRatVec u with hp_def
  set A : Fin (m + 1) → ℚ := ∑ u ∈ η \ K, toRatVec u with hA_def
  set k : Fin (m + 1) → ℚ := ∑ u ∈ K, toRatVec u with hk_def
  have hAk : A + k = p := Finset.sum_sdiff hKη
  have hpη : p ∈ rationalCone η := sum_toRatVec_mem_rationalCone_of_subset (subset_refl η)
  have hAη : A ∈ rationalCone η := sum_toRatVec_mem_rationalCone_of_subset Finset.sdiff_subset
  have hkη : k ∈ rationalCone η := sum_toRatVec_mem_rationalCone_of_subset hKη
  have hkσ : k ∈ rationalCone σ := sum_toRatVec_mem_rationalCone_of_subset hKσ
  have hAsupp : A ∈ S.support := hW.mem_support_of_mem_cone hηS hAη
  have hAproj : projRat A ∈ rationalCone σ₀ := hover ⟨A, hAη, rfl⟩
  have hkproj : projRat k ∈ rationalCone σ₀ := hover ⟨k, hkη, rfl⟩
  have hdirabs : |dir| = 1 := by rcases hdir with h | h <;> simp [h]
  
  have hQσ : ∀ s : ℚ, 0 ≤ s → s ≤ stepBound σ β → k + (s * dir) • vertical ∈ rationalCone σ := by
    intro s hs0 hsb
    refine sum_add_smul_vertical_mem_cone hKσ hW.vertical_eq_sum ?_ ?_
    · intro u hu huK
      have := hsign u hu huK
      have : 0 ≤ s * (dir * β u) := mul_nonneg hs0 this
      linarith [mul_assoc s dir (β u)]
    · intro u hu
      refine one_add_mul_coeff_nonneg ?_ (hKσ hu)
      rw [abs_mul, hdirabs, mul_one, abs_of_nonneg hs0]
      exact hsb
  have hQproj : ∀ r : ℚ, projRat (k + r • vertical) ∈ rationalCone σ₀ := by
    intro r
    rw [projection_add_smul_vertical]
    exact hkproj
  
  have hadd : ∀ {y z : Fin (m + 1) → ℚ}, y ∈ S.support → projRat y ∈ rationalCone σ₀ →
      z ∈ S.support → projRat z ∈ rationalCone σ₀ → y + z ∈ S.support := by
    intro y z hy hyp hz hzp
    have hmid := hW.projective.convex_support_over σ₀ hσ₀ ⟨hy, hyp⟩ ⟨hz, hzp⟩
      (show (0 : ℚ) ≤ 1 / 2 by norm_num) (show (0 : ℚ) ≤ 1 / 2 by norm_num) (by norm_num)
    have h2 := smul_mem_support hmid.1 (show (0 : ℚ) ≤ 2 by norm_num)
    have heq : (2 : ℚ) • ((1 / 2 : ℚ) • y + (1 / 2 : ℚ) • z) = y + z := by
      rw [smul_add, smul_smul, smul_smul]; norm_num
    rwa [heq] at h2
  have hseg : ∀ s : ℚ, 0 ≤ s → s ≤ stepBound σ β → p + s • (dir • vertical) ∈ S.support := by
    intro s hs0 hsb
    have heq : p + s • (dir • vertical) = A + (k + (s * dir) • vertical) := by
      rw [← hAk, smul_smul, add_assoc]
    rw [heq]
    exact hadd hAsupp hAproj (hW.mem_support_of_mem_cone hσS (hQσ s hs0 hsb)) (hQproj _)
  obtain ⟨η', hη'S, s, hs0, hsb, hpη', hpsη'⟩ :=
    exists_cone_containing_segment (stepBound_pos σ β) hseg
  rw [smul_smul] at hpsη'
  
  have hηη' : η ⊆ η' := by
    intro u hu
    have hpint : p ∈ rationalCone (η ∩ η') := by
      rw [← S.cone_inter η hηS η' hη'S]
      exact ⟨hpη, hpη'⟩
    have hmem := mem_of_coeff_ne_zero (S.linearIndependent η hηS) Finset.inter_subset_left hpint
      (d := fun _ => 1) (by simp [hp_def]) hu one_ne_zero
    exact (Finset.mem_inter.mp hmem).2
  obtain ⟨ℓ, hℓ⟩ := hW.projective.linear_on_cones η' hη'S
  have hAη' : A ∈ rationalCone η' :=
    sum_toRatVec_mem_rationalCone_of_subset (Finset.sdiff_subset.trans hηη')
  have hkη' : k ∈ rationalCone η' := sum_toRatVec_mem_rationalCone_of_subset (hKη.trans hηη')
  have hsd : s * dir ≠ 0 := by
    rcases hdir with h | h <;> simp [h, hs0.ne']
  
  have hupper : dir * (ℓ vertical - t) ≤ 0 := by
    have hmax := (hηmax hpη).2 (p + (s * dir) • vertical) (hW.mem_support_of_mem_cone hη'S hpsη')
      (projection_add_smul_vertical p (s * dir))
    rw [height_add_smul_vertical, hℓ _ hpsη', hℓ _ hpη', map_add, map_smul, smul_eq_mul] at hmax
    have : s * (dir * (ℓ vertical - t)) ≤ 0 := by nlinarith
    by_contra hc
    push Not at hc
    linarith [mul_pos hs0 hc]
  
  have hlower : dir * (ℓ vertical - c) ≥ 0 := by
    have hQ := hQσ s hs0.le hsb
    have hsup := add_le_apply_add hW.cobordism hW.projective hσ₀ hAsupp hAproj
      (hW.mem_support_of_mem_cone hσS hQ) (hQproj (s * dir))
    have hsumeq : A + (k + (s * dir) • vertical) = p + (s * dir) • vertical := by
      rw [← hAk, add_assoc]
    rw [hsumeq, hℓ _ hpsη', hℓ _ hAη', hℓσ _ hQ, map_add, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, hℓσv, ← hAk, map_add] at hsup
    have hkeq : ℓσ k = ℓ k := by rw [← hℓσ _ hkσ, ← hℓ _ hkη']
    have : s * (dir * (ℓ vertical - c)) ≥ 0 := by nlinarith
    by_contra hc
    push Not at hc
    linarith [mul_neg_of_pos_of_neg hs0 hc]
  obtain ⟨ha, hb⟩ := hslope ℓ 1 one_pos hlower hupper
  have hση' : σ ⊆ η' := hW.subset_of_segment hη'S hsd hpη' hpsη' hℓ ha hb
  exact S.subset_mem η' hη'S _ (Finset.union_subset hηη' hση')

end Desingularization.WeakFactorization.Fans.IsIsolatedWall
