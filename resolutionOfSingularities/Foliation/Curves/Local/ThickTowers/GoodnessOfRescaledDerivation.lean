import Foliation.Curves.Local.ThickTowers.ChartDerivationLattice
import Foliation.Curves.Local.Derivations.FrameTowerBasics

open scoped NNReal
open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

section Mono
variable {c : TowerChart F T} (hc : c.IsTowerChart) (hF : F.IsMonomialFrame)
include hc hF

theorem mem_divisibleValueGroup_of_mem_lat {γ : ℝ} (hγ : γ ∈ c.lattice) : γ ∈ divisibleValueGroup K := by
  have h : c.lattice ≤ (divisibleValueGroup K).toAddSubgroup :=
    (AddSubgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact hc.isBaseChart.exponent_mem i)
  exact h hγ

omit hc in
theorem norm_xpow_eq_exp_neg' {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : ‖F.valuePow γ‖ = Real.exp (-γ) := by
  have hv := hF.addValReal_valuePow _ hγ
  have hne := hF.valuePow_ne_zero _ hγ
  unfold addValReal at hv
  have hl : Real.log ‖F.valuePow γ‖ = -γ := by linarith
  rw [← hl, Real.exp_log (norm_pos_iff.mpr hne)]

theorem xpow_add_of_mem_lat {a b : ℝ} (ha : a ∈ c.lattice) (hb : b ∈ c.lattice) :
    F.valuePow (a + b) = F.valuePow a * F.valuePow b :=
  hF.valuePow_add _ (mem_divisibleValueGroup_of_mem_lat hc hF ha) _ (mem_divisibleValueGroup_of_mem_lat hc hF hb)

omit hc in

theorem lt_nu_iff_norm_xpow_neg_mul_lt_one {φ' : ℝ} (hφ : φ' ∈ divisibleValueGroup K) (z : Ω) :
    ((φ' : ℝ) : EReal) < addVal z ↔ ‖F.valuePow (-φ') * z‖ < 1 := by
  rw [coe_lt_nu_iff', norm_mul, norm_xpow_eq_exp_neg' hF (neg_mem hφ), neg_neg]
  constructor
  · intro h
    calc Real.exp φ' * ‖z‖ < Real.exp φ' * Real.exp (-φ') := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  · intro h
    have hp := Real.exp_pos φ'
    have : ‖z‖ < 1 / Real.exp φ' := by rw [lt_div_iff₀ hp]; linarith
    rwa [one_div, ← Real.exp_neg] at this

end Mono

section MaxI
variable (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (hCF : ChartFacts K F)
include hT hc hCF

theorem add_mem_normLtOneInSubalgebra_R_top {a b : Ω} (ha : a ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)) (hb : b ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)) :
    a + b ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) :=
  ⟨add_mem ha.1 hb.1, lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha.2 hb.2)⟩

theorem neg_mem_normLtOneInSubalgebra_R_top {a : Ω} (ha : a ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)) : -a ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) :=
  ⟨neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

theorem sub_mem_normLtOneInSubalgebra_R_top {a b : Ω} (ha : a ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)) (hb : b ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)) :
    a - b ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := by
  rw [sub_eq_add_neg]; exact add_mem_normLtOneInSubalgebra_R_top hT hc hCF ha (neg_mem_normLtOneInSubalgebra_R_top hT hc hCF hb)

theorem mul_mem_normLtOneInSubalgebra_R_top_left {a b : Ω} (ha : a ∈ c.stageRing T.numBlocks) (hb : b ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)) : a * b ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := by
  refine ⟨mul_mem ha hb.1, ?_⟩
  rw [norm_mul]
  have h1 := (mem_L_and_norm_le_one_of_mem_R hT hc hCF le_rfl ha).2
  calc ‖a‖ * ‖b‖ ≤ 1 * ‖b‖ := by gcongr
    _ < 1 := by rw [one_mul]; exact hb.2

theorem sum_mem_normLtOneInSubalgebra_R_top {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, f i ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)) :
    ∑ i ∈ s, f i ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simp⟩
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact add_mem_normLtOneInSubalgebra_R_top hT hc hCF (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

variable (hF : F.IsMonomialFrame)
include hF

theorem u_mem_normLtOneInSubalgebra_R_top (p : T.Index) : c.normalizedCoord p ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := ⟨u_mem_R_top hT hc hCF p, norm_u_lt_one_of_isChart hc hF p⟩

theorem xpow_neg_mul_mem_smallMonomialSpan_of_mem_closure {φ' : ℝ} (hφ : φ' ∈ c.lattice) {E : Ω}
    (hE : E ∈ AddSubmonoid.closure {z | ∃ N ∈ c.lattice, F.valuePow (N - φ') ∈ normLtOneInSubalgebra (c.stageRing 0) ∧
      ∃ r ∈ c.stageRing T.numBlocks, z = F.valuePow N * r}) :
    F.valuePow (-φ') * E ∈ smallMonomialSpan c := by
  induction hE using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨N, hN, hm, r, hr, rfl⟩ := hz
    refine AddSubmonoid.subset_closure ⟨N - φ', sub_mem hN hφ, mem_normLtOneInSubalgebra_R_top_of_mem_normLtOneInSubalgebra_R_zero hT hc hCF hm, r, hr, ?_⟩
    rw [← mul_assoc, ← xpow_add_of_mem_lat hc hF (neg_mem hφ) hN]; congr 2; ring
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy

theorem eq_addValReal_of_monoUnit {j : ℕ} (hj : j ≤ T.numBlocks) {γ : ℝ} {G : Ω} (h : c.IsMonomialTimesUnit j γ G) : γ = addValReal G := by
  obtain ⟨hG0, hγ, h1, h2, -⟩ := h
  have n1 := (mem_L_and_norm_le_one_of_mem_R hT hc hCF hj h1).2
  have n2 := (mem_L_and_norm_le_one_of_mem_R hT hc hCF hj h2).2
  have hg := mem_divisibleValueGroup_of_mem_lat hc hF hγ
  rw [norm_mul, norm_xpow_eq_exp_neg' hF (neg_mem hg), neg_neg] at n1
  rw [norm_mul, norm_xpow_eq_exp_neg' hF hg, norm_inv] at n2
  have hp : 0 < ‖G‖ := norm_pos_iff.mpr hG0
  have e1 : ‖G‖ ≤ Real.exp (-γ) := by
    have := Real.exp_pos γ
    have h' : Real.exp γ * ‖G‖ ≤ Real.exp γ * Real.exp (-γ) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; exact n1
    exact le_of_mul_le_mul_left h' this
  have e2 : Real.exp (-γ) ≤ ‖G‖ := by
    have h' : Real.exp (-γ) * ‖G‖⁻¹ ≤ 1 := n2
    rw [mul_inv_le_iff₀ hp, one_mul] at h'; exact h'
  have e : ‖G‖ = Real.exp (-γ) := le_antisymm e1 e2
  unfold addValReal; rw [e, Real.log_exp]; ring

end MaxI

section Step10ii
variable (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (hCF : ChartFacts K F) (hB : TowerFieldsBasicFacts K F)
  (hF : F.IsMonomialFrame)
include hT hc hCF hB hF

theorem xpow_neg_mul_derivative_mem_normLtOneInSubalgebra_of_decomposition {φ' : ℝ} (hφ : φ' ∈ c.lattice) (Du G C κ E : Ω) (up : T.Index) {q : ℕ} (m : Fin q → Ω)
    (v : Fin q → T.Index) {lv : ℕ} (hlv : lv ≤ T.numBlocks)
    (hstar : Du = G + C - κ * c.normalizedCoord up + E)
    (hDu : ((φ' : ℝ) : EReal) < addVal Du)
    (hC : F.valuePow (-φ') * C = ∑ s, m s * c.normalizedCoord (v s)) (hm : ∀ s, m s ∈ c.residueField)
    (hκ : κ ∈ c.stageRing T.numBlocks) (hκ0 : κ = 0 ∨ φ' = 0)
    (hE : E ∈ AddSubmonoid.closure {z | ∃ N ∈ c.lattice, F.valuePow (N - φ') ∈ normLtOneInSubalgebra (c.stageRing 0) ∧
      ∃ r ∈ c.stageRing T.numBlocks, z = F.valuePow N * r})
    (hG : G = 0 ∨ ∃ γ, c.IsMonomialTimesUnit lv γ G)
    (hQ12 : G ≠ 0 → 0 < addValReal G - φ' → F.valuePow (addValReal G - φ') ∈ normLtOneInSubalgebra (c.stageRing 0)) :
    (G = 0 ∨ ((φ' : ℝ) : EReal) < addVal G) ∧
    F.valuePow (-φ') * G + F.valuePow (-φ') * E ∈ smallMonomialSpan c ∧
    F.valuePow (-φ') * Du = (F.valuePow (-φ') * G + F.valuePow (-φ') * E) + ∑ s, m s * c.normalizedCoord (v s) -
      F.valuePow (-φ') * (κ * c.normalizedCoord up) ∧
    F.valuePow (-φ') * Du ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := by
  have hφQ := mem_divisibleValueGroup_of_mem_lat hc hF hφ
  have hEm := xpow_neg_mul_mem_smallMonomialSpan_of_mem_closure hT hc hCF hF hφ hE
  have hid : F.valuePow (-φ') * Du = (F.valuePow (-φ') * G + F.valuePow (-φ') * E) + ∑ s, m s * c.normalizedCoord (v s) -
      F.valuePow (-φ') * (κ * c.normalizedCoord up) := by rw [← hC, hstar]; ring
  have hCm : ∑ s, m s * c.normalizedCoord (v s) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) :=
    sum_mem_normLtOneInSubalgebra_R_top hT hc hCF _ _ fun s _ => mul_mem_normLtOneInSubalgebra_R_top_left hT hc hCF (mem_R_of_mem_kap hT hc hCF le_rfl (hm s))
      (u_mem_normLtOneInSubalgebra_R_top hT hc hCF hF (v s))
  have hκm : F.valuePow (-φ') * (κ * c.normalizedCoord up) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := by
    rcases hκ0 with h0 | h0
    · rw [h0, zero_mul, mul_zero]; exact ⟨zero_mem _, by simp⟩
    · rw [h0, neg_zero, xpow_zero hF, one_mul]
      exact mul_mem_normLtOneInSubalgebra_R_top_left hT hc hCF hκ (u_mem_normLtOneInSubalgebra_R_top hT hc hCF hF up)
  have hDum : ‖F.valuePow (-φ') * Du‖ < 1 := (lt_nu_iff_norm_xpow_neg_mul_lt_one hF hφQ Du).mp hDu
  have hEn := mem_normLtOneInSubalgebra_of_mem_smallMonomialSpan hT hc hCF hB hEm
  have key : F.valuePow (-φ') * G = F.valuePow (-φ') * Du - F.valuePow (-φ') * E - ∑ s, m s * c.normalizedCoord (v s) +
      F.valuePow (-φ') * (κ * c.normalizedCoord up) := by linear_combination -hid
  have nadd : ∀ a b : Ω, ‖a‖ < 1 → ‖b‖ < 1 → ‖a + b‖ < 1 := fun a b ha hb =>
    lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)
  have nneg : ∀ a : Ω, ‖a‖ < 1 → ‖-a‖ < 1 := fun a ha => by rwa [norm_neg]
  have hGn : ‖F.valuePow (-φ') * G‖ < 1 := by
    rw [key, sub_eq_add_neg, sub_eq_add_neg]
    exact nadd _ _ (nadd _ _ (nadd _ _ hDum (nneg _ hEn.2)) (nneg _ hCm.2)) hκm.2
  have part1 : G = 0 ∨ ((φ' : ℝ) : EReal) < addVal G := by
    by_cases h0 : G = 0
    · exact Or.inl h0
    · exact Or.inr ((lt_nu_iff_norm_xpow_neg_mul_lt_one hF hφQ G).mpr hGn)
  have part2 : F.valuePow (-φ') * G ∈ smallMonomialSpan c := by
    rcases hG with h0 | ⟨γ, hmu⟩
    · rw [h0, mul_zero]; exact zero_mem _
    · have hγ := eq_addValReal_of_monoUnit hT hc hCF hF hlv hmu
      obtain ⟨hG0, hγL, h1, -, -⟩ := hmu
      subst hγ
      have hlt : φ' < addValReal G := by
        have := part1.resolve_left hG0
        rwa [nu_of_ne hG0, EReal.coe_lt_coe_iff] at this
      have hm0 := hQ12 hG0 (by linarith)
      refine AddSubmonoid.subset_closure ⟨addValReal G - φ', sub_mem hγL hφ, mem_normLtOneInSubalgebra_R_top_of_mem_normLtOneInSubalgebra_R_zero hT hc hCF hm0,
        F.valuePow (-addValReal G) * G, mem_R_top_of_mem_R_of_le hT hc hCF hlv h1, ?_⟩
      rw [← mul_assoc, ← xpow_add_of_mem_lat hc hF (sub_mem hγL hφ) (neg_mem hγL)]; congr 2; ring
  refine ⟨part1, add_mem part2 hEm, hid, ?_⟩
  rw [hid]
  exact sub_mem_normLtOneInSubalgebra_R_top hT hc hCF (add_mem_normLtOneInSubalgebra_R_top hT hc hCF (mem_normLtOneInSubalgebra_of_mem_smallMonomialSpan hT hc hCF hB (add_mem part2 hEm)) hCm) hκm

theorem xpow_neg_mul_derivative_sub_linear_mem_smallMonomialSpan {φ' : ℝ} (hφ : φ' ∈ c.lattice) (Du G C E : Ω) (up : T.Index) {q : ℕ} (m : Fin q → Ω)
    (v : Fin q → T.Index) {lv : ℕ} (hlv : lv ≤ T.numBlocks)
    (hstar : Du = G + C - 0 * c.normalizedCoord up + E)
    (hDu : ((φ' : ℝ) : EReal) < addVal Du)
    (hC : F.valuePow (-φ') * C = ∑ s, m s * c.normalizedCoord (v s)) (hm : ∀ s, m s ∈ c.residueField)
    (hE : E ∈ AddSubmonoid.closure {z | ∃ N ∈ c.lattice, F.valuePow (N - φ') ∈ normLtOneInSubalgebra (c.stageRing 0) ∧
      ∃ r ∈ c.stageRing T.numBlocks, z = F.valuePow N * r})
    (hG : G = 0 ∨ ∃ γ, c.IsMonomialTimesUnit lv γ G)
    (hQ12 : G ≠ 0 → 0 < addValReal G - φ' → F.valuePow (addValReal G - φ') ∈ normLtOneInSubalgebra (c.stageRing 0)) :
    F.valuePow (-φ') * Du - ∑ s, m s * c.normalizedCoord (v s) ∈ smallMonomialSpan c := by
  obtain ⟨-, hA, hid, -⟩ := xpow_neg_mul_derivative_mem_normLtOneInSubalgebra_of_decomposition hT hc hCF hB hF hφ Du G C 0 E up m v hlv hstar hDu hC hm (zero_mem _)
    (Or.inl rfl) hE hG hQ12
  rw [hid]; simpa using hA

end Step10ii

section LogDer
variable (hF : F.IsMonomialFrame)
include hF

theorem exists_logDeriv_mem_of_derivation_xpow [CharZero Ω] (Dp : Derivation k Ω Ω) (L : IntermediateField k Ω) (abar : Fin F.valueRank → Ω)
    (habar : ∀ i, abar i ∈ L) (hx : ∀ i, Dp (F.valueCoord i) = abar i * F.valueCoord i) :
    ∀ γ ∈ divisibleValueGroup K, ∃ β ∈ L, Dp (F.valuePow γ) = β * F.valuePow γ := by
  let Q : ℝ → Prop := fun γ => γ ∈ divisibleValueGroup K ∧ ∃ β ∈ L, Dp (F.valuePow γ) = β * F.valuePow γ
  have Qadd : ∀ a b, Q a → Q b → Q (a + b) := by
    rintro a b ⟨ha, βa, hβa, ea⟩ ⟨hb, βb, hβb, eb⟩
    refine ⟨add_mem ha hb, βa + βb, add_mem hβa hβb, ?_⟩
    rw [hF.valuePow_add a ha b hb, Derivation.leibniz, ea, eb, smul_eq_mul, smul_eq_mul]; ring
  have Qneg : ∀ a, Q a → Q (-a) := by
    rintro a ⟨ha, βa, hβa, ea⟩
    refine ⟨neg_mem ha, -βa, neg_mem hβa, ?_⟩
    have hne := hF.valuePow_ne_zero a ha
    rw [xpow_neg hF ha, Derivation.leibniz_inv, ea, smul_eq_mul]
    field_simp
  have Qz : ∀ a, Q a → ∀ n : ℤ, Q (n • a) := by
    intro a hQa n
    induction n using Int.induction_on with
    | zero =>
      refine ⟨by rw [zero_smul]; exact zero_mem _, 0, zero_mem _, ?_⟩
      rw [zero_smul, xpow_zero hF, Derivation.map_one_eq_zero, zero_mul]
    | succ n ih => rw [add_smul, one_smul]; exact Qadd _ _ ih hQa
    | pred n ih => rw [sub_smul, one_smul, sub_eq_add_neg]; exact Qadd _ _ ih (Qneg _ hQa)
  have Qdiv : ∀ b, b ∈ divisibleValueGroup K → ∀ d : ℕ, 0 < d → Q (d • b) → Q b := by
    rintro b hb d hd ⟨-, β, hβ, e⟩
    refine ⟨hb, β / d, div_mem hβ (natCast_mem _ d), ?_⟩
    have hz := hF.valuePow_ne_zero b hb
    rw [xpow_nsmul hF hb] at e
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel] at e
    have hd0 : ((m + 1 : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hzm : F.valuePow b ^ m ≠ 0 := pow_ne_zero _ hz
    rw [nsmul_eq_mul, smul_eq_mul, pow_succ] at e
    field_simp
    have e' : F.valuePow b ^ m * (((m + 1 : ℕ) : Ω) * Dp (F.valuePow b)) = F.valuePow b ^ m * (β * F.valuePow b) := by
      linear_combination e
    have := mul_left_cancel₀ hzm e'
    push_cast at this ⊢
    linear_combination this
  have hle : Submodule.span ℚ (Set.range fun i => addValReal (F.valueCoord i)) ≤ divisibleValueGroup K :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact addValReal_x_mem_divisibleValueGroup hF i)
  intro γ hγ
  have hs := hF.valueCoord_span γ hγ
  clear hγ
  have key : Q γ := by
    induction hs using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨i, rfl⟩ := hx'
      exact ⟨addValReal_x_mem_divisibleValueGroup hF i, abar i, habar i, by rw [hF.valuePow_valueCoord i]; exact hx i⟩
    | zero =>
      refine ⟨zero_mem _, 0, zero_mem _, ?_⟩
      rw [xpow_zero hF, Derivation.map_one_eq_zero, zero_mul]
    | add x y _ _ ihx ihy => exact Qadd _ _ ihx ihy
    | smul a x _ ihx =>
      have hb : a • x ∈ divisibleValueGroup K := Submodule.smul_mem _ a ihx.1
      apply Qdiv _ hb a.den a.den_pos
      have e : a.den • (a • x) = (a.num : ℤ) • x := by
        rw [nsmul_eq_mul, zsmul_eq_mul, Rat.smul_def]
        have h1 : (a.den : ℝ) * (a : ℝ) = a.num := by
          rw [Rat.cast_def]; field_simp
        rw [← mul_assoc, h1]
      rw [e]; exact Qz x ihx a.num
  exact key.2
end LogDer

section Step10iii
variable (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (hCF : ChartFacts K F) (hB : TowerFieldsBasicFacts K F)
  (hF : F.IsMonomialFrame)
include hT hc hCF hB hF

omit hT hCF hB in

theorem derivation_xpow_eq_zero_of_mem_lat (Dp : Derivation k Ω Ω) (h : ∀ l, Dp (c.monomial l) = 0) :
    ∀ γ ∈ c.lattice, Dp (F.valuePow γ) = 0 := by
  intro γ hγ
  induction hγ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact h l
  | zero => rw [xpow_zero hF, Derivation.map_one_eq_zero]
  | add a b ha hb iha ihb =>
    rw [xpow_add_of_mem_lat hc hF ha hb, Derivation.leibniz, iha, ihb, smul_zero, smul_zero, add_zero]
  | neg a ha iha =>
    rw [xpow_neg hF (mem_divisibleValueGroup_of_mem_lat hc hF ha), Derivation.leibniz_inv, iha, smul_zero]

omit hT hCF hB in

theorem frame_t_mem_kap (j : Fin F.residueTrdeg) : F.residueCoord j ∈ c.residueField := by
  obtain ⟨S, hS⟩ := hc.isBaseChart.residueField_fg
  rw [hS]; exact IntermediateField.subset_adjoin k _ (Or.inl ⟨j, rfl⟩)

theorem restrictDerivation_mem_lam_good_and_unit_coeff_of_toric [CharZero Ω] (hCD : ChartDerivedFacts K F) (hL1 : MonomialExpansionFacts K F)
    (Dp : Derivation k Ω Ω) (hLJ : ∀ a ∈ T.stageField F T.numBlocks, Dp a ∈ T.stageField F T.numBlocks)
    (abar : Fin F.valueRank → Ω) (bbar : Fin F.residueTrdeg → Ω)
    (hx : ∀ i, Dp (F.valueCoord i) = abar i * F.valueCoord i) (ht : ∀ j, Dp (F.residueCoord j) = bbar j)
    (hbar : (∃ i, abar i ≠ 0) ∨ ∃ j, bbar j ≠ 0)
    (hQ6a : ∀ i, abar i ∈ c.residueField) (hQ6 : ∀ j, bbar j ∈ c.residueField)
    (hu : ∀ p, Dp (c.normalizedCoord p) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)) :
    restrictDerivation (T.stageField F T.numBlocks) Dp ∈ c.logDerivations ∧ c.IsGoodDerivation (restrictDerivation (T.stageField F T.numBlocks) Dp) ∧
    ((∃ l, Dp (c.monomial l) / c.monomial l ≠ 0 ∧ Dp (c.monomial l) / c.monomial l ∈ c.stageRing T.numBlocks ∧ (Dp (c.monomial l) / c.monomial l)⁻¹ ∈ c.stageRing T.numBlocks) ∨
     (∃ j, Dp (F.residueCoord j) ≠ 0 ∧ Dp (F.residueCoord j) ∈ c.stageRing T.numBlocks ∧ (Dp (F.residueCoord j))⁻¹ ∈ c.stageRing T.numBlocks)) := by
  classical
  set θ := restrictDerivation (T.stageField F T.numBlocks) Dp with hθdef
  have hα : ∀ l, ∃ α ∈ c.residueField, Dp (c.monomial l) = α * c.monomial l := fun l =>
    exists_logDeriv_mem_of_derivation_xpow hF Dp c.residueField abar hQ6a hx _ (hc.isBaseChart.exponent_mem l)
  have hθ : ∀ s : T.stageField F T.numBlocks, ((θ s : T.stageField F T.numBlocks) : Ω) = Dp s := fun s => restrictDerivation_apply hLJ s
  have hkap1 : ∀ z ∈ c.residueField, z ≠ 0 → ‖z‖ = 1 := fun z hz hne => hL1.1 z (hc.isBaseChart.residueField_le hz) hne
  have hkJ : ∀ z ∈ c.residueField, z ∈ T.stageField F T.numBlocks := fun z hz => mem_L_top_of_mem_R_top hT hc hCF (mem_R_of_mem_kap hT hc hCF le_rfl hz)
  have hxne : ∀ l, c.monomial l ≠ 0 := fun l => hF.valuePow_ne_zero _ (hc.isBaseChart.exponent_mem l)

  have hLam : θ ∈ c.logDerivations := by
    refine mem_lam_of_values_mem hT hc hCF hB hF hCF.logDerivations_free θ (fun i => ?_) (fun j => ?_) (fun p => ?_)
    · obtain ⟨α, hαk, hαe⟩ := hα i
      exact ⟨α, mem_R_of_mem_kap hT hc hCF le_rfl hαk, by rw [hθ]; simp only [coordInLTop, TowerChart.coord]; rw [hαe]; ring⟩
    · rw [hθ]; simp only [coordInLTop, TowerChart.coord]; rw [ht]; exact mem_R_of_mem_kap hT hc hCF le_rfl (hQ6 j)
    · rw [hθ]; exact (hu p).1
  refine ⟨hLam, ?_⟩
  by_cases hb : ∃ j, bbar j ≠ 0
  · obtain ⟨j, hj⟩ := hb
    have hn : ‖bbar j‖ = 1 := hkap1 _ (hQ6 j) hj
    have hR : bbar j ∈ c.stageRing T.numBlocks := mem_R_of_mem_kap hT hc hCF le_rfl (hQ6 j)
    refine ⟨good_of_norm_apply_eq_one hT hc hCF hB θ (coordInLTop hT hc hCF hB (.inr (.inl j)))
      (mem_R_of_mem_kap hT hc hCF le_rfl (frame_t_mem_kap hc hF j)) ?_, Or.inr ⟨j, by rw [ht]; exact hj, ?_, ?_⟩⟩
    · rw [hθ]; simp only [coordInLTop, TowerChart.coord]; rw [ht, hn]
    · rw [ht]; exact hR
    · rw [ht]; exact inv_mem_R_top_of_norm_eq_one hT hc hCF hR hn
  · push Not at hb
    have hab : ∃ i, abar i ≠ 0 := hbar.resolve_right (fun ⟨j, hj⟩ => hj (hb j))
    choose α hαk hαe using hα

    have hl : ∃ l, α l ≠ 0 := by
      by_contra hno
      push Not at hno
      have hk := derivation_xpow_eq_zero_of_mem_lat hc hF Dp (fun l => by rw [hαe, hno, zero_mul])
      obtain ⟨i, hi⟩ := hab
      have h1 : Dp (F.valueCoord i) = 0 := by
        rw [← hF.valuePow_valueCoord i]; exact hk _ (hc.isBaseChart.addValReal_valueCoord_mem_lattice i)
      rw [hx] at h1
      exact hi ((mul_eq_zero.mp h1).resolve_right (hF.valueCoord_ne_zero i))
    obtain ⟨l, hl⟩ := hl

    have hkill0 : ∀ z ∈ residueCoordAlgClosure F, Dp z = 0 := by
      have hadj : IntermediateField.adjoin k (Set.range F.residueCoord) ≤ fieldOfConstants Dp :=
        IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; show Dp (F.residueCoord j) = 0; rw [ht, hb j])
      intro z hz
      have hz' : IsIntegral (IntermediateField.adjoin k (Set.range F.residueCoord)) z := (mem_relAlgClosure_iff _ z).mp hz
      exact derivation_eq_zero_of_isAlgebraic_over_killed_subfield Dp _ (fun a ha => hadj ha) hz'.isAlgebraic
    have hn : ‖α l‖ = 1 := hkap1 _ (hαk l) hl
    have hR : α l ∈ c.stageRing T.numBlocks := mem_R_of_mem_kap hT hc hCF le_rfl (hαk l)
    let αL : T.stageField F T.numBlocks := ⟨α l, hkJ _ (hαk l)⟩
    have hgood : c.IsGoodDerivation θ := by
      refine good_of_xp_eigenvector hT hc hCF hB hF hCD θ l αL hR hn ?_ ?_
      · apply Subtype.ext; rw [hθ]
        simp only [coordInLTop, TowerChart.coord, IntermediateField.coe_mul, αL]; exact hαe l
      · apply Subtype.ext; rw [hθ]; exact hkill0 _ (hc.isBaseChart.residueField_le (hαk l))
    have hdiv : Dp (c.monomial l) / c.monomial l = α l := by rw [hαe]; field_simp [hxne l]
    exact ⟨hgood, Or.inl ⟨l, by rw [hdiv]; exact hl, by rw [hdiv]; exact hR,
      by rw [hdiv]; exact inv_mem_R_top_of_norm_eq_one hT hc hCF hR hn⟩⟩

end Step10iii

section Step10iv
variable (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (hCF : ChartFacts K F) (hB : TowerFieldsBasicFacts K F)
  (hF : F.IsMonomialFrame)
include hT hc hCF hB hF

omit hF in
theorem basisCoeff_inl (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (l : Fin F.valueRank) :
    ((basisCoeff hT hc hCF hB θ (.inl l) : T.stageField F T.numBlocks) : Ω) = ((θ (coordInLTop hT hc hCF hB (.inl l)) : T.stageField F T.numBlocks) : Ω) / c.monomial l := by
  simp [basisCoeff, basisNormalizer, coordInLTop, TowerChart.coord]

omit hF in
theorem basisCoeff_inr (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (e : Fin F.residueTrdeg ⊕ T.Index) :
    ((basisCoeff hT hc hCF hB θ (.inr e) : T.stageField F T.numBlocks) : Ω) = ((θ (coordInLTop hT hc hCF hB (.inr e)) : T.stageField F T.numBlocks) : Ω) := by
  simp [basisCoeff, basisNormalizer]

omit hF in
theorem sum_mem_lam {ι : Type*} (s : Finset ι) (f : ι → Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (h : ∀ i ∈ s, f i ∈ c.logDerivations) : ∑ i ∈ s, f i ∈ c.logDerivations := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_lam hT hc hCF hB
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact add_mem_lam hT hc hCF hB (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

noncomputable def companionLinearCoeff (i : ℕ) (cc : T.Index → Ω) (p : T.Index) : Ω := by
  classical exact
  if i ≤ p.1.val then ∑ s, companionMatrix (fun s => cc ⟨p.1, s⟩) p.2 s * c.normalizedCoord ⟨p.1, s⟩ else 0

omit hT hc hCF hB hF in
theorem companionMatrix_mem_of_forall_mem (L : IntermediateField k Ω) {q : ℕ} (cv : Fin q → Ω) (hcv : ∀ s, cv s ∈ L) (t s : Fin q) :
    companionMatrix cv t s ∈ L := by
  unfold companionMatrix
  split_ifs
  · exact one_mem _
  · exact zero_mem _
  · exact hcv s

theorem companionLinearCoeff_mem_kap (i : ℕ) (cc : T.Index → Ω) (hcc : ∀ p : T.Index, i ≤ p.1.val → cc p ∈ c.residueField) (p : T.Index) :
    companionLinearCoeff (c := c) i cc p ∈ c.stageRing T.numBlocks := by
  unfold companionLinearCoeff
  split_ifs with h
  · exact sum_mem fun s _ => mul_mem (mem_R_of_mem_kap hT hc hCF le_rfl
      (companionMatrix_mem_of_forall_mem c.residueField _ (fun s => hcc ⟨p.1, s⟩ h) p.2 s)) (u_mem_R_top hT hc hCF _)
  · exact zero_mem _

theorem restrictDerivation_xpow_smul_mem_lam_good_of_companion_block (hCD : ChartDerivedFacts K F) (hL1 : MonomialExpansionFacts K F)
    {φ' : ℝ} (hφ : φ' ∈ c.lattice) (Dp : Derivation k Ω Ω)
    (hLJ : ∀ a ∈ T.stageField F T.numBlocks, F.valuePow (-φ') * Dp a ∈ T.stageField F T.numBlocks) {i : ℕ}
    (hx : ∀ l, Dp (c.monomial l) = 0) (ht : ∀ j, Dp (F.residueCoord j) = 0)
    (htie : ∀ p : T.Index, p.1.val + 1 < i → Dp (c.normalizedCoord p) = 0)
    (hw : ∀ p : T.Index, p.1.val + 1 = i → Dp (c.normalizedCoord p) = F.valuePow (-c.radius p))
    (hgap : ∀ p : T.Index, p.1.val + 1 = i → -φ' - c.radius p ∈ c.lattice ∧ F.valuePow (-φ' - c.radius p) ∈ normLtOneInSubalgebra (c.stageRing 0))
    (cc : T.Index → Ω) (hcc : ∀ p : T.Index, i ≤ p.1.val → cc p ∈ c.residueField)
    (hy : ∀ p : T.Index, i ≤ p.1.val →
      F.valuePow (-φ') * Dp (c.normalizedCoord p) - ∑ s, companionMatrix (fun s => cc ⟨p.1, s⟩) p.2 s * c.normalizedCoord ⟨p.1, s⟩ ∈ smallMonomialSpan c)
    (halt : ∃ b : Fin T.numBlocks, i ≤ b.val ∧ ∃ s, cc ⟨b, s⟩ ≠ 0) :
    restrictDerivation (T.stageField F T.numBlocks) (F.valuePow (-φ') • Dp) ∈ c.logDerivations ∧ c.IsGoodDerivation (restrictDerivation (T.stageField F T.numBlocks) (F.valuePow (-φ') • Dp)) := by
  classical
  set θ := restrictDerivation (T.stageField F T.numBlocks) (F.valuePow (-φ') • Dp) with hθdef
  have hθ : ∀ s : T.stageField F T.numBlocks, ((θ s : T.stageField F T.numBlocks) : Ω) = F.valuePow (-φ') * Dp s := fun s =>
    restrictDerivation_apply (θ := F.valuePow (-φ') • Dp) (fun a ha => by simpa using hLJ a ha) s
  have hL10 := hCF.logDerivations_free
  have hkap1 : ∀ z ∈ c.residueField, z ≠ 0 → ‖z‖ = 1 := fun z hz hne => hL1.1 z (hc.isBaseChart.residueField_le hz) hne

  let linL : T.Index → T.stageField F T.numBlocks := fun p => ⟨companionLinearCoeff (c := c) i cc p, mem_L_top_of_mem_R_top hT hc hCF (companionLinearCoeff_mem_kap hT hc hCF hB hF i cc hcc p)⟩
  let Vlin : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks) := ∑ p, linL p • c.basisDerivation (.inr (.inr p))
  have hVapp : ∀ e', Vlin (coordInLTop hT hc hCF hB e') = match e' with
      | .inr (.inr q) => linL q
      | _ => 0 := by
    intro e'
    simp only [Vlin]
    rw [derivation_finset_sum_smul_apply hT hc hCF hB hF]
    rcases e' with l | j | q
    · exact sum_eq_zero fun p _ => by rw [basisDerivation_apply_coordInLTop hT hc hCF hB hF hL10, if_neg (by simp), mul_zero]
    · exact sum_eq_zero fun p _ => by rw [basisDerivation_apply_coordInLTop hT hc hCF hB hF hL10, if_neg (by simp), mul_zero]
    · rw [sum_eq_single q]
      · rw [basisDerivation_apply_coordInLTop hT hc hCF hB hF hL10, if_pos rfl]; simp [basisNormalizer]
      · intro b _ hb; rw [basisDerivation_apply_coordInLTop hT hc hCF hB hF hL10, if_neg (by simpa using hb), mul_zero]
      · intro h; exact absurd (mem_univ q) h
  have hVlam : Vlin ∈ c.logDerivations := sum_mem_lam hT hc hCF hB _ _ fun p _ =>
    smul_mem_lam hT hc hCF hB ((hL10 T hT c hc).2.1 _) _ (companionLinearCoeff_mem_kap hT hc hCF hB hF i cc hcc p)

  have hVgood : c.IsGoodDerivation Vlin := by
    obtain ⟨b0, hb0, s0, hs0⟩ := halt
    have hnil : ¬ IsNilpotent (companionMatrix (fun s => cc ⟨b0, s⟩)) := by
      rw [isNilpotent_companionMatrix_iff]; push Not; exact ⟨s0, hs0⟩
    refine good_of_nonnilpotent_linear_block hT hc hCF hB hF hCD hkap1 Vlin (fun t : Fin (T.blockLen b0) => (⟨b0, t⟩ : T.Index))
      (fun a b h => by simpa using h) _ (companionMatrix_mem_of_forall_mem c.residueField _ (fun s => hcc ⟨b0, s⟩ hb0)) ?_ ?_ hnil
    · intro z hz
      simp only [Vlin]
      rw [derivation_finset_sum_smul_apply hT hc hCF hB hF]
      refine sum_eq_zero fun p _ => ?_
      have hz0 : (z : Ω) ∈ T.stageField F 0 := residueCoordAlgClosure_le_frameFieldAlgClosure (hc.isBaseChart.residueField_le hz)
      have := ((hCD.basisDerivation_preserves_level T hT c hc 0 (Nat.zero_le _) (.inr (.inr p)) z).2 (by simp [BasisIndexAtLevel]) hz0)
      rw [this, mul_zero]
    · intro t
      rw [hVapp]
      simp only [linL, companionLinearCoeff, if_pos hb0]

  have hdiff : ∀ e, ((basisCoeff hT hc hCF hB θ e : T.stageField F T.numBlocks) : Ω) - ((basisCoeff hT hc hCF hB Vlin e : T.stageField F T.numBlocks) : Ω) ∈ smallMonomialSpan c := by
    intro e
    rcases e with l | j | p
    · rw [basisCoeff_inl, basisCoeff_inl, hθ, hVapp]
      simp [coordInLTop, TowerChart.coord, hx l]
    · rw [basisCoeff_inr, basisCoeff_inr, hθ, hVapp]
      simp [coordInLTop, TowerChart.coord, ht j]
    · rw [basisCoeff_inr, basisCoeff_inr, hθ, hVapp]
      simp only [coordInLTop, TowerChart.coord, linL, companionLinearCoeff]
      rcases lt_trichotomy (p.1.val + 1) i with h | h | h
      · rw [htie p h, if_neg (by omega)]; simp
      · rw [hw p h, if_neg (by omega), ← xpow_add_of_mem_lat hc hF (neg_mem hφ) (neg_mem (hc.radius_mem_lattice p))]
        obtain ⟨hgL, hgm⟩ := hgap p h
        refine AddSubmonoid.subset_closure ⟨-φ' - c.radius p, hgL, mem_normLtOneInSubalgebra_R_top_of_mem_normLtOneInSubalgebra_R_zero hT hc hCF hgm, 1,
          one_mem _, ?_⟩
        rw [mul_one, sub_zero, sub_eq_add_neg]
      · rw [if_pos (by omega)]; exact hy p (by omega)
  obtain ⟨hl, hiff⟩ := mem_lam_and_good_iff_of_basisCoeff_sub_mem_smallMonomialSpan hT hc hCF hB hF hL10 hCF.good_perturbation_invariance hVlam hdiff
  exact ⟨hl, hiff.mp hVgood⟩

end Step10iv

section Step11
variable (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (hCF : ChartFacts K F) (hB : TowerFieldsBasicFacts K F)
  (hF : F.IsMonomialFrame)
include hT hc hCF hB hF

omit hT hc hCF hB hF in

theorem lt_nu_left_of_eq_add_add {φ' : ℝ} (Du G C E : Ω) (hstar : Du = G + C + E)
    (hDu : ((φ' : ℝ) : EReal) < addVal Du) (hC : ((φ' : ℝ) : EReal) < addVal C) (hE : ((φ' : ℝ) : EReal) < addVal E) :
    ((φ' : ℝ) : EReal) < addVal G := by
  have e : G = Du + (-C) + (-E) := by rw [hstar]; ring
  rw [e]
  calc ((φ' : ℝ) : EReal) < Min.min (Min.min (addVal Du) (addVal (-C))) (addVal (-E)) := by
        rw [Derivations.nu_neg', Derivations.nu_neg']; exact lt_min (lt_min hDu hC) hE
    _ ≤ Min.min (addVal (Du + -C)) (addVal (-E)) := min_le_min_right _ (min_le_nu_add' _ _)
    _ ≤ addVal (Du + -C + -E) := min_le_nu_add' _ _

omit hT hCF hB in

theorem lt_nu_xpow_mul_u_of_lt {φ' δ : ℝ} (hδ : δ ∈ divisibleValueGroup K) (hlt : φ' < δ) (q : T.Index) :
    ((φ' : ℝ) : EReal) < addVal (F.valuePow δ * c.normalizedCoord q) := by
  rw [coe_lt_nu_iff', norm_mul, norm_xpow_eq_exp_neg' hF hδ]
  have hu := norm_u_lt_one_of_isChart hc hF q
  calc Real.exp (-δ) * ‖c.normalizedCoord q‖ < Real.exp (-δ) * 1 := by gcongr
    _ = Real.exp (-δ) := mul_one _
    _ < Real.exp (-φ') := Real.exp_lt_exp.mpr (by linarith)

omit hB in

theorem lt_nu_of_mem_closure_xpow_gt {φ' : ℝ} {E : Ω}
    (hE : E ∈ AddSubmonoid.closure {z | ∃ N ∈ divisibleValueGroup K, φ' < N ∧ ∃ r ∈ c.stageRing T.numBlocks, z = F.valuePow N * r}) :
    ((φ' : ℝ) : EReal) < addVal E := by
  rw [coe_lt_nu_iff']
  induction hE using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨N, hN, hlt, r, hr, rfl⟩ := hz
    rw [norm_mul, norm_xpow_eq_exp_neg' hF hN]
    have h1 := (mem_L_and_norm_le_one_of_mem_R hT hc hCF le_rfl hr).2
    calc Real.exp (-N) * ‖r‖ ≤ Real.exp (-N) * 1 := by gcongr
      _ = Real.exp (-N) := mul_one _
      _ < Real.exp (-φ') := Real.exp_lt_exp.mpr (by linarith)
  | zero => simp [Real.exp_pos]
  | add x y _ _ hx hy =>
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max x y) (max_lt hx hy)

theorem xpow_neg_mul_mem_smallMonomialSpan_of_decomposition {φ'' : ℝ} (hφ : φ'' ∈ c.lattice) (Du G C E : Ω) {lv : ℕ} (hlv : lv ≤ T.numBlocks)
    (hstar : Du = G + C + E)
    (hG : G = 0 ∨ ∃ γ, c.IsMonomialTimesUnit lv γ G) (hQG : G ≠ 0 → F.valuePow (addValReal G - φ'') ∈ normLtOneInSubalgebra (c.stageRing 0))
    (hC : C = 0 ∨ ∃ δ ∈ c.lattice, ∃ q : T.Index, C = F.valuePow δ * c.normalizedCoord q ∧ F.valuePow (δ - φ'') ∈ normLtOneInSubalgebra (c.stageRing 0))
    (hE : E ∈ AddSubmonoid.closure {z | ∃ N ∈ c.lattice, F.valuePow (N - φ'') ∈ normLtOneInSubalgebra (c.stageRing 0) ∧
      ∃ r ∈ c.stageRing T.numBlocks, z = F.valuePow N * r}) :
    F.valuePow (-φ'') * Du ∈ smallMonomialSpan c := by
  rw [hstar, mul_add, mul_add]
  refine add_mem (add_mem ?_ ?_) (xpow_neg_mul_mem_smallMonomialSpan_of_mem_closure hT hc hCF hF hφ hE)
  · rcases hG with h0 | ⟨γ, hmu⟩
    · rw [h0, mul_zero]; exact zero_mem _
    · have hγ := eq_addValReal_of_monoUnit hT hc hCF hF hlv hmu
      obtain ⟨hG0, hγL, h1, -, -⟩ := hmu
      subst hγ
      refine AddSubmonoid.subset_closure ⟨addValReal G - φ'', sub_mem hγL hφ, mem_normLtOneInSubalgebra_R_top_of_mem_normLtOneInSubalgebra_R_zero hT hc hCF (hQG hG0),
        F.valuePow (-addValReal G) * G, mem_R_top_of_mem_R_of_le hT hc hCF hlv h1, ?_⟩
      rw [← mul_assoc, ← xpow_add_of_mem_lat hc hF (sub_mem hγL hφ) (neg_mem hγL)]; congr 2; ring
  · rcases hC with h0 | ⟨δ, hδ, q, rfl, hm⟩
    · rw [h0, mul_zero]; exact zero_mem _
    · refine AddSubmonoid.subset_closure ⟨δ - φ'', sub_mem hδ hφ, mem_normLtOneInSubalgebra_R_top_of_mem_normLtOneInSubalgebra_R_zero hT hc hCF hm,
        c.normalizedCoord q, u_mem_R_top hT hc hCF q, ?_⟩
      rw [← mul_assoc, ← xpow_add_of_mem_lat hc hF (neg_mem hφ) hδ]; congr 2; ring

theorem restrictDerivation_xpow_rho_smul_mem_lam_good {i : ℕ} (pw : T.Index) (hpw : pw.1.val + 1 = i) (hpw1 : ∀ p : T.Index, p.1.val + 1 = i → p = pw)
    (Dp : Derivation k Ω Ω) (hLJ : ∀ a ∈ T.stageField F T.numBlocks, F.valuePow (c.radius pw) * Dp a ∈ T.stageField F T.numBlocks)
    (hx : ∀ l, Dp (c.monomial l) = 0) (ht : ∀ j, Dp (F.residueCoord j) = 0)
    (htie : ∀ p : T.Index, p.1.val + 1 < i → Dp (c.normalizedCoord p) = 0)
    (hw : Dp (c.normalizedCoord pw) = F.valuePow (-c.radius pw))
    (hy : ∀ p : T.Index, i ≤ p.1.val → F.valuePow (c.radius pw) * Dp (c.normalizedCoord p) ∈ smallMonomialSpan c) :
    restrictDerivation (T.stageField F T.numBlocks) (F.valuePow (c.radius pw) • Dp) ∈ c.logDerivations ∧
    F.valuePow (c.radius pw) * Dp (c.normalizedCoord pw) = 1 ∧
    c.IsGoodDerivation (restrictDerivation (T.stageField F T.numBlocks) (F.valuePow (c.radius pw) • Dp)) := by
  classical
  set θ := restrictDerivation (T.stageField F T.numBlocks) (F.valuePow (c.radius pw) • Dp) with hθdef
  have hθ : ∀ s : T.stageField F T.numBlocks, ((θ s : T.stageField F T.numBlocks) : Ω) = F.valuePow (c.radius pw) * Dp s := fun s =>
    restrictDerivation_apply (θ := F.valuePow (c.radius pw) • Dp) (fun a ha => by simpa using hLJ a ha) s
  have hρ := hc.radius_mem_lattice pw
  have h1 : F.valuePow (c.radius pw) * Dp (c.normalizedCoord pw) = 1 := by
    rw [hw, ← xpow_add_of_mem_lat hc hF hρ (neg_mem hρ), add_neg_cancel, xpow_zero hF]
  have hLam : θ ∈ c.logDerivations := by
    refine mem_lam_of_values_mem hT hc hCF hB hF hCF.logDerivations_free θ (fun l => ⟨0, zero_mem _, ?_⟩) (fun j => ?_) (fun p => ?_)
    · rw [hθ]; simp [coordInLTop, TowerChart.coord, hx l]
    · rw [hθ]; simp [coordInLTop, TowerChart.coord, ht j]
    · rw [hθ]; simp only [coordInLTop, TowerChart.coord]
      rcases lt_trichotomy (p.1.val + 1) i with h | h | h
      · rw [htie p h, mul_zero]; exact zero_mem _
      · rw [hpw1 p h, h1]; exact one_mem _
      · exact (mem_normLtOneInSubalgebra_of_mem_smallMonomialSpan hT hc hCF hB (hy p (by omega))).1
  refine ⟨hLam, h1, good_of_norm_apply_eq_one hT hc hCF hB θ (coordInLTop hT hc hCF hB (.inr (.inr pw)))
    (u_mem_R_top hT hc hCF pw) ?_⟩
  rw [hθ]; simp only [coordInLTop, TowerChart.coord]; rw [h1, norm_one]

end Step11

section Step12
variable (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (hCF : ChartFacts K F) (hB : TowerFieldsBasicFacts K F)
  (hF : F.IsMonomialFrame)
include hT hc hCF hB hF

omit hB hF in

theorem add_mem_normLtOneInSubalgebra_isUnit_of_norm_eq_one {z1 z2 : Ω} (h1 : z1 ∈ c.stageRing T.numBlocks) (hn1 : ‖z1‖ = 1) (h2 : z2 ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)) :
    z1 + z2 ∈ c.stageRing T.numBlocks ∧ (z1 + z2)⁻¹ ∈ c.stageRing T.numBlocks ∧ ‖z1 + z2‖ = 1 := by
  have hn : ‖z1 + z2‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hn1]; exact (ne_of_lt h2.2).symm), hn1]
    exact max_eq_left h2.2.le
  exact ⟨add_mem h1 h2.1, inv_mem_R_top_of_norm_eq_one hT hc hCF (add_mem h1 h2.1) hn, hn⟩

omit hB in

theorem xpow_neg_addValReal_mul_isUnit_of_monoUnit {g : Ω} (hg : c.IsMonomialTimesUnit T.numBlocks (addValReal g) g) :
    F.valuePow (-addValReal g) * g ∈ c.stageRing T.numBlocks ∧ ‖F.valuePow (-addValReal g) * g‖ = 1 := by
  obtain ⟨hg0, hγ, h1, h2, -⟩ := hg
  have n1 := (mem_L_and_norm_le_one_of_mem_R hT hc hCF le_rfl h1).2
  have n2 := (mem_L_and_norm_le_one_of_mem_R hT hc hCF le_rfl h2).2
  have hprod : (F.valuePow (-addValReal g) * g) * (F.valuePow (addValReal g) * g⁻¹) = 1 := by
    have e := xpow_add_of_mem_lat hc hF (neg_mem hγ) hγ
    rw [neg_add_cancel, xpow_zero hF] at e
    calc (F.valuePow (-addValReal g) * g) * (F.valuePow (addValReal g) * g⁻¹) = (F.valuePow (-addValReal g) * F.valuePow (addValReal g)) * (g * g⁻¹) := by ring
      _ = 1 := by rw [← e, mul_inv_cancel₀ hg0, one_mul]
  have hn := congrArg norm hprod
  rw [norm_mul, norm_one] at hn
  refine ⟨h1, le_antisymm n1 ?_⟩
  by_contra hlt; push Not at hlt
  have : ‖F.valuePow (-addValReal g) * g‖ * ‖F.valuePow (addValReal g) * g⁻¹‖ < 1 :=
    calc _ ≤ ‖F.valuePow (-addValReal g) * g‖ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hlt
  linarith

theorem exists_isGoodLogDerivation_rescaled_split_derivation (c0 : TowerChart F T) (hc0 : c0.IsTowerChart) (hThick : T.IsThick F)
    (hu0 : ∀ p, c0.normalizedCoord p ∈ c.stageRing T.numBlocks) (hlat : c0.lattice ≤ c.lattice) (hkap : c0.residueField ≤ c.residueField)
    (Dsh Dlow Dp : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (g : T.stageField F T.numBlocks)
    (hsplit : ∀ h, Dsh h = Dlow h + g * Dp h)
    (hg : c.IsMonomialTimesUnit T.numBlocks (addValReal (g : Ω)) g)
    {γ : ℝ} (hγ : γ ∈ c.lattice)
    (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (hθ : ∀ h, ((θ h : T.stageField F T.numBlocks) : Ω) = F.valuePow (addValReal (g : Ω) - γ) * Dp h) (hθL : θ ∈ c.logDerivations) (hθG : c.IsGoodDerivation θ)
    {N : ℝ} (hN : N ∈ c.lattice)
    (hQ5 : ∀ e, F.valuePow (-N) * ((basisCoeff hT hc0 hCF hB Dlow e : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks)
    (hm : F.valuePow (N - ∑ p, (c.radius p - c0.radius p) - γ) ∈ normLtOneInSubalgebra (c.stageRing 0)) :
    ∃ V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks), (∀ h, (V h : Ω) = F.valuePow (-γ) * Dsh h) ∧ IsGoodLogDerivation c V ∧
      ∃ W ∈ c.logDerivations, ∀ h, (V h : Ω) = (F.valuePow (-addValReal (g : Ω)) * g) * θ h +
        F.valuePow (N - ∑ p, (c.radius p - c0.radius p) - γ) * W h := by
  classical
  set σ := ∑ p, (c.radius p - c0.radius p) with hσdef
  have hL10 := hCF.logDerivations_free
  have hσL : σ ∈ c.lattice := sum_mem fun p _ => sub_mem (hc.radius_mem_lattice p) (hlat (hc0.radius_mem_lattice p))
  have hgL : addValReal (g : Ω) ∈ c.lattice := hg.2.1
  have L13 := hCF.lattice_change_of_chart T hT hThick c0 c hc0 hc hu0 hlat hkap
  obtain ⟨sσ, hsσ, hsσL⟩ := L13.2.2.2.2.1
  have hinLJ : ∀ a ∈ c.lattice, F.valuePow a ∈ T.stageField F T.numBlocks := fun a ha =>
    hB.2.2.2.1 T hT 0 T.numBlocks (Nat.zero_le _) |>.1 (hB.1 _ (mem_divisibleValueGroup_of_mem_lat hc hF ha))

  let rL : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → T.stageField F T.numBlocks := fun e => ⟨_, mem_L_top_of_mem_R_top hT hc hCF (hQ5 e)⟩
  let W : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks) := ∑ e, rL e • (sσ • c0.basisDerivation e)
  have hWL : W ∈ c.logDerivations := sum_mem_lam hT hc hCF hB _ _ fun e _ => smul_mem_lam hT hc hCF hB (hsσL e) _ (hQ5 e)
  have hdec := eq_sum_basisCoeff_smul_basisDerivation hT hc0 hCF hB hF hL10 Dlow
  have hlow : ∀ h, F.valuePow (-γ) * ((Dlow h : T.stageField F T.numBlocks) : Ω) =
      F.valuePow (N - σ - γ) * ((W h : T.stageField F T.numBlocks) : Ω) := by
    intro h
    conv_lhs => rw [hdec]
    simp only [W]
    rw [derivation_finset_sum_smul_apply hT hc0 hCF hB hF, derivation_finset_sum_smul_apply hT hc hCF hB hF]
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul, rL, hsσ]
    have e1 : F.valuePow (N - σ - γ) * F.valuePow (-N) * F.valuePow σ = F.valuePow (-γ) := by
      rw [← xpow_add_of_mem_lat hc hF (sub_mem (sub_mem hN hσL) hγ) (neg_mem hN),
        ← xpow_add_of_mem_lat hc hF (add_mem (sub_mem (sub_mem hN hσL) hγ) (neg_mem hN)) hσL]
      congr 1; ring
    rw [← e1]; ring

  obtain ⟨heR, hen⟩ := xpow_neg_addValReal_mul_isUnit_of_monoUnit hT hc hCF hF hg
  let eL : T.stageField F T.numBlocks := ⟨_, mem_L_top_of_mem_R_top hT hc hCF heR⟩
  have hmain : ∀ h, F.valuePow (-γ) * ((Dsh h : T.stageField F T.numBlocks) : Ω) =
      (F.valuePow (-addValReal (g : Ω)) * g) * θ h + F.valuePow (N - σ - γ) * W h := by
    intro h
    rw [hsplit, IntermediateField.coe_add, IntermediateField.coe_mul, mul_add, hlow, hθ]
    have e2 : F.valuePow (-addValReal (g : Ω)) * F.valuePow (addValReal (g : Ω) - γ) = F.valuePow (-γ) := by
      rw [← xpow_add_of_mem_lat hc hF (neg_mem hgL) (sub_mem hgL hγ)]; congr 1; ring
    rw [← e2]; ring
  let xmL : T.stageField F T.numBlocks := ⟨F.valuePow (-γ), hinLJ _ (neg_mem hγ)⟩
  let xgL : T.stageField F T.numBlocks := ⟨F.valuePow (N - σ - γ), hinLJ _ (sub_mem (sub_mem hN hσL) hγ)⟩
  have hVeq : xmL • Dsh = eL • θ + xgL • W := by
    ext h
    simp only [Derivation.smul_apply, Derivation.add_apply, smul_eq_mul, IntermediateField.coe_add,
      IntermediateField.coe_mul, xmL, eL, xgL]
    exact hmain h
  have hL12 := hCF.good_perturbation_invariance T hT c hc
  have hgood1 : c.IsGoodDerivation (eL • θ) := ((hL12 θ hθL).2 eL heR hen).mp hθG
  obtain ⟨hl2, hi2⟩ := add_xpow_smul_mem_lam_and_good_iff hT hc hCF hB hCF.good_perturbation_invariance (smul_mem_lam hT hc hCF hB hθL eL heR) hWL
    (sub_mem (sub_mem hN hσL) hγ) (mem_normLtOneInSubalgebra_R_top_of_mem_normLtOneInSubalgebra_R_zero hT hc hCF hm) xgL rfl
  refine ⟨xmL • Dsh, fun h => rfl, ?_, W, hWL, fun h => ?_⟩
  · rw [hVeq]; exact ⟨hl2, hi2.mp hgood1⟩
  · show F.valuePow (-γ) * ((Dsh h : T.stageField F T.numBlocks) : Ω) = _
    exact hmain h

theorem unit_coeff_of_eq_unit_smul_add_xpow_smul (V θ W : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (e : Ω) (he : e ∈ c.stageRing T.numBlocks)
    (hen : ‖e‖ = 1) (hW : W ∈ c.logDerivations) {γ' : ℝ} (hm : F.valuePow γ' ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks))
    (hV : ∀ h, ((V h : T.stageField F T.numBlocks) : Ω) = e * θ h + F.valuePow γ' * W h) :
    (∀ (l : Fin F.valueRank) (s : T.stageField F T.numBlocks), (s : Ω) = c.monomial l → ((θ s : T.stageField F T.numBlocks) : Ω) / s ∈ c.stageRing T.numBlocks →
        ‖((θ s : T.stageField F T.numBlocks) : Ω) / s‖ = 1 →
        ((V s : T.stageField F T.numBlocks) : Ω) / s ∈ c.stageRing T.numBlocks ∧ (((V s : T.stageField F T.numBlocks) : Ω) / s)⁻¹ ∈ c.stageRing T.numBlocks ∧
        ‖((V s : T.stageField F T.numBlocks) : Ω) / s‖ = 1) ∧
    (∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ((θ s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks →
        ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ = 1 →
        ((V s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks ∧ (((V s : T.stageField F T.numBlocks) : Ω))⁻¹ ∈ c.stageRing T.numBlocks ∧ ‖((V s : T.stageField F T.numBlocks) : Ω)‖ = 1) := by
  constructor
  · intro l s hs hθR hθn
    obtain ⟨g', hg'R, hg'⟩ := hW.2 l s hs
    have hne : (s : Ω) ≠ 0 := by rw [hs]; exact hF.valuePow_ne_zero _ (hc.isBaseChart.exponent_mem l)
    have e1 : ((V s : T.stageField F T.numBlocks) : Ω) / s = e * (((θ s : T.stageField F T.numBlocks) : Ω) / s) + F.valuePow γ' * g' := by
      rw [hV, hg', ← hs]; field_simp
    rw [e1]
    have hz2 : F.valuePow γ' * g' ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := by rw [mul_comm]; exact mul_mem_normLtOneInSubalgebra_R_top_left hT hc hCF hg'R hm
    have hz1 : ‖e * (((θ s : T.stageField F T.numBlocks) : Ω) / s)‖ = 1 := by rw [norm_mul, hen, hθn, one_mul]
    have hu := add_mem_normLtOneInSubalgebra_isUnit_of_norm_eq_one hT hc hCF (mul_mem he hθR) hz1 hz2
    exact ⟨hu.1, hu.2.1, hu.2.2⟩
  · intro s hsR hθR hθn
    rw [hV]
    have hz2 : F.valuePow γ' * ((W s : T.stageField F T.numBlocks) : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := by
      rw [mul_comm]; exact mul_mem_normLtOneInSubalgebra_R_top_left hT hc hCF (hW.1 s hsR) hm
    have hz1 : ‖e * ((θ s : T.stageField F T.numBlocks) : Ω)‖ = 1 := by rw [norm_mul, hen, hθn, one_mul]
    exact add_mem_normLtOneInSubalgebra_isUnit_of_norm_eq_one hT hc hCF (mul_mem he hθR) hz1 hz2

end Step12

section Assembly
variable (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (hCF : ChartFacts K F) (hB : TowerFieldsBasicFacts K F)
  (hF : F.IsMonomialFrame)
include hT hc hCF hB hF

omit hB hF in
theorem norm_eq_one_of_mem_R_top_of_inv_mem {z : Ω} (hz : z ≠ 0) (h1 : z ∈ c.stageRing T.numBlocks) (h2 : z⁻¹ ∈ c.stageRing T.numBlocks) : ‖z‖ = 1 := by
  have n1 := (mem_L_and_norm_le_one_of_mem_R hT hc hCF le_rfl h1).2
  have n2 := (mem_L_and_norm_le_one_of_mem_R hT hc hCF le_rfl h2).2
  rw [norm_inv] at n2
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have : 1 ≤ ‖z‖ := by rwa [inv_le_one₀ hp] at n2
  exact le_antisymm n1 this

omit hB in
theorem monoUnit_top_one : c.IsMonomialTimesUnit T.numBlocks (addValReal (1 : Ω)) 1 := by
  have h0 : addValReal (1 : Ω) = 0 := by simp [addValReal]
  rw [h0]
  refine ⟨one_ne_zero, zero_mem _, ?_, ?_, ?_⟩ <;> simp [xpow_zero hF, one_mem]

theorem exists_isGoodLogDerivation_of_toric_split [CharZero Ω] (hCD : ChartDerivedFacts K F) (hL1 : MonomialExpansionFacts K F)
    (Dp : Derivation k Ω Ω) (hLJ : ∀ a ∈ T.stageField F T.numBlocks, Dp a ∈ T.stageField F T.numBlocks)
    (abar : Fin F.valueRank → Ω) (bbar : Fin F.residueTrdeg → Ω)
    (hx : ∀ i, Dp (F.valueCoord i) = abar i * F.valueCoord i) (ht : ∀ j, Dp (F.residueCoord j) = bbar j)
    (hbar : (∃ i, abar i ≠ 0) ∨ ∃ j, bbar j ≠ 0)
    (hQ6a : ∀ i, abar i ∈ c.residueField) (hQ6 : ∀ j, bbar j ∈ c.residueField)
    (hu : ∀ p, Dp (c.normalizedCoord p) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks))
    (c0 : TowerChart F T) (hc0 : c0.IsTowerChart) (hThick : T.IsThick F)
    (hu0 : ∀ p, c0.normalizedCoord p ∈ c.stageRing T.numBlocks) (hlat : c0.lattice ≤ c.lattice) (hkap : c0.residueField ≤ c.residueField)
    (Dsh Dlow : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (hsplit : ∀ h, ((Dsh h : T.stageField F T.numBlocks) : Ω) = Dlow h + Dp h)
    {N : ℝ} (hN : N ∈ c.lattice)
    (hQ5 : ∀ e, F.valuePow (-N) * ((basisCoeff hT hc0 hCF hB Dlow e : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks)
    (hm : F.valuePow (N - ∑ p, (c.radius p - c0.radius p) - 0) ∈ normLtOneInSubalgebra (c.stageRing 0)) :
    (∃ V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks), (∀ h, (V h : Ω) = F.valuePow (-0) * Dsh h) ∧ IsGoodLogDerivation c V) ∧
    ((∃ (l : Fin F.valueRank) (s : T.stageField F T.numBlocks), (s : Ω) = c.monomial l ∧ (Dsh s : Ω) / s ≠ 0 ∧
        (Dsh s : Ω) / s ∈ c.stageRing T.numBlocks ∧ ((Dsh s : Ω) / s)⁻¹ ∈ c.stageRing T.numBlocks) ∨
     (∃ (j : Fin F.residueTrdeg) (s : T.stageField F T.numBlocks), (s : Ω) = F.residueCoord j ∧ (Dsh s : Ω) ≠ 0 ∧
        (Dsh s : Ω) ∈ c.stageRing T.numBlocks ∧ ((Dsh s : Ω))⁻¹ ∈ c.stageRing T.numBlocks)) := by
  obtain ⟨hθL, hθG, hunit⟩ := restrictDerivation_mem_lam_good_and_unit_coeff_of_toric hT hc hCF hB hF hCD hL1 Dp hLJ abar bbar hx ht hbar hQ6a hQ6 hu
  set θ := restrictDerivation (T.stageField F T.numBlocks) Dp
  have hθ : ∀ s : T.stageField F T.numBlocks, ((θ s : T.stageField F T.numBlocks) : Ω) = Dp s := fun s => restrictDerivation_apply hLJ s
  have h0 : addValReal ((1 : T.stageField F T.numBlocks) : Ω) = 0 := by simp [addValReal]
  obtain ⟨V, hV, hVG, W, hWL, hVW⟩ := exists_isGoodLogDerivation_rescaled_split_derivation hT hc hCF hB hF c0 hc0 hThick hu0 hlat hkap Dsh Dlow θ 1
    (fun h => by apply Subtype.ext; simp [hsplit, hθ]) (by simpa using monoUnit_top_one hT hc hCF hF)
    (zero_mem _) θ (fun h => by rw [h0, sub_zero, xpow_zero hF, one_mul, hθ]) hθL hθG hN hQ5 hm
  have hVD : ∀ h, ((V h : T.stageField F T.numBlocks) : Ω) = Dsh h := fun h => by rw [hV, neg_zero, xpow_zero hF, one_mul]
  have he : F.valuePow (-addValReal ((1 : T.stageField F T.numBlocks) : Ω)) * ((1 : T.stageField F T.numBlocks) : Ω) = 1 := by
    rw [h0, neg_zero, xpow_zero hF]; simp
  have hVW' : ∀ h, ((V h : T.stageField F T.numBlocks) : Ω) = 1 * θ h +
      F.valuePow (N - ∑ p, (c.radius p - c0.radius p) - 0) * W h := fun h => by rw [hVW h, he]
  have hmJ := mem_normLtOneInSubalgebra_R_top_of_mem_normLtOneInSubalgebra_R_zero hT hc hCF hm
  have P := unit_coeff_of_eq_unit_smul_add_xpow_smul hT hc hCF hB hF V θ W 1 (one_mem _) norm_one hWL hmJ hVW'
  refine ⟨⟨V, hV, hVG⟩, ?_⟩
  rcases hunit with ⟨l, h0', h1, h2⟩ | ⟨j, h0', h1, h2⟩
  · left
    let s : T.stageField F T.numBlocks := coordInLTop hT hc hCF hB (.inl l)
    have hs : (s : Ω) = c.monomial l := rfl
    have hθs : ((θ s : T.stageField F T.numBlocks) : Ω) / s = Dp (c.monomial l) / c.monomial l := by rw [hθ, hs]
    have := P.1 l s hs (by rw [hθs]; exact h1) (by rw [hθs]; exact norm_eq_one_of_mem_R_top_of_inv_mem hT hc hCF h0' h1 h2)
    obtain ⟨r1, r2, r3⟩ := this
    rw [hVD] at r1 r2 r3
    exact ⟨l, s, hs, fun h => by rw [h, norm_zero] at r3; exact zero_ne_one r3, r1, r2⟩
  · right
    let s : T.stageField F T.numBlocks := coordInLTop hT hc hCF hB (.inr (.inl j))
    have hs : (s : Ω) = F.residueCoord j := rfl
    have hθs : ((θ s : T.stageField F T.numBlocks) : Ω) = Dp (F.residueCoord j) := by rw [hθ, hs]
    have := P.2 s (by rw [hs]; exact mem_R_of_mem_kap hT hc hCF le_rfl (frame_t_mem_kap hc hF j))
      (by rw [hθs]; exact h1) (by rw [hθs]; exact norm_eq_one_of_mem_R_top_of_inv_mem hT hc hCF h0' h1 h2)
    obtain ⟨r1, r2, r3⟩ := this
    rw [hVD] at r1 r2 r3
    exact ⟨j, s, hs, fun h => by rw [h, norm_zero] at r3; exact zero_ne_one r3, r1, r2⟩

theorem exists_isGoodLogDerivation_of_tie_block_split {i : ℕ} (pw : T.Index) (hpw : pw.1.val + 1 = i)
    (hpw1 : ∀ p : T.Index, p.1.val + 1 = i → p = pw)
    (Dp : Derivation k Ω Ω) (hLJ : ∀ a ∈ T.stageField F T.numBlocks, Dp a ∈ T.stageField F T.numBlocks)
    (hx : ∀ l, Dp (c.monomial l) = 0) (ht : ∀ j, Dp (F.residueCoord j) = 0)
    (htie : ∀ p : T.Index, p.1.val + 1 < i → Dp (c.normalizedCoord p) = 0)
    (hw : Dp (c.normalizedCoord pw) = F.valuePow (-c.radius pw))
    (hy : ∀ p : T.Index, i ≤ p.1.val → F.valuePow (c.radius pw) * Dp (c.normalizedCoord p) ∈ smallMonomialSpan c)
    (c0 : TowerChart F T) (hc0 : c0.IsTowerChart) (hThick : T.IsThick F)
    (hu0 : ∀ p, c0.normalizedCoord p ∈ c.stageRing T.numBlocks) (hlat : c0.lattice ≤ c.lattice) (hkap : c0.residueField ≤ c.residueField)
    (Dsh Dlow : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (g : T.stageField F T.numBlocks)
    (hsplit : ∀ h, ((Dsh h : T.stageField F T.numBlocks) : Ω) = Dlow h + g * Dp h)
    (hg : c.IsMonomialTimesUnit T.numBlocks (addValReal (g : Ω)) g)
    {γ : ℝ} (hγ : γ = addValReal (g : Ω) - c.radius pw)
    {N : ℝ} (hN : N ∈ c.lattice)
    (hQ5 : ∀ e, F.valuePow (-N) * ((basisCoeff hT hc0 hCF hB Dlow e : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks)
    (hm : F.valuePow (N - ∑ p, (c.radius p - c0.radius p) - γ) ∈ normLtOneInSubalgebra (c.stageRing 0)) :
    (∃ V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks), (∀ h, (V h : Ω) = F.valuePow (-γ) * Dsh h) ∧ IsGoodLogDerivation c V) ∧
    ∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks ∧ ¬ ‖F.valuePow (-γ) * (Dsh s : Ω)‖ < 1 := by
  have hxρ : F.valuePow (c.radius pw) ∈ T.stageField F T.numBlocks :=
    hB.2.2.2.1 T hT 0 T.numBlocks (Nat.zero_le _) |>.1 (hB.1 _ (mem_divisibleValueGroup_of_mem_lat hc hF (hc.radius_mem_lattice pw)))
  have hLJ' : ∀ a ∈ T.stageField F T.numBlocks, F.valuePow (c.radius pw) * Dp a ∈ T.stageField F T.numBlocks := fun a ha => mul_mem hxρ (hLJ a ha)
  obtain ⟨hθL, h1, hθG⟩ := restrictDerivation_xpow_rho_smul_mem_lam_good hT hc hCF hB hF pw hpw hpw1 Dp hLJ' hx ht htie hw hy
  set θ := restrictDerivation (T.stageField F T.numBlocks) (F.valuePow (c.radius pw) • Dp)
  have hθ : ∀ s : T.stageField F T.numBlocks, ((θ s : T.stageField F T.numBlocks) : Ω) = F.valuePow (c.radius pw) * Dp s := fun s =>
    restrictDerivation_apply (θ := F.valuePow (c.radius pw) • Dp) (fun a ha => by simpa using hLJ' a ha) s
  have hγL : γ ∈ c.lattice := by rw [hγ]; exact sub_mem hg.2.1 (hc.radius_mem_lattice pw)
  obtain ⟨V, hV, hVG, W, hWL, hVW⟩ := exists_isGoodLogDerivation_rescaled_split_derivation hT hc hCF hB hF c0 hc0 hThick hu0 hlat hkap Dsh Dlow
    (restrictDerivation (T.stageField F T.numBlocks) Dp) g (fun h => by apply Subtype.ext; simp [hsplit, restrictDerivation_apply hLJ]) hg hγL θ
    (fun h => by rw [hθ, restrictDerivation_apply hLJ, hγ]; congr 2; ring) hθL hθG hN hQ5 hm
  refine ⟨⟨V, hV, hVG⟩, ?_⟩
  obtain ⟨heR, hen⟩ := xpow_neg_addValReal_mul_isUnit_of_monoUnit hT hc hCF hF hg
  have P := unit_coeff_of_eq_unit_smul_add_xpow_smul hT hc hCF hB hF V θ W _ heR hen hWL (mem_normLtOneInSubalgebra_R_top_of_mem_normLtOneInSubalgebra_R_zero hT hc hCF hm) hVW
  let s : T.stageField F T.numBlocks := coordInLTop hT hc hCF hB (.inr (.inr pw))
  have hθs : ((θ s : T.stageField F T.numBlocks) : Ω) = 1 := by rw [hθ]; exact h1
  have := P.2 s (u_mem_R_top hT hc hCF pw) (by rw [hθs]; exact one_mem _) (by rw [hθs, norm_one])
  refine ⟨s, u_mem_R_top hT hc hCF pw, ?_⟩
  rw [← hV, this.2.2]; exact lt_irrefl 1

end Assembly

theorem unit_coeff_clause_with_ne_zero {c : TowerChart F T} (Dsh : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (h : (∃ (l : Fin F.valueRank) (s : T.stageField F T.numBlocks), (s : Ω) = c.monomial l ∧ (Dsh s : Ω) / s ≠ 0 ∧
        (Dsh s : Ω) / s ∈ c.stageRing T.numBlocks ∧ ((Dsh s : Ω) / s)⁻¹ ∈ c.stageRing T.numBlocks) ∨
      (∃ (j : Fin F.residueTrdeg) (s : T.stageField F T.numBlocks), (s : Ω) = F.residueCoord j ∧ (Dsh s : Ω) ≠ 0 ∧
        (Dsh s : Ω) ∈ c.stageRing T.numBlocks ∧ ((Dsh s : Ω))⁻¹ ∈ c.stageRing T.numBlocks)) :
    (∃ (l : Fin F.valueRank) (s : T.stageField F T.numBlocks), (s : Ω) = c.monomial l ∧ (Dsh s : Ω) ≠ 0 ∧
        (Dsh s : Ω) / s ≠ 0 ∧ (Dsh s : Ω) / s ∈ c.stageRing T.numBlocks ∧ ((Dsh s : Ω) / s)⁻¹ ∈ c.stageRing T.numBlocks) ∨
    (∃ (j : Fin F.residueTrdeg) (s : T.stageField F T.numBlocks), (s : Ω) = F.residueCoord j ∧ (Dsh s : Ω) ≠ 0 ∧
        (Dsh s : Ω) ≠ 0 ∧ (Dsh s : Ω) ∈ c.stageRing T.numBlocks ∧ ((Dsh s : Ω))⁻¹ ∈ c.stageRing T.numBlocks) := by
  rcases h with ⟨l, s, hs, h0, h1, h2⟩ | ⟨j, s, hs, h0, h1, h2⟩
  · exact Or.inl ⟨l, s, hs, fun h => h0 (by rw [h, zero_div]), h0, h1, h2⟩
  · exact Or.inr ⟨j, s, hs, h0, h0, h1, h2⟩

end Foliation.Curves.Local.ThickTowers
