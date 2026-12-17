import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.GroundFieldChangePropositions
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisMonomial
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.MutuallyDenseRestriction

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem restrict_apply {κ : Subfield Ω} (L : IntermediateField κ Ω) (y : L) : Desingularization.restrict w L y = w (y : Ω) := rfl

theorem exists_valuation_eq_of_inValuationClosure {X Y : Set Ω} (h : InValuationClosure w X Y) {x : Ω} (hx : x ∈ X) (h0 : (0 : Ω) ∈ Y) :
    ∃ y ∈ Y, w y = w x := by
  by_cases hx0 : x = 0
  · exact ⟨0, h0, by simp [hx0]⟩
  have hpos : 0 < w x := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr hx0)
  obtain ⟨y, hy, hlt⟩ := h x hx _ hpos
  exact ⟨y, hy, Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact hlt)⟩

theorem exists_multiplicativelyIndependentValues_of_inValuationClosure {κ₁ κ₂ : Subfield Ω} (L₁ : IntermediateField κ₁ Ω) (L₂ : IntermediateField κ₂ Ω)
    (h : InValuationClosure w (L₁ : Set Ω) L₂) (m : ℕ) (hm : ∃ x : Fin m → L₁, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L₁) x) :
    ∃ x : Fin m → L₂, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L₂) x := by
  obtain ⟨x, hx0, hxi⟩ := hm
  choose y hy hyv using fun i => exists_valuation_eq_of_inValuationClosure w h (x i).2 L₂.zero_mem
  refine ⟨fun i => ⟨y i, hy i⟩, fun i h0 => ?_, fun a ha => hxi a ?_⟩
  · apply hx0 i
    have e : y i = 0 := congrArg Subtype.val h0
    have := hyv i
    rw [e, map_zero] at this
    exact Subtype.ext ((Valuation.zero_iff w).mp this.symm)
  · simpa [restrict_apply, hyv] using ha

theorem rationalRank_restrict_eq_of_inValuationClosure {κ₁ κ₂ : Subfield Ω} (L₁ : IntermediateField κ₁ Ω) (L₂ : IntermediateField κ₂ Ω)
    (h12 : InValuationClosure w (L₁ : Set Ω) L₂) (h21 : InValuationClosure w (L₂ : Set Ω) L₁) :
    Desingularization.rationalRank (Desingularization.restrict w L₁) = Desingularization.rationalRank (Desingularization.restrict w L₂) := by
  unfold Desingularization.rationalRank
  congr 1
  ext m
  exact ⟨exists_multiplicativelyIndependentValues_of_inValuationClosure w L₁ L₂ h12 m, exists_multiplicativelyIndependentValues_of_inValuationClosure w L₂ L₁ h21 m⟩

end

section
variable (p : ℕ) [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem valuation_sum_sub_sum_lt_one {ι : Type} [Fintype ι] [DecidableEq ι] (T : (ι → Fin p) → Ω) (hT : ∀ I, w (T I) ≤ 1)
    (a b : (ι → Fin p) → Ω) (hab : ∀ I, w (a I - b I) < 1) :
    w (∑ I, T I * a I ^ p - ∑ I, T I * b I ^ p) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w one_ne_zero fun I _ => ?_
  rw [← mul_sub, ← sub_pow_char, map_mul, map_pow]
  calc w (T I) * w (a I - b I) ^ p ≤ 1 * w (a I - b I) ^ p := mul_le_mul_of_nonneg_right (hT I) zero_le
    _ < 1 := by rw [one_mul]; exact pow_lt_one₀ zero_le (hab I) hp.out.ne_zero

theorem isResiduePBasis_restrict_of_inValuationClosure {κ₁ κ₂ : Subfield Ω} (L₁ : IntermediateField κ₁ Ω) (L₂ : IntermediateField κ₂ Ω)
    (h12 : InValuationClosure w (L₁ : Set Ω) L₂) (h21 : InValuationClosure w (L₂ : Set Ω) L₁)
    {ι : Type} [Fintype ι] [DecidableEq ι] (u₁ : ι → L₁) (u₂ : ι → L₂) (hu : ∀ i, (u₁ i : Ω) = u₂ i)
    (h : IsResiduePBasis p (Desingularization.restrict w L₁) u₁) : IsResiduePBasis p (Desingularization.restrict w L₂) u₂ := by
  obtain ⟨h1, h2, h3⟩ := h
  set T : (ι → Fin p) → Ω := fun I => ∏ i, ((u₂ i : L₂) : Ω) ^ (I i : ℕ) with hTdef
  have hu1 : ∀ i, w ((u₂ i : L₂) : Ω) = 1 := fun i => by rw [← hu]; exact h1 i
  have hT : ∀ I, w (T I) ≤ 1 := fun I => by simp [hTdef, map_prod, hu1]
  have hc₁ : ∀ a : (ι → Fin p) → L₁, ((∑ I, monomial p u₁ I * a I ^ p : L₁) : Ω) = ∑ I, T I * (a I : Ω) ^ p := by
    intro a; simp [monomial, hTdef, hu]
  have hc₂ : ∀ a : (ι → Fin p) → L₂, ((∑ I, monomial p u₂ I * a I ^ p : L₂) : Ω) = ∑ I, T I * (a I : Ω) ^ p := by
    intro a; simp [monomial, hTdef]
  refine ⟨hu1, fun g hg => ?_, fun a ha hlt => ?_⟩
  · rw [restrict_apply] at hg
    obtain ⟨g₁, hg₁, hgg⟩ := h21 (g : Ω) g.2 1 one_pos
    have hg₁1 : Desingularization.restrict w L₁ ⟨g₁, hg₁⟩ ≤ 1 := by
      show w g₁ ≤ 1
      rw [show g₁ = (g : Ω) - ((g : Ω) - g₁) by ring]
      exact w.map_sub_le hg hgg.le
    obtain ⟨a₁, ha₁, hlt₁⟩ := h2 ⟨g₁, hg₁⟩ hg₁1
    choose a₂ ha₂ hna using fun I => h12 ((a₁ I : L₁) : Ω) (a₁ I).2 1 one_pos
    refine ⟨fun I => ⟨a₂ I, ha₂ I⟩, fun I => ?_, ?_⟩
    · show w (a₂ I) ≤ 1
      rw [show a₂ I = ((a₁ I : L₁) : Ω) - (((a₁ I : L₁) : Ω) - a₂ I) by ring]
      exact w.map_sub_le (ha₁ I) (hna I).le
    · rw [restrict_apply, AddSubgroupClass.coe_sub, hc₂]
      rw [restrict_apply, AddSubgroupClass.coe_sub, hc₁] at hlt₁
      change w (g₁ - ∑ I, T I * ((a₁ I : L₁) : Ω) ^ p) < 1 at hlt₁
      change w ((g : Ω) - ∑ I, T I * a₂ I ^ p) < 1
      have := valuation_sum_sub_sum_lt_one p w T hT (fun I => ((a₁ I : L₁) : Ω)) a₂ hna
      rw [show (g : Ω) - ∑ I, T I * a₂ I ^ p =
        ((g : Ω) - g₁) + ((g₁ - ∑ I, T I * ((a₁ I : L₁) : Ω) ^ p) +
          (∑ I, T I * ((a₁ I : L₁) : Ω) ^ p - ∑ I, T I * a₂ I ^ p)) by ring]
      exact w.map_add_lt hgg (w.map_add_lt hlt₁ this)
  · rw [restrict_apply, hc₂] at hlt
    choose a₁ ha₁ hna using fun I => h21 ((a I : L₂) : Ω) (a I).2 1 one_pos
    have ha₁1 : ∀ I, Desingularization.restrict w L₁ ⟨a₁ I, ha₁ I⟩ ≤ 1 := fun I => by
      show w (a₁ I) ≤ 1
      rw [show a₁ I = ((a I : L₂) : Ω) - (((a I : L₂) : Ω) - a₁ I) by ring]
      exact w.map_sub_le (ha I) (hna I).le
    have hlt₁ : Desingularization.restrict w L₁ (∑ I, monomial p u₁ I * (⟨a₁ I, ha₁ I⟩ : L₁) ^ p) < 1 := by
      rw [restrict_apply, hc₁]
      change w (∑ I, T I * a₁ I ^ p) < 1
      have := valuation_sum_sub_sum_lt_one p w T hT (fun I => ((a I : L₂) : Ω)) a₁ hna
      rw [show ∑ I, T I * a₁ I ^ p = ∑ I, T I * ((a I : L₂) : Ω) ^ p -
        (∑ I, T I * ((a I : L₂) : Ω) ^ p - ∑ I, T I * a₁ I ^ p) by ring]
      exact w.map_sub_lt hlt this
    intro I
    have := h3 (fun I => ⟨a₁ I, ha₁ I⟩) ha₁1 hlt₁ I
    change w (a₁ I) < 1 at this
    rw [restrict_apply, show ((a I : L₂) : Ω) = a₁ I + (((a I : L₂) : Ω) - a₁ I) by ring]
    exact w.map_add_lt this (hna I)

theorem isValueGroupModPBasis_restrict_of_inValuationClosure {κ₁ κ₂ : Subfield Ω} (L₁ : IntermediateField κ₁ Ω) (L₂ : IntermediateField κ₂ Ω)
    (h12 : InValuationClosure w (L₁ : Set Ω) L₂) (h21 : InValuationClosure w (L₂ : Set Ω) L₁)
    {ι : Type} [Fintype ι] (u₁ : ι → L₁) (u₂ : ι → L₂) (hu : ∀ i, (u₁ i : Ω) = u₂ i)
    (h : IsValueGroupModPBasis p (Desingularization.restrict w L₁) u₁) : IsValueGroupModPBasis p (Desingularization.restrict w L₂) u₂ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : ∀ i, w ((u₂ i : L₂) : Ω) = w ((u₁ i : L₁) : Ω) := fun i => by rw [hu]
  refine ⟨fun i h0 => h1 i (Subtype.ext ?_), fun g hg => ?_, fun a z hz => ?_⟩
  · rw [hu i]; exact congrArg Subtype.val h0
  · obtain ⟨g₁, hg₁, hgv⟩ := exists_valuation_eq_of_inValuationClosure w h21 g.2 L₁.zero_mem
    have hg₁0 : (⟨g₁, hg₁⟩ : L₁) ≠ 0 := by
      intro h0; apply hg
      have e : g₁ = 0 := congrArg Subtype.val h0
      rw [e, map_zero] at hgv
      exact Subtype.ext ((Valuation.zero_iff w).mp hgv.symm)
    obtain ⟨a, z, hz0, hze⟩ := h2 ⟨g₁, hg₁⟩ hg₁0
    obtain ⟨z₂, hz₂, hzv⟩ := exists_valuation_eq_of_inValuationClosure w h12 z.2 L₂.zero_mem
    refine ⟨a, ⟨z₂, hz₂⟩, ?_, ?_⟩
    · intro h0; apply hz0
      have e : z₂ = 0 := congrArg Subtype.val h0
      rw [e, map_zero] at hzv
      exact Subtype.ext ((Valuation.zero_iff w).mp hzv.symm)
    · change w g₁ = (∏ i, w ((u₁ i : L₁) : Ω) ^ (a i : ℕ)) * w (z : Ω) ^ p at hze
      change w (g : Ω) = (∏ i, w ((u₂ i : L₂) : Ω) ^ (a i : ℕ)) * w z₂ ^ p
      rw [← hgv, hze, hzv]; simp only [hv]
  · obtain ⟨z₁, hz₁, hzv⟩ := exists_valuation_eq_of_inValuationClosure w h21 z.2 L₁.zero_mem
    refine h3 a ⟨z₁, hz₁⟩ ?_
    change (∏ i, w ((u₂ i : L₂) : Ω) ^ (a i : ℕ)) = w (z : Ω) ^ p at hz
    change (∏ i, w ((u₁ i : L₁) : Ω) ^ (a i : ℕ)) = w z₁ ^ p
    rw [hzv, ← hz]; simp only [hv]

theorem mutuallyDenseSameRatRankAndPBases : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.MutuallyDenseSameRatRankAndPBases.{u} p := by
  intro Ω _ _ w κ₁ κ₂ L₁ L₂ h12 h21
  exact ⟨rationalRank_restrict_eq_of_inValuationClosure w L₁ L₂ h12 h21, fun u₁ u₂ hu =>
    ⟨isResiduePBasis_restrict_of_inValuationClosure p w L₁ L₂ h12 h21 u₁ u₂ hu, isValueGroupModPBasis_restrict_of_inValuationClosure p w L₁ L₂ h12 h21 u₁ u₂ hu⟩⟩

end

section
variable (p : ℕ) [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem mul_pow_le_valuation_sum_of_approx {κ₁ : Subfield Ω} (L₁ : IntermediateField κ₁ Ω) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : (ι → Fin p) → Ω) (c : ℝ≥0) (hc : 0 < c)
    (hb : ∀ (a : (ι → Fin p) → L₁) (I : ι → Fin p), c * w (a I : Ω) ^ p ≤ w (∑ J, T J * (a J : Ω) ^ p))
    (a : (ι → Fin p) → Ω) (ha : ∀ J, ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ (L₁ : Set Ω), w (a J - b) < ε) (I : ι → Fin p) :
    c * w (a I) ^ p ≤ w (∑ J, T J * a J ^ p) := by
  by_cases ha0 : a I = 0
  · rw [ha0, map_zero, zero_pow hp.out.ne_zero, mul_zero]; exact zero_le
  set s := w (a I) with hs
  have hs0 : 0 < s := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr ha0)
  set B : ℝ≥0 := ∑ J, w (T J) + 1 with hB
  have hB0 : 0 < B := add_pos_of_nonneg_of_pos zero_le one_pos
  have hValBound : ∀ J, w (T J) ≤ B := fun J => by
    have := Finset.single_le_sum (f := fun J => w (T J)) (fun J _ => zero_le) (Finset.mem_univ J)
    exact le_trans this le_self_add
  set δ : ℝ≥0 := min (1/2) (c / (2 * B)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set ε := s * δ with hε
  have hε0 : 0 < ε := mul_pos hs0 hδ0
  have hεs : ε < s := by
    calc ε = s * δ := rfl
      _ < s * 1 := mul_lt_mul_of_pos_left hδ1 hs0
      _ = s := mul_one s
  choose a' ha'L ha'ε using fun J => ha J ε hε0
  have key := hb (fun J => ⟨a' J, ha'L J⟩) I
  change c * w (a' I) ^ p ≤ w (∑ J, T J * a' J ^ p) at key
  have hwI : w (a' I) = s :=
    Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le (ha'ε I) hεs.le)
  rw [hwI] at key
  have hdiff : w (∑ J, T J * a' J ^ p - ∑ J, T J * a J ^ p) ≤ B * ε ^ p := by
    rw [← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le w fun J _ => ?_
    rw [← mul_sub, ← sub_pow_char, map_mul, map_pow]
    exact mul_le_mul' (hValBound J) (pow_le_pow_left₀ zero_le (by rw [Valuation.map_sub_swap]; exact (ha'ε J).le) p)
  have hεp : B * ε ^ p < c * s ^ p := by
    calc B * ε ^ p = B * (s ^ p * δ ^ p) := by rw [hε, mul_pow]
      _ ≤ B * (s ^ p * δ) := by gcongr; exact pow_le_of_le_one zero_le hδ1.le hp.out.ne_zero
      _ ≤ B * (s ^ p * (c / (2 * B))) := by gcongr; exact min_le_right _ _
      _ = c * s ^ p / 2 := by field_simp
      _ < c * s ^ p := NNReal.half_lt_self (by positivity)
  have hle : w (∑ J, T J * a' J ^ p) ≤
      max (w (∑ J, T J * a J ^ p)) (w (∑ J, T J * a' J ^ p - ∑ J, T J * a J ^ p)) := by
    conv_lhs => rw [show ∑ J, T J * a' J ^ p = ∑ J, T J * a J ^ p + (∑ J, T J * a' J ^ p - ∑ J, T J * a J ^ p) by ring]
    exact w.map_add _ _
  rcases le_max_iff.mp (key.trans hle) with h | h
  · exact h
  · exact absurd (h.trans hdiff) (not_le.mpr hεp)

theorem thickPBasisTransferToClosure : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.ThickPBasisTransferToClosure.{u} p := by
  intro Ω _ _ w κ₁ κ₂ L₁ L₂ h21 hth ι _ _ t₁ t₂ ht ht₁
  obtain ⟨c₁, hc₁, hb⟩ := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.exists_pos_mul_pow_le_valuation_sum_of_isThick p hth (fun I : ι → Fin p => ∏ i, t₁ i ^ (I i : ℕ)) (by
    intro a ha
    obtain ⟨a0, -, huniq⟩ := ht₁ 0
    have e1 := huniq a ha.symm
    have e2 := huniq 0 (by simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, zero_pow hp.out.ne_zero])
    intro I
    rw [e1, ← e2]; rfl)
  set T : (ι → Fin p) → Ω := fun J => ∏ i, ((t₂ i : L₂) : Ω) ^ (J i : ℕ) with hTdef
  have hbΩ : ∀ (a : (ι → Fin p) → L₁) (I : ι → Fin p), c₁ * w (a I : Ω) ^ p ≤ w (∑ J, T J * (a J : Ω) ^ p) := by
    intro a I
    have := hb a I
    simp only [restrict_apply] at this
    push_cast at this
    simpa [hTdef, ht] using this
  have hcl : ∀ (y : (ι → Fin p) → Ω), (∀ J, y J ∈ L₂) → ∀ I, c₁ * w (y I) ^ p ≤ w (∑ J, T J * y J ^ p) :=
    fun y hy I => mul_pow_le_valuation_sum_of_approx p w L₁ T c₁ hc₁ hbΩ y (fun J => h21 (y J) (hy J)) I
  refine ⟨fun a ha I => ?_, fun ht₂ => ?_⟩
  · have h0 : ∑ J, T J * ((a J : L₂) : Ω) ^ p = 0 := by
      have := congrArg (fun x : L₂ => (x : Ω)) ha
      simpa [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, hTdef] using this
    have h1 := hcl (fun J => (a J : Ω)) (fun J => (a J).2) I
    rw [h0, map_zero] at h1
    have h2 : w ((a I : L₂) : Ω) ^ p = 0 := by
      rcases mul_eq_zero.mp (le_antisymm h1 zero_le) with h | h
      · exact absurd h hc₁.ne'
      · exact h
    have h3 : w ((a I : L₂) : Ω) = 0 := (pow_eq_zero_iff hp.out.ne_zero).mp h2
    exact Subtype.ext ((Valuation.zero_iff w).mp h3)
  · refine Desingularization.LogResolution.FFiniteRings.GroundFieldChange.isThick_of_isPBasis p w L₂ t₂ ht₂ (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.frobeniusImage p L₂.toSubfield)
      (fun a ha => (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.mem_frobeniusImage p).2 ⟨a, ha, rfl⟩) c₁ hc₁ fun x I => ?_
    choose y hy hyx using fun J => (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.mem_frobeniusImage p).1 (x J).2
    have e : ∑ J, (x J : Ω) * Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (fun i => (t₂ i : Ω)) J = ∑ J, T J * y J ^ p := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← hyx J, mul_comm]; rfl
    rw [e, ← hyx I, map_pow]
    exact hcl y hy I

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.MutuallyDenseRestriction
