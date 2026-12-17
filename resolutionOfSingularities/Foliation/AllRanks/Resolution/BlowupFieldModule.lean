import Foliation.AllRanks.Resolution.KummerFieldsPreserveChartRing

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

section gen
variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

def blowupBasisExponent : Fin (ci.numContacts + ci.complementRank) → ℕ := Fin.addCases (fun l => ci.scaledWeight l) (fun _ => 0)

def blowupBasisField : Fin (ci.numContacts + ci.complementRank) → Fin r → M := Fin.addCases (fun l => ci.transversalField l) (fun t => ci.β t)

lemma chartBasis_eq_kummerRootPowSmulField (j : Fin (ci.numContacts + ci.complementRank)) : ci.chartBasis j = kummerRootPowSmulField ci (blowupBasisExponent ci j) (blowupBasisField ci j) := by
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · funext i; simp [BlowupChartData.chartBasis, blowupBasisExponent, blowupBasisField, kummerRootPowSmulField]
  · funext i; simp [BlowupChartData.chartBasis, blowupBasisExponent, blowupBasisField, kummerRootPowSmulField]

lemma smul_chartRing_eq_coe_smul (a : ci.chartRing) (x : Fin r → ci.AdjoinRadicalAway) : a • x = (a : ci.AdjoinRadicalAway) • x := rfl

lemma smul_chartBasis_mem_chartFields {m : ci.AdjoinRadicalAway} (hm : m ∈ ci.chartRing) (j : Fin (ci.numContacts + ci.complementRank)) : m • ci.chartBasis j ∈ ci.chartFields := by
  have := Submodule.smul_mem ci.chartFields (⟨m, hm⟩ : ci.chartRing) (Submodule.subset_span ⟨j, rfl⟩)
  rwa [smul_chartRing_eq_coe_smul] at this

lemma complementSpan_le_chartFields : ci.complementSpan ≤ ci.chartFields := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  apply Submodule.subset_span
  refine ⟨Fin.natAdd ci.numContacts t, ?_⟩
  funext i; simp [BlowupChartData.chartBasis, BlowupChartData.fieldToLocal]

lemma kummerRootPowSmulField_add (e : ℕ) (η ζ : Fin r → M) : kummerRootPowSmulField ci e (η + ζ) = kummerRootPowSmulField ci e η + kummerRootPowSmulField ci e ζ := by
  funext i; simp [kummerRootPowSmulField, mul_add]

lemma kummerRootPowSmulField_sum {α : Type*} (s : Finset α) (e : ℕ) (η : α → Fin r → M) :
    kummerRootPowSmulField ci e (∑ a ∈ s, η a) = ∑ a ∈ s, kummerRootPowSmulField ci e (η a) := by
  funext i; simp [kummerRootPowSmulField, Finset.sum_apply, _root_.map_sum, Finset.mul_sum]

lemma kummerRootPowSmulField_smul (e : ℕ) (c : M) (η : Fin r → M) :
    kummerRootPowSmulField ci e (c • η) = (ci.radical ^ e * ci.toAdjoinRadicalAway c) • ci.fieldToLocal η := by
  funext i; simp [kummerRootPowSmulField, BlowupChartData.fieldToLocal, smul_eq_mul]; ring

lemma kummerRootPowSmulField_zero_eq_fieldToLocal (η : Fin r → M) : kummerRootPowSmulField ci 0 η = ci.fieldToLocal η := by
  funext i; simp [kummerRootPowSmulField, BlowupChartData.fieldToLocal]

end gen

section hyp
variable {M : Type u} [CommRing M] {Δ : DerivationDatum M} {ci : BlowupChartData M Δ.rank} {v : List ℚ}

lemma hyp_one_le_weight (hH : ci.ChartHypotheses Δ rfl v) : 1 ≤ ci.denominator := hH.2.1
lemma hyp_one_le_order (hH : ci.ChartHypotheses Δ rfl v) : 1 ≤ ci.exponent := hH.2.2.1
lemma hyp_isUnit_natCast (hH : ci.ChartHypotheses Δ rfl v) : ∀ n : ℕ, n ≠ 0 → IsUnit (n : M) := hH.1.2.1
lemma hyp_F_mem_Jr (hH : ci.ChartHypotheses Δ rfl v) : ci.radicand ∈ ci.reesIdeal ci.exponent := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hF, -⟩ := hH; exact hF
lemma hyp_x_mem_Jr_inv_a (hH : ci.ChartHypotheses Δ rfl v) (l : Fin ci.numContacts) : ci.contact l ∈ ci.reesIdeal (1 / ci.invariant l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hx, -⟩ := hH; exact hx l
lemma hyp_act_Y_x_eq_ite (hH : ci.ChartHypotheses Δ rfl v) (l i : Fin ci.numContacts) :
    Δ.action (ci.transversalField l) (ci.contact i) = if l = i then 1 else 0 := by
  obtain ⟨-, -, -, -, -, hY, -⟩ := hH
  have := hY l i
  simpa only [Fin.cast_eq_self] using this
lemma hyp_act_β_x_eq_zero (hH : ci.ChartHypotheses Δ rfl v) (t : Fin ci.complementRank) (i : Fin ci.numContacts) : Δ.action (ci.β t) (ci.contact i) = 0 := by
  obtain ⟨-, -, -, -, -, -, hβ, -⟩ := hH
  have := hβ t i
  simpa only [Fin.cast_eq_self] using this
lemma hyp_inv_a_eq_wa_div_weight (hH : ci.ChartHypotheses Δ rfl v) (l : Fin ci.numContacts) : (1 : ℚ) / ci.invariant l = (ci.scaledWeight l : ℚ) / ci.denominator := by
  obtain ⟨-, hw, -, -, -, -, -, -, hwa, -⟩ := hH
  rw [hwa l, div_div, mul_comm, ← div_div, div_self (weight_cast_ne_zero ci hw), one_div]
lemma hyp_x_mem_Jr_wa_div_weight (hH : ci.ChartHypotheses Δ rfl v) (l : Fin ci.numContacts) : ci.contact l ∈ ci.reesIdeal ((ci.scaledWeight l : ℚ) / ci.denominator) := by
  rw [← hyp_inv_a_eq_wa_div_weight hH]; exact hyp_x_mem_Jr_inv_a hH l

lemma hyp_exists_eq_sum_Y_add_sum_β (hH : ci.ChartHypotheses Δ rfl v) (η : Fin Δ.rank → M) :
    ∃ d : Fin ci.complementRank → M, η = ∑ l, Δ.action η (ci.contact l) • ci.transversalField l + ∑ t, d t • ci.β t := by
  have hdec := hH.2.2.2.2.2.2.2.1
  obtain ⟨cd, hcd, -⟩ := hdec η
  refine ⟨cd.2, ?_⟩
  have hc : ∀ l, Δ.action η (ci.contact l) = cd.1 l := by
    intro l
    rw [hcd, act_add_left, act_sum_left, act_sum_left]
    simp [act_smul_left, hyp_act_Y_x_eq_ite hH, hyp_act_β_x_eq_zero hH]
  simp only [hc]
  exact hcd

lemma hyp_β_mem_G_contacts (hH : ci.ChartHypotheses Δ rfl v) (t : Fin ci.complementRank) : ci.β t ∈ Δ.fieldsVanishingOn ci.contactList := by
  intro y hy
  simp only [BlowupChartData.contactList, List.mem_reverse, List.mem_ofFn] at hy
  obtain ⟨i, rfl⟩ := hy
  exact hyp_act_β_x_eq_zero hH t i

lemma hyp_Y_mem_G_take_contacts (hH : ci.ChartHypotheses Δ rfl v) (l : Fin ci.numContacts) :
    ci.transversalField l ∈ Δ.fieldsVanishingOn ((List.ofFn ci.contact).take l).reverse := by
  intro y hy
  rw [List.mem_reverse] at hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  rw [List.length_take, List.length_ofFn] at hi
  have hil : i < (l : ℕ) := lt_of_lt_of_le hi (min_le_left _ _)
  have hip : i < ci.numContacts := lt_of_lt_of_le hi (min_le_right _ _)
  rw [List.getElem_take, List.getElem_ofFn]
  rw [hyp_act_Y_x_eq_ite hH, if_neg]
  intro h
  rw [h] at hil
  simp at hil

lemma hyp_hasDegree_wa_div_weight_of_mem_G_take (hH : ci.ChartHypotheses Δ rfl v) (i : Fin ci.numContacts) (η : Fin Δ.rank → M)
    (hη : η ∈ Δ.fieldsVanishingOn ((List.ofFn ci.contact).take i).reverse) :
    Δ.HasDegree ci.reesIdeal η ((ci.scaledWeight i : ℚ) / ci.denominator) := by
  rw [← hyp_inv_a_eq_wa_div_weight hH]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hG, -⟩ := hH
  exact hG i η hη

lemma hyp_hasDegree_zero_of_mem_G_contacts (hH : ci.ChartHypotheses Δ rfl v) (η : Fin Δ.rank → M) (hη : η ∈ Δ.fieldsVanishingOn ci.contactList) :
    Δ.HasDegree ci.reesIdeal η 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGp, -⟩ := hH
  exact hGp η hη

lemma hasDegree_blowupBasisField (hH : ci.ChartHypotheses Δ rfl v) (j : Fin (ci.numContacts + ci.complementRank)) :
    Δ.HasDegree ci.reesIdeal (blowupBasisField ci j) ((blowupBasisExponent ci j : ℚ) / ci.denominator) := by
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · simp only [blowupBasisExponent, blowupBasisField, Fin.addCases_left]
    exact hyp_hasDegree_wa_div_weight_of_mem_G_take hH l _ (hyp_Y_mem_G_take_contacts hH l)
  · simp only [blowupBasisExponent, blowupBasisField, Fin.addCases_right, Nat.cast_zero, zero_div]
    exact hyp_hasDegree_zero_of_mem_G_contacts hH _ (hyp_β_mem_G_contacts hH t)

lemma act_blowupBasisField_x_eq_zero_or_one (hH : ci.ChartHypotheses Δ rfl v) (j : Fin (ci.numContacts + ci.complementRank)) (m : Fin ci.numContacts) :
    Δ.action (blowupBasisField ci j) (ci.contact m) = 0 ∨ Δ.action (blowupBasisField ci j) (ci.contact m) = 1 := by
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · simp only [blowupBasisField, Fin.addCases_left, hyp_act_Y_x_eq_ite hH]
    split_ifs <;> simp
  · simp only [blowupBasisField, Fin.addCases_right, hyp_act_β_x_eq_zero hH]
    simp

variable (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway)

lemma actionLocal_chartBasis_preserves_chartRing_and_radical_dvd (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (j : Fin (ci.numContacts + ci.complementRank)) :
    (∀ g ∈ ci.chartRing, ci.actionLocal Dt (ci.chartBasis j) g ∈ ci.chartRing) ∧
    ∃ m ∈ ci.chartRing, ci.actionLocal Dt (ci.chartBasis j) ci.radical = ci.radical * m := by
  rw [chartBasis_eq_kummerRootPowSmulField]
  exact kummerRootPowSmulField_stabilizes_chartRing Δ ci Dt (hyp_isUnit_natCast hH) (hyp_one_le_weight hH) (hyp_one_le_order hH) hE _ _ (hasDegree_blowupBasisField hH j) (hyp_F_mem_Jr hH)

lemma actionLocal_chartFields_preserves_chartRing_and_radical_dvd (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (η : Fin Δ.rank → ci.AdjoinRadicalAway)
    (hη : η ∈ ci.chartFields) :
    (∀ g ∈ ci.chartRing, ci.actionLocal Dt η g ∈ ci.chartRing) ∧ ∃ m ∈ ci.chartRing, ci.actionLocal Dt η ci.radical = ci.radical * m := by
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact actionLocal_chartBasis_preserves_chartRing_and_radical_dvd Dt hH hE j
  | zero =>
    refine ⟨fun g _ => ?_, ⟨0, zero_mem _, ?_⟩⟩
    · rw [actionLocal_zero_field]; exact zero_mem _
    · rw [actionLocal_zero_field, mul_zero]
  | add x y _ _ hx hy =>
    obtain ⟨hx1, mx, hmx, ex⟩ := hx
    obtain ⟨hy1, my, hmy, ey⟩ := hy
    refine ⟨fun g hg => ?_, ⟨mx + my, add_mem hmx hmy, ?_⟩⟩
    · rw [actionLocal_add_field]; exact add_mem (hx1 g hg) (hy1 g hg)
    · rw [actionLocal_add_field, ex, ey, mul_add]
  | smul a x _ hx =>
    obtain ⟨hx1, mx, hmx, ex⟩ := hx
    rw [smul_chartRing_eq_coe_smul]
    refine ⟨fun g hg => ?_, ⟨a * mx, mul_mem a.2 hmx, ?_⟩⟩
    · rw [actionLocal_smul_field]; exact mul_mem a.2 (hx1 g hg)
    · rw [actionLocal_smul_field, ex]; ring

lemma fieldToLocal_mem_complementSpan_of_mem_G_contacts (hH : ci.ChartHypotheses Δ rfl v) (η : Fin Δ.rank → M) (hη : η ∈ Δ.fieldsVanishingOn ci.contactList) :
    ci.fieldToLocal η ∈ ci.complementSpan := by
  obtain ⟨d, hd⟩ := hyp_exists_eq_sum_Y_add_sum_β hH η
  have h0 : ∀ l, Δ.action η (ci.contact l) = 0 := by
    intro l
    apply hη
    simp [BlowupChartData.contactList]
  rw [hd]
  simp only [h0, zero_smul, Finset.sum_const_zero, zero_add]
  have : ci.fieldToLocal (∑ t, d t • ci.β t) = ∑ t, ci.toAdjoinRadicalAway (d t) • ci.fieldToLocal (ci.β t) := by
    funext i; simp [BlowupChartData.fieldToLocal, Finset.sum_apply, _root_.map_sum]
  rw [this]
  refine Submodule.sum_mem _ (fun t _ => ?_)
  have := Submodule.smul_mem ci.complementSpan (⟨ci.toAdjoinRadicalAway (d t), BlowupChartRing.ι_mem ci _⟩ : ci.chartRing)
    (Submodule.subset_span ⟨t, rfl⟩)
  rwa [smul_chartRing_eq_coe_smul] at this

lemma kummerRootPowSmulField_mem_chartFields_of_hasDegree (hH : ci.ChartHypotheses Δ rfl v) (e : ℕ) (η : Fin Δ.rank → M)
    (hη : Δ.HasDegree ci.reesIdeal η ((e : ℚ) / ci.denominator)) : kummerRootPowSmulField ci e η ∈ ci.chartFields := by
  obtain ⟨d, hd⟩ := hyp_exists_eq_sum_Y_add_sum_β hH η
  rw [hd, kummerRootPowSmulField_add, kummerRootPowSmulField_sum, kummerRootPowSmulField_sum]
  apply add_mem
  · refine Submodule.sum_mem _ (fun l _ => ?_)
    rw [kummerRootPowSmulField_smul]
    have hc : Δ.action η (ci.contact l) ∈ ci.reesIdeal (((ci.scaledWeight l : ℤ) - e : ℤ) / ci.denominator) := by
      have h := hη _ _ (hyp_x_mem_Jr_wa_div_weight hH l)
      convert h using 2
      push_cast
      ring
    have hm := BlowupChartRing.ι_mul_radicalZpow_neg_mem_of_mem_Jr ci (hyp_one_le_weight hH) hc
    have heq : (ci.radical ^ e * ci.toAdjoinRadicalAway (Δ.action η (ci.contact l))) • ci.fieldToLocal (ci.transversalField l) =
        (ci.toAdjoinRadicalAway (Δ.action η (ci.contact l)) * ci.radicalZpow (-((ci.scaledWeight l : ℤ) - e))) • ci.chartBasis (Fin.castAdd ci.complementRank l) := by
      have hs : ci.radical ^ e = ci.radicalZpow (-((ci.scaledWeight l : ℤ) - e)) * ci.radical ^ ci.scaledWeight l := by
        rw [← BlowupChartRing.radicalZpow_natCast, ← BlowupChartRing.radicalZpow_natCast, ← BlowupChartRing.radicalZpow_add]; congr 1; ring
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, BlowupChartData.fieldToLocal, BlowupChartData.chartBasis, Fin.addCases_left, hs]
      ring
    rw [heq]
    exact smul_chartBasis_mem_chartFields ci hm _
  · refine Submodule.sum_mem _ (fun t _ => ?_)
    rw [kummerRootPowSmulField_smul]
    have heq : (ci.radical ^ e * ci.toAdjoinRadicalAway (d t)) • ci.fieldToLocal (ci.β t) =
        (ci.radical ^ e * ci.toAdjoinRadicalAway (d t)) • ci.chartBasis (Fin.natAdd ci.numContacts t) := by
      funext i; simp [BlowupChartData.fieldToLocal, BlowupChartData.chartBasis]
    rw [heq]
    exact smul_chartBasis_mem_chartFields ci (mul_mem (pow_mem ci.radical_mem_chartRing _) (BlowupChartRing.ι_mem ci _)) _

lemma actionLocal_chartFields_x_mem_radical_pow_wa_chartRing (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (l : Fin ci.numContacts)
    (η : Fin Δ.rank → ci.AdjoinRadicalAway) (hη : η ∈ ci.chartFields) :
    ∃ m ∈ ci.chartRing, ci.actionLocal Dt η (ci.toAdjoinRadicalAway (ci.contact l)) = ci.radical ^ ci.scaledWeight l * m := by
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    revert j
    refine fun j => Fin.addCases (fun m => ?_) (fun t => ?_) j
    · rw [chartBasis_eq_kummerRootPowSmulField]
      simp only [blowupBasisExponent, blowupBasisField, Fin.addCases_left]
      rw [actionLocal_kummerRootPowSmulField_ι Δ ci Dt hE, hyp_act_Y_x_eq_ite hH]
      by_cases h : m = l
      · subst h; exact ⟨1, one_mem _, by simp⟩
      · exact ⟨0, zero_mem _, by simp [h]⟩
    · rw [chartBasis_eq_kummerRootPowSmulField]
      simp only [blowupBasisExponent, blowupBasisField, Fin.addCases_right]
      rw [actionLocal_kummerRootPowSmulField_ι Δ ci Dt hE, hyp_act_β_x_eq_zero hH]
      exact ⟨0, zero_mem _, by simp⟩
  | zero => exact ⟨0, zero_mem _, by rw [actionLocal_zero_field, mul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨mx, hmx, ex⟩ := hx
    obtain ⟨my, hmy, ey⟩ := hy
    exact ⟨mx + my, add_mem hmx hmy, by rw [actionLocal_add_field, ex, ey, mul_add]⟩
  | smul a x _ hx =>
    obtain ⟨mx, hmx, ex⟩ := hx
    rw [smul_chartRing_eq_coe_smul]
    exact ⟨a * mx, mul_mem a.2 hmx, by rw [actionLocal_smul_field, ex]; ring⟩

lemma actionLocal_complementSpan_x_eq_zero (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (l : Fin ci.numContacts)
    (θ : Fin Δ.rank → ci.AdjoinRadicalAway) (hθ : θ ∈ ci.complementSpan) : ci.actionLocal Dt θ (ci.toAdjoinRadicalAway (ci.contact l)) = 0 := by
  induction hθ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    rw [actionLocal_fieldToLocal_ι_eq_ι_act Δ ci Dt hE, hyp_act_β_x_eq_zero hH, _root_.map_zero]
  | zero => rw [actionLocal_zero_field]
  | add x y _ _ hx hy => rw [actionLocal_add_field, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_chartRing_eq_coe_smul, actionLocal_smul_field, hx, mul_zero]

lemma sum_Y_add_mem_chartFields_iff_coeff_mem_radical_pow_chartRing (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (c : Fin ci.numContacts → ci.AdjoinRadicalAway)
    (θ : Fin Δ.rank → ci.AdjoinRadicalAway) (hθ : θ ∈ ci.complementSpan) :
    (∑ l, c l • ci.fieldToLocal (ci.transversalField l)) + θ ∈ ci.chartFields ↔
      ∀ l, ∃ m ∈ ci.chartRing, c l = ci.radical ^ ci.scaledWeight l * m := by
  constructor
  · intro h l
    obtain ⟨m, hm, e⟩ := actionLocal_chartFields_x_mem_radical_pow_wa_chartRing Dt hH hE l _ h
    refine ⟨m, hm, ?_⟩
    rw [← e, actionLocal_add_field, actionLocal_complementSpan_x_eq_zero Dt hH hE l θ hθ, add_zero, actionLocal_sum_field]
    simp only [actionLocal_smul_field, actionLocal_fieldToLocal_ι_eq_ι_act Δ ci Dt hE, hyp_act_Y_x_eq_ite hH]
    simp
  · intro h
    apply add_mem _ (complementSpan_le_chartFields ci hθ)
    refine Submodule.sum_mem _ (fun l _ => ?_)
    obtain ⟨m, hm, e⟩ := h l
    have heq : c l • ci.fieldToLocal (ci.transversalField l) = m • ci.chartBasis (Fin.castAdd ci.complementRank l) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, BlowupChartData.fieldToLocal, BlowupChartData.chartBasis, Fin.addCases_left, e]
      ring
    rw [heq]
    exact smul_chartBasis_mem_chartFields ci hm _

end hyp

end

end Foliation.AllRanks.Resolution
