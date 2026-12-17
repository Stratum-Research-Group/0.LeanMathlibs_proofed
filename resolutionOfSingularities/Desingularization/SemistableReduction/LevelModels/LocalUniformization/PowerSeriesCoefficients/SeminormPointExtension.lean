import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeminormFractionValue
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {ν : K → ℝ}

theorem ne_zero_of_map_ne_zero (h : IsBoundedMulSeminorm R ν) {c : K} (hc : ν c ≠ 0) : c ≠ 0 := fun e => hc (by rw [e, h.zero])

theorem fractionValue_of_mem (h : IsBoundedMulSeminorm R ν) {f : K} (hf : f ∈ R) : fractionValue R ν f = ν f := by
  have := fractionValue_div h hf R.one_mem (by rw [h.one]; exact one_ne_zero)
  rwa [div_one, h.one, div_one] at this

theorem fractionValue_one (h : IsBoundedMulSeminorm R ν) : fractionValue R ν 1 = 1 := by rw [fractionValue_of_mem h R.one_mem, h.one]

theorem fractionValue_mul (h : IsBoundedMulSeminorm R ν) {x y : K} (hx : IsFractionWithNonzeroDenom R ν x) (hy : IsFractionWithNonzeroDenom R ν y) : fractionValue R ν (x * y) = fractionValue R ν x * fractionValue R ν y := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := hx
  obtain ⟨a', b', ha', hb', hb0', rfl⟩ := hy
  have hbb : ν (b * b') ≠ 0 := by rw [h.mul _ hb _ hb']; exact mul_ne_zero hb0 hb0'
  rw [div_mul_div_comm, fractionValue_div h (R.mul_mem ha ha') (R.mul_mem hb hb') hbb, fractionValue_div h ha hb hb0, fractionValue_div h ha' hb' hb0',
    h.mul _ ha _ ha', h.mul _ hb _ hb', div_mul_div_comm]

theorem fractionValue_add_le (h : IsBoundedMulSeminorm R ν) {x y : K} (hx : IsFractionWithNonzeroDenom R ν x) (hy : IsFractionWithNonzeroDenom R ν y) :
    fractionValue R ν (x + y) ≤ max (fractionValue R ν x) (fractionValue R ν y) := by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := hx
  obtain ⟨a', b', ha', hb', hb0', rfl⟩ := hy
  have hbb : ν (b * b') ≠ 0 := by rw [h.mul _ hb _ hb']; exact mul_ne_zero hb0 hb0'
  have hpos : 0 < ν b * ν b' := mul_pos (lt_of_le_of_ne (h.nonneg b) (Ne.symm hb0))
    (lt_of_le_of_ne (h.nonneg b') (Ne.symm hb0'))
  rw [div_add_div _ _ (ne_zero_of_map_ne_zero h hb0) (ne_zero_of_map_ne_zero h hb0'),
    fractionValue_div h (R.add_mem (R.mul_mem ha hb') (R.mul_mem hb ha')) (R.mul_mem hb hb') hbb, fractionValue_div h ha hb hb0,
    fractionValue_div h ha' hb' hb0', h.mul _ hb _ hb']
  have key : ν (a * b' + b * a') ≤ max (ν a * ν b') (ν b * ν a') := by
    rw [← h.mul _ ha _ hb', ← h.mul _ hb _ ha']; exact h.add _ (R.mul_mem ha hb') _ (R.mul_mem hb ha')
  rcases le_total (ν a * ν b') (ν b * ν a') with hle | hle
  · calc ν (a * b' + b * a') / (ν b * ν b') ≤ (ν b * ν a') / (ν b * ν b') :=
          div_le_div_of_nonneg_right (key.trans (max_eq_right hle).le) hpos.le
      _ = ν a' / ν b' := by field_simp
      _ ≤ _ := le_max_right _ _
  · calc ν (a * b' + b * a') / (ν b * ν b') ≤ (ν a * ν b') / (ν b * ν b') :=
          div_le_div_of_nonneg_right (key.trans (max_eq_left hle).le) hpos.le
      _ = ν a / ν b := by field_simp
      _ ≤ _ := le_max_left _ _

theorem fractionValue_algebraMap (h : IsBoundedMulSeminorm R ν) (ht : ((∀ c : k, algebraMap k K c ∈ R → ν (algebraMap k K c) = ((vk c : NNReal) : ℝ)) ∨
      ∀ c : k, c ≠ 0 → algebraMap k K c ∈ R → ν (algebraMap k K c) = 1)) :
    (∀ c : k, fractionValue R ν (algebraMap k K c) = ((vk c : NNReal) : ℝ)) ∨ ∀ c : k, c ≠ 0 → fractionValue R ν (algebraMap k K c) = 1 := by
  have hm : ∀ c : k, vk c ≤ 1 → algebraMap k K c ∈ R := fun c hc => R.algebraMap_mem (⟨c, hc⟩ : vk.integer)
  have hinv : ∀ c : k, algebraMap k K c = 1 / algebraMap k K c⁻¹ := fun c => by rw [map_inv₀, one_div, inv_inv]
  have hle : ∀ c : k, 1 ≤ vk c → vk c⁻¹ ≤ 1 := fun c h1 => by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
  rcases ht with ht | ht
  · left; intro c
    rcases le_total (vk c) 1 with hc | hc
    · rw [fractionValue_of_mem h (hm c hc), ht c (hm c hc)]
    · have c0 : c ≠ 0 := by rintro rfl; simp at hc
      have hv0 : vk c ≠ 0 := (Valuation.ne_zero_iff vk).2 c0
      have hi := hm c⁻¹ (hle c hc)
      have e : ν (algebraMap k K c⁻¹) = (((vk c : NNReal) : ℝ))⁻¹ := by rw [ht _ hi, map_inv₀, NNReal.coe_inv]
      have e0 : ν (algebraMap k K c⁻¹) ≠ 0 := by rw [e]; exact inv_ne_zero (NNReal.coe_ne_zero.2 hv0)
      rw [hinv c, fractionValue_div h R.one_mem hi e0, h.one, e, one_div, inv_inv]
  · right; intro c c0
    rcases le_total (vk c) 1 with hc | hc
    · rw [fractionValue_of_mem h (hm c hc), ht c c0 (hm c hc)]
    · have hi := hm c⁻¹ (hle c hc)
      have e := ht c⁻¹ (inv_ne_zero c0) hi
      rw [hinv c, fractionValue_div h R.one_mem hi (by rw [e]; exact one_ne_zero), h.one, e, div_one]

noncomputable def pointOfSeminorm (h : IsBoundedMulSeminorm R ν) (ht : ((∀ c : k, algebraMap k K c ∈ R → ν (algebraMap k K c) = ((vk c : NNReal) : ℝ)) ∨
      ∀ c : k, c ≠ 0 → algebraMap k K c ∈ R → ν (algebraMap k K c) = 1)) : SeminormPoint vk K where
  R := localizationAt R (zeroLocusIdeal h)
  v := fractionValue R ν
  junk x hx := by unfold fractionValue; rw [dif_neg (fun hF => hx ((mem_localizationAt_zeroLocusIdeal_iff h).2 hF))]
  nonneg x := by
    unfold fractionValue; split_ifs
    · exact div_nonneg (h.nonneg _) (h.nonneg _)
    · exact le_refl _
  one := fractionValue_one h
  mul x hx y hy := fractionValue_mul h ((mem_localizationAt_zeroLocusIdeal_iff h).1 hx) ((mem_localizationAt_zeroLocusIdeal_iff h).1 hy)
  add x hx y hy := fractionValue_add_le h ((mem_localizationAt_zeroLocusIdeal_iff h).1 hx) ((mem_localizationAt_zeroLocusIdeal_iff h).1 hy)
  triv := fractionValue_algebraMap h ht
  supp x hx := by
    obtain ⟨a, b, ha, hb, hb0, rfl⟩ := (mem_localizationAt_zeroLocusIdeal_iff h).1 hx
    rw [fractionValue_div h ha hb hb0, div_eq_zero_iff, or_iff_left hb0]
    constructor
    · rintro hna ⟨-, hx0, hxi⟩
      have e := fractionValue_mul h ((mem_localizationAt_zeroLocusIdeal_iff h).1 hx) ((mem_localizationAt_zeroLocusIdeal_iff h).1 hxi)
      rw [mul_inv_cancel₀ hx0, fractionValue_one h, fractionValue_div h ha hb hb0, hna, zero_div, zero_mul] at e
      exact one_ne_zero e
    · intro hn; by_contra hna; apply hn
      refine ⟨hx, div_ne_zero (ne_zero_of_map_ne_zero h hna) (ne_zero_of_map_ne_zero h hb0), ?_⟩
      rw [inv_div]; exact (mem_localizationAt_zeroLocusIdeal_iff h).2 ⟨b, a, hb, ha, hna, rfl⟩

theorem pointOfSeminorm_hasCenter (h : IsBoundedMulSeminorm R ν) (ht : ((∀ c : k, algebraMap k K c ∈ R → ν (algebraMap k K c) = ((vk c : NNReal) : ℝ)) ∨
      ∀ c : k, c ≠ 0 → algebraMap k K c ∈ R → ν (algebraMap k K c) = 1)) : (pointOfSeminorm h ht).HasCenter (localizationAt R (ltOneIdeal h)) := by
  have sub : ∀ {x}, x ∈ localizationAt R (ltOneIdeal h) → ∃ a b, a ∈ R ∧ b ∈ R ∧ ν b = 1 ∧ x = a / b := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff (ltOneIdeal_isPrime h)).1 hx
    have : ¬ ν b < 1 := hb
    exact ⟨a, b, a.2, b.2, le_antisymm (h.le_one _ b.2) (not_lt.1 this), rfl⟩
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · obtain ⟨a, b, ha, hb, hb1, rfl⟩ := sub hx
    exact (mem_localizationAt_zeroLocusIdeal_iff h).2 ⟨a, b, ha, hb, by rw [hb1]; exact one_ne_zero, rfl⟩
  · obtain ⟨a, b, ha, hb, hb1, rfl⟩ := sub hf
    have hb0 : ν b ≠ 0 := by rw [hb1]; exact one_ne_zero
    show fractionValue R ν (a / b) ≤ 1 ∧ (fractionValue R ν (a / b) < 1 ↔ ¬IsUnitIn (localizationAt R (ltOneIdeal h)) (a / b))
    rw [fractionValue_div h ha hb hb0, hb1, div_one]
    refine ⟨h.le_one _ ha, ⟨fun hlt hu => ?_, fun hn => ?_⟩⟩
    · obtain ⟨-, hx0, hxi⟩ := hu
      obtain ⟨a', b', ha', hb', hb1', he⟩ := sub hxi
      have hb0' : ν b' ≠ 0 := by rw [hb1']; exact one_ne_zero
      have e := fractionValue_mul h ⟨a, b, ha, hb, hb0, rfl⟩ ⟨a', b', ha', hb', hb0', he⟩
      rw [mul_inv_cancel₀ hx0, fractionValue_one h, fractionValue_div h ha hb hb0, he, fractionValue_div h ha' hb' hb0', hb1, hb1', div_one,
        div_one] at e
      nlinarith [h.nonneg a, h.le_one _ ha']
    · by_contra hge; apply hn
      have hna : ν a ≠ 0 := by intro e; rw [e] at hge; exact hge zero_lt_one
      refine ⟨hf, div_ne_zero (ne_zero_of_map_ne_zero h hna) (ne_zero_of_map_ne_zero h hb0), ?_⟩
      rw [inv_div]
      exact (mem_localizationAt_iff (ltOneIdeal_isPrime h)).2 ⟨⟨b, hb⟩, ⟨a, ha⟩, hge, rfl⟩

theorem exists_seminormPoint_extending_with_center : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {ν : K → ℝ}, IsBoundedMulSeminorm R ν →
    ((∀ c : k, algebraMap k K c ∈ R → ν (algebraMap k K c) = ((vk c : NNReal) : ℝ)) ∨
      ∀ c : k, c ≠ 0 → algebraMap k K c ∈ R → ν (algebraMap k K c) = 1) →
    ∃ η : SeminormPoint vk K, η.R ∈ spec R ∧ (∀ f ∈ R, η.v f = ν f) ∧ ∃ ξ ∈ spec R, η.HasCenter ξ ∧ ∀ f ∈ R, IsUnitIn ξ f ↔ ν f = 1 := by
  intro K _ _ R ν h ht
  have hc : (pointOfSeminorm h ht).HasCenter (localizationAt R (ltOneIdeal h)) := pointOfSeminorm_hasCenter h ht
  refine ⟨pointOfSeminorm h ht, ⟨zeroLocusIdeal h, zeroLocusIdeal_isPrime h, rfl⟩, fun f hf => fractionValue_of_mem h hf, localizationAt R (ltOneIdeal h), ⟨ltOneIdeal h, ltOneIdeal_isPrime h, rfl⟩,
    hc, fun f hf => ?_⟩
  rw [isUnitIn_iff_of_hasCenter hc (le_localizationAt R _ hf)]
  show fractionValue R ν f = 1 ↔ ν f = 1
  rw [fractionValue_of_mem h hf]
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints
