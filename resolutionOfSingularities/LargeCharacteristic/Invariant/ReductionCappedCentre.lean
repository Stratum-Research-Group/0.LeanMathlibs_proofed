import LargeCharacteristic.GaugeFacts
import LargeCharacteristic.LimitLemma.TheoremL
import LargeCharacteristic.LimitLemma.GenericChange

noncomputable section

namespace LargeCharacteristic

def reductionCapped_truncGauge {N n : ℕ} (g : Gauge N) (h : n ≤ N) : Gauge n where
  c j := g.c (Fin.castLE h j)
  strictAnti := fun a b hab => g.strictAnti (show Fin.castLE h a < Fin.castLE h b from hab)
  pos _ := g.pos _
  linearIndependent := g.linearIndependent.comp _ (Fin.castLE_injective h)

private theorem reductionCapped_exists_sorting {n : ℕ} (w : Fin n → ℝ) :
    ∃ e : Fin n ↪ Fin n, ∀ s t, e s < e t → w t ≤ w s := by
  classical
  let f : Fin n → ℝᵒᵈ := fun i => OrderDual.toDual (w i)
  have hmono := Tuple.monotone_sort f
  refine ⟨(Tuple.sort f).symm.toEmbedding, fun s t hst => ?_⟩
  have hft := hmono hst.le
  simp only [Function.comp_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply, f,
    OrderDual.toDual_le_toDual] at hft
  exact hft

theorem reductionCapped_psi_trunc {N n : ℕ} (g : Gauge N) (h : n ≤ N) {w : Fin n → ℝ}
    (hw : ∀ s, 0 ≤ w s) : (reductionCapped_truncGauge g h).psi w = g.psi w := by
  obtain ⟨e, he⟩ := reductionCapped_exists_sorting w
  let e' : Fin n ↪ Fin N := e.trans (Fin.castLEEmb h)
  have h1 := (reductionCapped_truncGauge g h).psi_eq_sum_of_antitone hw e he
    (fun s => by simp)
  have h2 := g.psi_eq_sum_of_antitone hw e' (fun s t hst => he s t hst)
    (fun s => by simp [e'])
  rw [h1, h2]
  rfl

open LimitLemma

variable {p m N : ℕ} [Fact p.Prime]

theorem reductionCapped_exists [NeZero N] (g : Gauge N) (hg : g.Good p) (hmN : m + 1 ≤ N)
    (S : Setting p (m + 1)) (hw : ∀ s, 0 < S.centre.w s) (hw1 : ∀ s, S.centre.w s ≤ 1) :
    ∃ V : Centre (Fin (m + 1)) S.k, S.Dominates V ∧ (∀ s, 0 < V.w s ∧ V.w s ≤ 1) ∧
      0 ≤ S.defect V.Y ∧
      (∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
        V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y) ∧
      g.psi V.w ≤ g.psi S.centre.w - gaugeKappa (m + 1) * g.c ⟨m, by omega⟩ * S.defect V.Y := by
  let g' := reductionCapped_truncGauge g hmN
  have hG' : ConditionG (m + 1) g'.c p := g.conditionG_castLE hmN p hg.1
  obtain ⟨V₀, hdom₀, hmax₀, hpsi₀⟩ := limitLemma g' S hG' hw
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable V₀.Y).1 V₀.isParameters
  set Δ := S.defect V₀.Y
  have hΔ : 0 ≤ Δ := (Setting.genericChange_ubar_le_fine S hw V₀ φ hφ 0 0 0).2
  let r : Fin (m + 1) → ℝ := fun i => (S.ubar (V₀.Y i)).toReal + 2 * Δ
  have hr : ∀ i, 0 ≤ r i := fun i => by positivity
  let V₁ : Centre (Fin (m + 1)) S.k :=
    ⟨V₀.Y, fun i => min (V₀.w i) (r i), V₀.isParameters, fun i => le_min (V₀.nonneg i) (hr i)⟩
  have hdom₁ : S.Dominates V₁ := Setting.genericChange_dominates_cap S hdom₀ φ hφ r hr
    (fun i h s => (Setting.genericChange_ubar_le_fine S hw V₀ φ hφ i h s).1) V₁ rfl rfl
  have hR : S.maxWeight ≤ 1 := ciSup_le hw1
  have hpos := Setting.Dominates.pos S hw hdom₁
  refine ⟨V₁, hdom₁, fun s => ⟨hpos s, ((min_le_left _ _).trans (hmax₀ s)).trans hR⟩, hΔ,
    fun s => ⟨ENNReal.toReal_le_of_le_ofReal (V₁.nonneg s) (Setting.genericChange_ubar_le_weight S hdom₁ s),
      min_le_right _ _⟩, ?_⟩
  have h1 : g.psi V₁.w ≤ g.psi V₀.w := genericChange_psi_mono g fun i => min_le_left _ _
  have h2 := reductionCapped_psi_trunc g hmN V₀.nonneg
  have h3 := reductionCapped_psi_trunc g hmN S.centre.nonneg
  have h4 : g.psi V₀.w ≤ g.psi S.centre.w - gaugeKappa (m + 1) * g.c ⟨m, by omega⟩ * Δ := by
    rw [← h2, ← h3]
    exact hpsi₀
  exact h1.trans h4

end LargeCharacteristic

end
