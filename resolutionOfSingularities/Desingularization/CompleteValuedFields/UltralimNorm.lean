import Mathlib

open Filter Topology
open scoped NNReal

universe u

namespace Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

noncomputable abbrev hyperfilterNat : Filter ℕ := ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)

section
variable {L : Type u} [Field L] (w : Valuation L ℝ≥0)

lemma apply_add_le_add (x y : L) : (w (x + y) : ℝ) ≤ w x + w y := by
  have h : (w (x + y) : ℝ) ≤ max (w x : ℝ) (w y) := by exact_mod_cast w.map_add x y
  exact h.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

lemma apply_add_le_max (x y : L) : (w (x + y) : ℝ) ≤ max (w x : ℝ) (w y) := by
  exact_mod_cast w.map_add x y

lemma abs_sub_le_apply_sub (x y : L) : |(w x : ℝ) - w y| ≤ w (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · have := apply_add_le_add w (x - y) y
    rw [sub_add_cancel] at this
    linarith
  · have := apply_add_le_add w (y - x) x
    rw [sub_add_cancel, Valuation.map_sub_swap] at this
    linarith

def boundedSequences : Subring (ℕ → L) where
  carrier := {f | ∃ R : ℝ, ∀ k, (w (f k) : ℝ) ≤ R}
  zero_mem' := ⟨0, fun k => by simp⟩
  one_mem' := ⟨1, fun k => by simp⟩
  add_mem' := by
    rintro f g ⟨R, hR⟩ ⟨S, hS⟩
    exact ⟨max R S, fun k => (apply_add_le_max w (f k) (g k)).trans (max_le_max (hR k) (hS k))⟩
  neg_mem' := by
    rintro f ⟨R, hR⟩
    exact ⟨R, fun k => by simpa using hR k⟩
  mul_mem' := by
    rintro f g ⟨R, hR⟩ ⟨S, hS⟩
    refine ⟨R * S, fun k => ?_⟩
    show (w (f k * g k) : ℝ) ≤ R * S
    rw [map_mul, NNReal.coe_mul]
    exact mul_le_mul (hR k) (hS k) (NNReal.coe_nonneg _) ((NNReal.coe_nonneg _).trans (hR k))

def nullIdeal : Ideal (boundedSequences w) where
  carrier := {f | Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) hyperfilterNat (𝓝 0)}
  zero_mem' := by
    show Tendsto (fun k => (w ((0 : ℕ → L) k) : ℝ)) hyperfilterNat (𝓝 0)
    simp [tendsto_const_nhds]
  add_mem' := by
    intro f g hf hg
    refine squeeze_zero (fun k => NNReal.coe_nonneg _) (fun k => ?_) (by simpa using hf.add hg)
    exact apply_add_le_add w ((f : ℕ → L) k) ((g : ℕ → L) k)
  smul_mem' := by
    rintro ⟨c, R, hR⟩ f hf
    refine squeeze_zero (fun k => NNReal.coe_nonneg _) (fun k => ?_)
      (by simpa using hf.const_mul R)
    show (w (c k * (f : ℕ → L) k) : ℝ) ≤ R * w ((f : ℕ → L) k)
    rw [map_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_right (hR k) (NNReal.coe_nonneg _)

lemma exists_tendsto_hyperfilterNat (f : boundedSequences w) : ∃ ℓ, Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) hyperfilterNat (𝓝 ℓ) := by
  obtain ⟨R, hR⟩ := f.2
  obtain ⟨ℓ, -, hℓ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).ultrafilter_le_nhds
    ((hyperfilter ℕ : Ultrafilter ℕ).map (fun k => (w ((f : ℕ → L) k) : ℝ))) (by
      rw [Ultrafilter.coe_map]
      exact tendsto_principal.2 (Eventually.of_forall fun k => ⟨NNReal.coe_nonneg _, hR k⟩))
  exact ⟨ℓ, by rw [Ultrafilter.coe_map] at hℓ; exact hℓ⟩

noncomputable def ultralimNorm (f : boundedSequences w) : ℝ := limUnder hyperfilterNat (fun k => (w ((f : ℕ → L) k) : ℝ))

lemma tendsto_ultralimNorm (f : boundedSequences w) : Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) hyperfilterNat (𝓝 (ultralimNorm w f)) :=
  tendsto_nhds_limUnder (exists_tendsto_hyperfilterNat w f)

lemma ultralimNorm_eq_of_tendsto {f : boundedSequences w} {ℓ : ℝ} (h : Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) hyperfilterNat (𝓝 ℓ)) :
    ultralimNorm w f = ℓ := tendsto_nhds_unique (tendsto_ultralimNorm w f) h

lemma ultralimNorm_nonneg (f : boundedSequences w) : 0 ≤ ultralimNorm w f :=
  ge_of_tendsto (tendsto_ultralimNorm w f) (Eventually.of_forall fun _ => NNReal.coe_nonneg _)

lemma ultralimNorm_le_of_eventually_le {f : boundedSequences w} {R : ℝ} (h : ∀ᶠ k in hyperfilterNat, (w ((f : ℕ → L) k) : ℝ) ≤ R) : ultralimNorm w f ≤ R :=
  le_of_tendsto (tendsto_ultralimNorm w f) h

lemma ultralimNorm_mul (f g : boundedSequences w) : ultralimNorm w (f * g) = ultralimNorm w f * ultralimNorm w g := by
  apply ultralimNorm_eq_of_tendsto
  have := (tendsto_ultralimNorm w f).mul (tendsto_ultralimNorm w g)
  refine this.congr fun k => ?_
  show (w ((f : ℕ → L) k) : ℝ) * w ((g : ℕ → L) k) = w ((f : ℕ → L) k * (g : ℕ → L) k)
  rw [map_mul, NNReal.coe_mul]

lemma ultralimNorm_add_le_max (f g : boundedSequences w) : ultralimNorm w (f + g) ≤ max (ultralimNorm w f) (ultralimNorm w g) :=
  le_of_tendsto_of_tendsto' (tendsto_ultralimNorm w (f + g)) ((tendsto_ultralimNorm w f).max (tendsto_ultralimNorm w g))
    fun k => apply_add_le_max w ((f : ℕ → L) k) ((g : ℕ → L) k)

lemma ultralimNorm_one : ultralimNorm w 1 = 1 := by
  apply ultralimNorm_eq_of_tendsto
  show Tendsto (fun k => (w (1 : L) : ℝ)) hyperfilterNat (𝓝 1)
  simp [tendsto_const_nhds]

lemma mem_nullIdeal_iff_ultralimNorm_eq_zero (f : boundedSequences w) : f ∈ nullIdeal w ↔ ultralimNorm w f = 0 := by
  constructor
  · intro h
    exact ultralimNorm_eq_of_tendsto w h
  · intro h
    have := tendsto_ultralimNorm w f
    rw [h] at this
    exact this

lemma ultralimNorm_eq_of_sub_mem_nullIdeal {f g : boundedSequences w} (h : f - g ∈ nullIdeal w) : ultralimNorm w f = ultralimNorm w g := by
  apply ultralimNorm_eq_of_tendsto
  have h1 : Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ) - w ((g : ℕ → L) k)) hyperfilterNat (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) h
    rw [Real.norm_eq_abs]
    exact abs_sub_le_apply_sub w _ _
  simpa using h1.add (tendsto_ultralimNorm w g)

end

end Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension
