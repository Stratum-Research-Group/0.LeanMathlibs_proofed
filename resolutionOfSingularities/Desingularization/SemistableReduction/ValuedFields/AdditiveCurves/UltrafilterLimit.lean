import Mathlib
open Filter Topology
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.MaximalImmediateExtension

noncomputable abbrev uniformNeighborhood : Filter ℕ := ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)

section
variable {L : Type u} [Field L] (w : Valuation L ℝ≥0)

lemma valuation_le_add (x y : L) : (w (x + y) : ℝ) ≤ w x + w y := by
  have h : (w (x + y) : ℝ) ≤ max (w x : ℝ) (w y) := by exact_mod_cast w.map_add x y
  exact h.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

lemma valuation_le_max (x y : L) : (w (x + y) : ℝ) ≤ max (w x : ℝ) (w y) := by
  exact_mod_cast w.map_add x y

lemma abs_sub_valuation_le (x y : L) : |(w x : ℝ) - w y| ≤ w (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · have := valuation_le_add w (x - y) y
    rw [sub_add_cancel] at this
    linarith
  · have := valuation_le_add w (y - x) x
    rw [sub_add_cancel, Valuation.map_sub_swap] at this
    linarith

def bounded : Subring (ℕ → L) where
  carrier := {f | ∃ R : ℝ, ∀ k, (w (f k) : ℝ) ≤ R}
  zero_mem' := ⟨0, fun k => by simp⟩
  one_mem' := ⟨1, fun k => by simp⟩
  add_mem' := by
    rintro f g ⟨R, hR⟩ ⟨S, hS⟩
    exact ⟨max R S, fun k => (valuation_le_max w (f k) (g k)).trans (max_le_max (hR k) (hS k))⟩
  neg_mem' := by
    rintro f ⟨R, hR⟩
    exact ⟨R, fun k => by simpa using hR k⟩
  mul_mem' := by
    rintro f g ⟨R, hR⟩ ⟨S, hS⟩
    refine ⟨R * S, fun k => ?_⟩
    show (w (f k * g k) : ℝ) ≤ R * S
    rw [map_mul, NNReal.coe_mul]
    exact mul_le_mul (hR k) (hS k) (NNReal.coe_nonneg _) ((NNReal.coe_nonneg _).trans (hR k))

def nullIdeal : Ideal (bounded w) where
  carrier := {f | Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) uniformNeighborhood (𝓝 0)}
  zero_mem' := by
    show Tendsto (fun k => (w ((0 : ℕ → L) k) : ℝ)) uniformNeighborhood (𝓝 0)
    simp [tendsto_const_nhds]
  add_mem' := by
    intro f g hf hg
    refine squeeze_zero (fun k => NNReal.coe_nonneg _) (fun k => ?_) (by simpa using hf.add hg)
    exact valuation_le_add w ((f : ℕ → L) k) ((g : ℕ → L) k)
  smul_mem' := by
    rintro ⟨c, R, hR⟩ f hf
    refine squeeze_zero (fun k => NNReal.coe_nonneg _) (fun k => ?_)
      (by simpa using hf.const_mul R)
    show (w (c k * (f : ℕ → L) k) : ℝ) ≤ R * w ((f : ℕ → L) k)
    rw [map_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_right (hR k) (NNReal.coe_nonneg _)

lemma exists_limit (f : bounded w) : ∃ ℓ, Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) uniformNeighborhood (𝓝 ℓ) := by
  obtain ⟨R, hR⟩ := f.2
  obtain ⟨ℓ, -, hℓ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).ultrafilter_le_nhds
    ((hyperfilter ℕ : Ultrafilter ℕ).map (fun k => (w ((f : ℕ → L) k) : ℝ))) (by
      rw [Ultrafilter.coe_map]
      exact tendsto_principal.2 (Eventually.of_forall fun k => ⟨NNReal.coe_nonneg _, hR k⟩))
  exact ⟨ℓ, by rw [Ultrafilter.coe_map] at hℓ; exact hℓ⟩

noncomputable def limit (f : bounded w) : ℝ := limUnder uniformNeighborhood (fun k => (w ((f : ℕ → L) k) : ℝ))

lemma tendsto_limit (f : bounded w) : Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) uniformNeighborhood (𝓝 (limit w f)) :=
  tendsto_nhds_limUnder (exists_limit w f)

lemma limit_eq {f : bounded w} {ℓ : ℝ} (h : Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) uniformNeighborhood (𝓝 ℓ)) :
    limit w f = ℓ := tendsto_nhds_unique (tendsto_limit w f) h

lemma limit_nonneg (f : bounded w) : 0 ≤ limit w f :=
  ge_of_tendsto (tendsto_limit w f) (Eventually.of_forall fun _ => NNReal.coe_nonneg _)

lemma limit_le {f : bounded w} {R : ℝ} (h : ∀ᶠ k in uniformNeighborhood, (w ((f : ℕ → L) k) : ℝ) ≤ R) : limit w f ≤ R :=
  le_of_tendsto (tendsto_limit w f) h

lemma limit_mul (f g : bounded w) : limit w (f * g) = limit w f * limit w g := by
  apply limit_eq
  have := (tendsto_limit w f).mul (tendsto_limit w g)
  refine this.congr fun k => ?_
  show (w ((f : ℕ → L) k) : ℝ) * w ((g : ℕ → L) k) = w ((f : ℕ → L) k * (g : ℕ → L) k)
  rw [map_mul, NNReal.coe_mul]

lemma limit_add_le (f g : bounded w) : limit w (f + g) ≤ max (limit w f) (limit w g) :=
  le_of_tendsto_of_tendsto' (tendsto_limit w (f + g)) ((tendsto_limit w f).max (tendsto_limit w g))
    fun k => valuation_le_max w ((f : ℕ → L) k) ((g : ℕ → L) k)

lemma limit_one : limit w 1 = 1 := by
  apply limit_eq
  show Tendsto (fun k => (w (1 : L) : ℝ)) uniformNeighborhood (𝓝 1)
  simp [tendsto_const_nhds]

lemma mem_nullIdeal_iff (f : bounded w) : f ∈ nullIdeal w ↔ limit w f = 0 := by
  constructor
  · intro h
    exact limit_eq w h
  · intro h
    have := tendsto_limit w f
    rw [h] at this
    exact this

lemma limit_congr {f g : bounded w} (h : f - g ∈ nullIdeal w) : limit w f = limit w g := by
  apply limit_eq
  have h1 : Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ) - w ((g : ℕ → L) k)) uniformNeighborhood (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) h
    rw [Real.norm_eq_abs]
    exact abs_sub_valuation_le w _ _
  simpa using h1.add (tendsto_limit w g)

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.MaximalImmediateExtension
