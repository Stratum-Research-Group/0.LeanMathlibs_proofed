import LargeCharacteristic.SeriesParameters

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries
open scoped ENNReal NNReal

variable {σ k : Type*} [Fintype σ] [Field k]

def familyMonomial (Y : σ → MvPowerSeries σ k) (b : σ →₀ ℕ) : MvPowerSeries σ k :=
  ∏ s, Y s ^ b s

def exponentWeight (w : σ → ℝ) (b : σ →₀ ℕ) : ℝ :=
  ∑ s, (b s : ℝ) * w s

@[simp]
theorem familyMonomial_zero (Y : σ → MvPowerSeries σ k) : familyMonomial Y 0 = 1 := by
  simp [familyMonomial]

theorem familyMonomial_add (Y : σ → MvPowerSeries σ k) (b b' : σ →₀ ℕ) :
    familyMonomial Y (b + b') = familyMonomial Y b * familyMonomial Y b' := by
  simp [familyMonomial, pow_add, Finset.prod_mul_distrib]

theorem familyMonomial_single (Y : σ → MvPowerSeries σ k) (s : σ) :
    familyMonomial Y (Finsupp.single s 1) = Y s := by
  classical
  simp only [familyMonomial, Finsupp.single_apply]
  rw [Finset.prod_pow_boole]
  simp

@[simp]
theorem exponentWeight_zero (w : σ → ℝ) : exponentWeight w 0 = 0 := by
  simp [exponentWeight]

theorem exponentWeight_add (w : σ → ℝ) (b b' : σ →₀ ℕ) :
    exponentWeight w (b + b') = exponentWeight w b + exponentWeight w b' := by
  simp [exponentWeight, add_mul, Finset.sum_add_distrib]

theorem exponentWeight_single (w : σ → ℝ) (s : σ) :
    exponentWeight w (Finsupp.single s 1) = w s := by
  classical
  simp [exponentWeight, Finsupp.single_apply]

structure Centre (σ k : Type*) [Fintype σ] [Field k] where

  Y : σ → MvPowerSeries σ k

  w : σ → ℝ
  isParameters : IsParameters Y
  nonneg : ∀ s, 0 ≤ w s

namespace Centre

variable (C : Centre σ k)

def standard [Finite σ] (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) : Centre σ k :=
  ⟨X, w, isParameters_X, hw⟩

def ideal (a : ℝ) : Ideal (MvPowerSeries σ k) :=
  Ideal.span {g | ∃ b : σ →₀ ℕ, a ≤ exponentWeight C.w b ∧ familyMonomial C.Y b = g}

theorem familyMonomial_mem_ideal {a : ℝ} {b : σ →₀ ℕ} (h : a ≤ exponentWeight C.w b) :
    familyMonomial C.Y b ∈ C.ideal a :=
  Ideal.subset_span ⟨b, h, rfl⟩

theorem Y_mem_ideal (s : σ) : C.Y s ∈ C.ideal (C.w s) := by
  have h := C.familyMonomial_mem_ideal (b := Finsupp.single s 1)
    (le_of_eq (exponentWeight_single C.w s).symm)
  rwa [familyMonomial_single] at h

theorem ideal_antitone : Antitone C.ideal := fun _ _ h =>
  Ideal.span_mono fun _ ⟨b, hb, hg⟩ => ⟨b, h.trans hb, hg⟩

theorem ideal_of_nonpos {a : ℝ} (ha : a ≤ 0) : C.ideal a = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← familyMonomial_zero C.Y]
  exact C.familyMonomial_mem_ideal (by simpa using ha)

theorem ideal_le_seriesMaximalIdeal {a : ℝ} (ha : 0 < a) :
    C.ideal a ≤ seriesMaximalIdeal σ k := by
  classical
  rw [ideal, Ideal.span_le]
  rintro g ⟨b, hb, rfl⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
    linarith
  obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
    by_contra h
    push Not at h
    exact hb0 (Finsupp.ext h)
  unfold familyMonomial
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  exact Ideal.mul_mem_right _ _
    (Ideal.pow_mem_of_mem _ (C.isParameters.mem_maximalIdeal s) _ (Nat.pos_of_ne_zero hs))

theorem ideal_mul_le (a b : ℝ) : C.ideal a * C.ideal b ≤ C.ideal (a + b) := by
  rw [ideal, ideal, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, ⟨b₁, h₁, rfl⟩, _, ⟨b₂, h₂, rfl⟩, rfl⟩
  show familyMonomial C.Y b₁ * familyMonomial C.Y b₂ ∈ _
  rw [← familyMonomial_add]
  exact C.familyMonomial_mem_ideal (by rw [exponentWeight_add]; linarith)

def value (g : MvPowerSeries σ k) : ℝ≥0∞ :=
  ⨆ (a : ℝ≥0) (_ : g ∈ C.ideal a), (a : ℝ≥0∞)

theorem le_value {g : MvPowerSeries σ k} {a : ℝ≥0} (h : g ∈ C.ideal a) :
    (a : ℝ≥0∞) ≤ C.value g :=
  le_iSup₂ (f := fun (a : ℝ≥0) (_ : g ∈ C.ideal a) => (a : ℝ≥0∞)) a h

@[simp]
theorem value_zero : C.value 0 = ⊤ :=
  ENNReal.eq_top_of_forall_nnreal_le fun _ => C.le_value (Ideal.zero_mem _)

@[simp]
theorem value_one : C.value 1 = 0 := by
  refine le_antisymm (iSup₂_le fun a ha => ?_) bot_le
  rcases eq_zero_or_pos a with rfl | hpos
  · simp
  · exact absurd (C.ideal_le_seriesMaximalIdeal (by exact_mod_cast hpos) ha)
      one_notMem_seriesMaximalIdeal

theorem value_Y_ge (s : σ) : ENNReal.ofReal (C.w s) ≤ C.value (C.Y s) := by
  have h := C.le_value (a := ⟨C.w s, C.nonneg s⟩) (C.Y_mem_ideal s)
  rwa [ENNReal.ofReal_eq_coe_nnreal (C.nonneg s)]

theorem min_value_le_value_add (g h : MvPowerSeries σ k) :
    min (C.value g) (C.value h) ≤ C.value (g + h) := by
  refine le_of_forall_lt fun x hx => ?_
  obtain ⟨a, ha, hxa⟩ : ∃ a : ℝ≥0, g ∈ C.ideal a ∧ x < a := by
    simpa [value, lt_iSup_iff] using lt_of_lt_of_le hx (min_le_left _ _)
  obtain ⟨b, hb, hxb⟩ : ∃ b : ℝ≥0, h ∈ C.ideal b ∧ x < b := by
    simpa [value, lt_iSup_iff] using lt_of_lt_of_le hx (min_le_right _ _)
  have hg : g ∈ C.ideal (min a b : ℝ≥0) :=
    C.ideal_antitone (by exact_mod_cast min_le_left a b) ha
  have hh : h ∈ C.ideal (min a b : ℝ≥0) :=
    C.ideal_antitone (by exact_mod_cast min_le_right a b) hb
  refine lt_of_lt_of_le ?_ (C.le_value (Ideal.add_mem _ hg hh))
  rw [ENNReal.coe_min]
  exact lt_min hxa hxb

def Equiv (C C' : Centre σ k) : Prop :=
  ∀ a : ℝ, C.ideal a = C'.ideal a

theorem Equiv.refl : C.Equiv C := fun _ => rfl

theorem Equiv.symm {C C' : Centre σ k} (h : C.Equiv C') : C'.Equiv C := fun a => (h a).symm

theorem Equiv.trans {C C' C'' : Centre σ k} (h : C.Equiv C') (h' : C'.Equiv C'') :
    C.Equiv C'' := fun a => (h a).trans (h' a)

instance setoid : Setoid (Centre σ k) :=
  ⟨Equiv, ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩⟩

theorem Equiv.value_eq {C C' : Centre σ k} (h : C.Equiv C') (g : MvPowerSeries σ k) :
    C.value g = C'.value g := by
  simp only [value, h _]

def plusIndices : Set σ :=
  {s | 0 < C.w s}

def plusIdeal : Ideal (MvPowerSeries σ k) :=
  Ideal.span (C.Y '' C.plusIndices)

theorem plusIdeal_le_seriesMaximalIdeal : C.plusIdeal ≤ seriesMaximalIdeal σ k := by
  rw [plusIdeal, Ideal.span_le]
  rintro _ ⟨s, -, rfl⟩
  exact C.isParameters.mem_maximalIdeal s

theorem standard_X_mem_ideal [Finite σ] (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (s : σ) :
    (X s : MvPowerSeries σ k) ∈ (standard w hw).ideal (w s) :=
  (standard (k := k) w hw).Y_mem_ideal s

end Centre

end LargeCharacteristic

end
