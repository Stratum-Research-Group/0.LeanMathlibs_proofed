import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.ValuationsOnLines.TranscendentalResidue
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.LineBlowup
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AffineLine

variable {E K : Type u} [Field E] [Field K] [Algebra E K] {vE : Valuation E ℝ≥0} {v : Valuation K ℝ≥0}

variable (vE) in
noncomputable abbrev semistableModelOfDvr (u : K) (c c' : E) : Subalgebra vE.integer K :=
  Algebra.adjoin vE.integer {u / algebraMap E K c, algebraMap E K c' / u}

variable (vE) in
def semistableReductionModel (ρ : ℝ≥0) (c c' : E) : Prop := vE c' < ρ ∧ ρ < vE c ∧ c' ≠ 0

theorem semistableReductionModel.ne {ρ : ℝ≥0} {c c' : E} (h : semistableReductionModel vE ρ c c') : c ≠ 0 := by
  rintro rfl
  have := h.2.1
  rw [map_zero] at this
  exact absurd this (not_lt.2 zero_le)

theorem X_mem (u : K) (c c' : E) : u / algebraMap E K c ∈ semistableModelOfDvr vE u c c' :=
  Algebra.subset_adjoin (by simp)

theorem Y_mem (u : K) (c c' : E) : algebraMap E K c' / u ∈ semistableModelOfDvr vE u c c' :=
  Algebra.subset_adjoin (by simp)

theorem mono_of_le {u : K} (hu : u ≠ 0) {c₁ c₁' c₂ c₂' : E} (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0) (h2' : c₂' ≠ 0)
    (h : vE c₂ ≤ vE c₁) (h' : vE c₁' ≤ vE c₂') : semistableModelOfDvr vE u c₁ c₁' ≤ semistableModelOfDvr vE u c₂ c₂' := by
  have k1 : algebraMap E K c₁ ≠ 0 := (map_ne_zero (algebraMap E K)).2 h1
  have k2 : algebraMap E K c₂ ≠ 0 := (map_ne_zero (algebraMap E K)).2 h2
  have k2' : algebraMap E K c₂' ≠ 0 := (map_ne_zero (algebraMap E K)).2 h2'
  apply Algebra.adjoin_le
  intro z hz
  rcases hz with rfl | rfl
  · have e : u / algebraMap E K c₁ = algebraMap E K (c₂ / c₁) * (u / algebraMap E K c₂) := by
      rw [map_div₀]; field_simp
    rw [e]
    exact Subalgebra.mul_mem _
      (C_mem _ (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)) (X_mem u c₂ c₂')
  · have e : algebraMap E K c₁' / u = algebraMap E K (c₁' / c₂') * (algebraMap E K c₂' / u) := by
      rw [map_div₀]; field_simp
    rw [e]
    exact Subalgebra.mul_mem _
      (C_mem _ (by rw [map_div₀]; exact div_le_one_of_le₀ h' zero_le)) (Y_mem u c₂ c₂')

theorem sup {ρ : ℝ≥0} {c₁ c₁' c₂ c₂' : E} (h1 : semistableReductionModel vE ρ c₁ c₁') (h2 : semistableReductionModel vE ρ c₂ c₂') :
    ∃ c c' : E, semistableReductionModel vE ρ c c' ∧ vE c ≤ vE c₁ ∧ vE c ≤ vE c₂ ∧ vE c₁' ≤ vE c' ∧ vE c₂' ≤ vE c' := by
  rcases le_total (vE c₁) (vE c₂) with a | a <;> rcases le_total (vE c₁') (vE c₂') with b | b
  · exact ⟨c₁, c₂', ⟨h2.1, h1.2.1, h2.2.2⟩, le_rfl, a, b, le_rfl⟩
  · exact ⟨c₁, c₁', h1, le_rfl, a, le_rfl, b⟩
  · exact ⟨c₂, c₂', h2, a, le_rfl, b, le_rfl⟩
  · exact ⟨c₂, c₁', ⟨h1.1, h2.2.1, h1.2.2⟩, a, le_rfl, le_rfl, b⟩

theorem mono_of_subset {B B' : Subalgebra vE.integer K} (h : B ≤ B') {y : K} (hy : baseRing v B y) : baseRing v B' y := by
  obtain ⟨e, a, b, he, ha, hb, r⟩ := hy
  exact ⟨e, a, b, he, h ha, h hb, r⟩

variable (v) in
def semistableReductionCondition (B : Subalgebra vE.integer K) (u y : K) : Prop := ∃ m : ℤ, baseRing v B (y * u ^ m)

theorem semistableReductionCondition.mul {B : Subalgebra vE.integer K} {u y y' : K} (hu : u ≠ 0) (h : semistableReductionCondition v B u y)
    (h' : semistableReductionCondition v B u y') : semistableReductionCondition v B u (y * y') := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm'⟩ := h'
  refine ⟨m + m', ?_⟩
  have e : y * y' * u ^ (m + m') = y * u ^ m * (y' * u ^ m') := by rw [zpow_add₀ hu]; ring
  rw [e]; exact hm.map_mul hm'

theorem semistableReductionCondition.inv {B : Subalgebra vE.integer K} {u y : K} (h : semistableReductionCondition v B u y) : semistableReductionCondition v B u y⁻¹ := by
  obtain ⟨m, hm⟩ := h
  refine ⟨-m, ?_⟩
  have e : y⁻¹ * u ^ (-m) = (y * u ^ m)⁻¹ := by rw [zpow_neg, mul_inv]
  rw [e]; exact hm.map_inv

variable (vE v) in
def semistableReductionFiber (u y : K) : Prop := ∃ c c' : E, semistableReductionModel vE (v u) c c' ∧ semistableReductionCondition v (semistableModelOfDvr vE u c c') u y

theorem semistableReductionFiber.mul {u y y' : K} (hu : u ≠ 0) (h : semistableReductionFiber vE v u y) (h' : semistableReductionFiber vE v u y') :
    semistableReductionFiber vE v u (y * y') := by
  obtain ⟨c₁, c₁', f1, m1, r1⟩ := h
  obtain ⟨c₂, c₂', f2, m2, r2⟩ := h'
  obtain ⟨c, c', f, a1, a2, b1, b2⟩ := sup f1 f2
  exact ⟨c, c', f, Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.LineBlowup.semistableReductionCondition.mul hu ⟨m1, mono_of_subset (mono_of_le hu f1.ne f.ne f.2.2 a1 b1) r1⟩
    ⟨m2, mono_of_subset (mono_of_le hu f2.ne f.ne f.2.2 a2 b2) r2⟩⟩

theorem semistableReductionFiber.inv {u y : K} (h : semistableReductionFiber vE v u y) : semistableReductionFiber vE v u y⁻¹ := by
  obtain ⟨c, c', f, r⟩ := h
  exact ⟨c, c', f, r.inv⟩

theorem semistableReductionFiber.const {u : K} {c c' : E} (f : semistableReductionModel vE (v u) c c') {e : E} (he : e ≠ 0) :
    semistableReductionFiber vE v u (algebraMap E K e) :=
  ⟨c, c', f, 0, by rw [zpow_zero, mul_one]; exact baseRing.map_C he⟩

theorem semistableReductionFiber.multiset_prod {u : K} (hu : u ≠ 0) {c c' : E} (f : semistableReductionModel vE (v u) c c') (s : Multiset K)
    (h : ∀ y ∈ s, semistableReductionFiber vE v u y) : semistableReductionFiber vE v u s.prod := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero]
    have := semistableReductionFiber.const (v := v) f (one_ne_zero : (1 : E) ≠ 0)
    rwa [map_one] at this
  | cons y s ih =>
    rw [Multiset.prod_cons]
    exact (h y (Multiset.mem_cons.2 (Or.inl rfl))).mul hu
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.LineBlowup
