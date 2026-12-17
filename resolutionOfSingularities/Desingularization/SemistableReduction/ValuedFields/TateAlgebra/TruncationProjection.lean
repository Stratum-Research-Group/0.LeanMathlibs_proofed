import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TateNormSeries
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E}

def term (K' : Subfield E) (w : Fin m → E) (y : E) : Prop := ∃ ρ, MemTateAlgebra K' w ρ y

variable (hw : ∀ i, ‖w i‖ ≤ 1)
include hw

lemma truncation_add {y y' : E} (h : term K' w y) (h' : term K' w y') : term K' w (y + y') := by
  obtain ⟨ρ, h⟩ := h
  obtain ⟨ρ', h'⟩ := h'
  exact ⟨_, tateNorm_add hw h h'⟩

lemma truncation_mul {y y' : E} (h : term K' w y) (h' : term K' w y') : term K' w (y * y') := by
  obtain ⟨ρ, h⟩ := h
  obtain ⟨ρ', h'⟩ := h'
  exact ⟨_, tateNorm_mul hw h h'⟩

lemma truncation_neg {y : E} (h : term K' w y) : term K' w (-y) := by
  obtain ⟨ρ, h⟩ := h
  exact ⟨_, tateNorm_neg hw h⟩

lemma truncation_sub {y y' : E} (h : term K' w y) (h' : term K' w y') : term K' w (y - y') := by
  rw [sub_eq_add_neg]
  exact truncation_add hw h (truncation_neg hw h')

omit hw in
lemma truncation_C {c : E} (hc : c ∈ K') : term K' w c := ⟨_, C_mem_tateAlgebra hc⟩

omit hw in
lemma truncation_zero : term K' w 0 := truncation_C K'.zero_mem

omit hw in
lemma truncation_one : term K' w 1 := truncation_C K'.one_mem

lemma truncation_sum {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, term K' w (f i)) :
    term K' w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (truncation_zero : term K' w 0)
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact truncation_add hw (h b (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def termSubtype : Subring E where
  carrier := {y | term K' w y}
  mul_mem' := fun h h' => truncation_mul hw h h'
  one_mem' := truncation_one
  add_mem' := fun h h' => truncation_add hw h h'
  zero_mem' := truncation_zero
  neg_mem' := fun h => truncation_neg hw h

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E} {s : ℕ} (b : Fin s → E) (y : E)

def map (K' : Subfield E) (w : Fin m → E) (x : E) : Prop :=
  ∃ (cb : Fin s → E) (c0 : E), (∀ k, term K' w (cb k)) ∧ term K' w c0 ∧ x = ∑ k, cb k * b k + c0 * y

variable (hw : ∀ i, ‖w i‖ ≤ 1)
include hw

lemma projection_add {x x' : E} (h : map b y K' w x) (h' : map b y K' w x') : map b y K' w (x + x') := by
  obtain ⟨cb, c0, hcb, hc0, rfl⟩ := h
  obtain ⟨cb', c0', hcb', hc0', rfl⟩ := h'
  refine ⟨cb + cb', c0 + c0', fun k => truncation_add hw (hcb k) (hcb' k), truncation_add hw hc0 hc0', ?_⟩
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma projection_smul {a x : E} (ha : term K' w a) (h : map b y K' w x) : map b y K' w (a * x) := by
  obtain ⟨cb, c0, hcb, hc0, rfl⟩ := h
  refine ⟨fun k => a * cb k, a * c0, fun k => truncation_mul hw ha (hcb k), truncation_mul hw ha hc0, ?_⟩
  rw [mul_add, Finset.mul_sum]
  simp only [mul_assoc]

omit hw in
lemma projection_zero : map b y K' w 0 :=
  ⟨0, 0, fun _ => truncation_zero, truncation_zero, by simp⟩

lemma projection_sum {ι : Type*} (t : Finset ι) (f : ι → E) (h : ∀ i ∈ t, map b y K' w (f i)) :
    map b y K' w (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using projection_zero b y (K' := K') (w := w)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact projection_add b y hw (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma projection_sub_linearCombination {x : E} (h : map b y K' w x) (β : Fin s → E) (hβ : ∀ i, term K' w (β i)) :
    map b y K' w (x - ∑ i, β i * b i) := by
  obtain ⟨cb, c0, hcb, hc0, rfl⟩ := h
  refine ⟨fun k => cb k - β k, c0, fun k => truncation_sub hw (hcb k) (hβ k), hc0, ?_⟩
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

omit hw in
lemma projection_generator : map b y K' w y := ⟨0, 1, fun _ => truncation_zero, truncation_one, by simp⟩

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E} {s : ℕ} {b : Fin s → E} {A : Subring E}

lemma margin_one (hw : ∀ i, ‖w i‖ ≤ 1) (hfull : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    (hKA : K'.toSubring ≤ A)
    (hred : ∀ y ∈ A, ‖y‖ ≤ 1 → ∃ c : Fin s → E, (∀ i, MemTateAlgebra K' w 1 (c i)) ∧ ‖y - ∑ i, c i * b i‖ < 1)
    {x : E} (hx : x ∈ A) : ∃ (β : Fin s → E) (ρ : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ i, MemTateAlgebra K' w ‖x‖ (β i)) ∧ ‖x - ∑ i, β i * b i‖ ≤ ρ * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, 0, le_rfl, one_pos, fun i => by simpa using zero_mem_tateAlgebra le_rfl, by simp⟩
  obtain ⟨l, hlK, hl⟩ := hfull ‖x‖⁻¹ (inv_nonneg.2 (norm_nonneg _))
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hl0 : l ≠ 0 := by
    intro h
    rw [h, norm_zero] at hl
    exact (inv_pos.2 hxn).ne' hl.symm
  have hlxA : l * x ∈ A := A.mul_mem (hKA hlK) hx
  have hlx : ‖l * x‖ = 1 := by rw [norm_mul, hl, inv_mul_cancel₀ hxn.ne']
  obtain ⟨c, hc, hlt⟩ := hred _ hlxA hlx.le
  have hli : ‖l⁻¹‖ = ‖x‖ := by rw [norm_inv, hl, inv_inv]
  refine ⟨fun i => l⁻¹ * c i, ‖l * x - ∑ i, c i * b i‖, norm_nonneg _, hlt, fun i => ?_, ?_⟩
  · have := tateNorm_const_mul hw (K'.inv_mem hlK) (hc i)
    rwa [mul_one, hli] at this
  · have : x - ∑ i, l⁻¹ * c i * b i = l⁻¹ * (l * x - ∑ i, c i * b i) := by
      rw [mul_sub, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hl0, one_mul]
      simp only [mul_assoc]
    rw [this, norm_mul, hli, mul_comm]

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
