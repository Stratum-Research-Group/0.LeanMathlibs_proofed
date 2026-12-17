import Desingularization.LogResolution.PurelyInseparableApproximation.ContractingApproximation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E}

def MemTateAlgebra (K' : Subfield E) (w : Fin m → E) (y : E) : Prop := ∃ ρ, Desingularization.LogResolution.DeckTransformations.MemTateAlgebra K' w ρ y

variable (hw : ∀ i, ‖w i‖ ≤ 1)
include hw

lemma memTateAlgebra_add {y y' : E} (h : MemTateAlgebra K' w y) (h' : MemTateAlgebra K' w y') : MemTateAlgebra K' w (y + y') := by
  obtain ⟨ρ, h⟩ := h
  obtain ⟨ρ', h'⟩ := h'
  exact ⟨_, memTateAlgebra_add_max hw h h'⟩

lemma memTateAlgebra_mul {y y' : E} (h : MemTateAlgebra K' w y) (h' : MemTateAlgebra K' w y') : MemTateAlgebra K' w (y * y') := by
  obtain ⟨ρ, h⟩ := h
  obtain ⟨ρ', h'⟩ := h'
  exact ⟨_, memTateAlgebra_mul_radius hw h h'⟩

lemma memTateAlgebra_neg {y : E} (h : MemTateAlgebra K' w y) : MemTateAlgebra K' w (-y) := by
  obtain ⟨ρ, h⟩ := h
  exact ⟨_, memTateAlgebra_neg_radius hw h⟩

lemma memTateAlgebra_sub {y y' : E} (h : MemTateAlgebra K' w y) (h' : MemTateAlgebra K' w y') : MemTateAlgebra K' w (y - y') := by
  rw [sub_eq_add_neg]
  exact memTateAlgebra_add hw h (memTateAlgebra_neg hw h')

omit hw in
lemma memTateAlgebra_of_mem {c : E} (hc : c ∈ K') : MemTateAlgebra K' w c := ⟨_, memTateAlgebra_norm_of_mem hc⟩

omit hw in
lemma memTateAlgebra_zero : MemTateAlgebra K' w 0 := memTateAlgebra_of_mem K'.zero_mem

omit hw in
lemma memTateAlgebra_one : MemTateAlgebra K' w 1 := memTateAlgebra_of_mem K'.one_mem

lemma memTateAlgebra_sum {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, MemTateAlgebra K' w (f i)) :
    MemTateAlgebra K' w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (memTateAlgebra_zero : MemTateAlgebra K' w 0)
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact memTateAlgebra_add hw (h b (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def tateSubring : Subring E where
  carrier := {y | MemTateAlgebra K' w y}
  mul_mem' := fun h h' => memTateAlgebra_mul hw h h'
  one_mem' := memTateAlgebra_one
  add_mem' := fun h h' => memTateAlgebra_add hw h h'
  zero_mem' := memTateAlgebra_zero
  neg_mem' := fun h => memTateAlgebra_neg hw h

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E} {s : ℕ} (b : Fin s → E) (y : E)

def MemTateModule (K' : Subfield E) (w : Fin m → E) (x : E) : Prop :=
  ∃ (cb : Fin s → E) (c0 : E), (∀ k, MemTateAlgebra K' w (cb k)) ∧ MemTateAlgebra K' w c0 ∧ x = ∑ k, cb k * b k + c0 * y

variable (hw : ∀ i, ‖w i‖ ≤ 1)
include hw

lemma memTateModule_add {x x' : E} (h : MemTateModule b y K' w x) (h' : MemTateModule b y K' w x') : MemTateModule b y K' w (x + x') := by
  obtain ⟨cb, c0, hcb, hc0, rfl⟩ := h
  obtain ⟨cb', c0', hcb', hc0', rfl⟩ := h'
  refine ⟨cb + cb', c0 + c0', fun k => memTateAlgebra_add hw (hcb k) (hcb' k), memTateAlgebra_add hw hc0 hc0', ?_⟩
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma memTateModule_mul_left {a x : E} (ha : MemTateAlgebra K' w a) (h : MemTateModule b y K' w x) : MemTateModule b y K' w (a * x) := by
  obtain ⟨cb, c0, hcb, hc0, rfl⟩ := h
  refine ⟨fun k => a * cb k, a * c0, fun k => memTateAlgebra_mul hw ha (hcb k), memTateAlgebra_mul hw ha hc0, ?_⟩
  rw [mul_add, Finset.mul_sum]
  simp only [mul_assoc]

omit hw in
lemma memTateModule_zero : MemTateModule b y K' w 0 :=
  ⟨0, 0, fun _ => memTateAlgebra_zero, memTateAlgebra_zero, by simp⟩

lemma memTateModule_sum {ι : Type*} (t : Finset ι) (f : ι → E) (h : ∀ i ∈ t, MemTateModule b y K' w (f i)) :
    MemTateModule b y K' w (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using memTateModule_zero b y (K' := K') (w := w)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact memTateModule_add b y hw (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma memTateModule_sub_sum_mul {x : E} (h : MemTateModule b y K' w x) (β : Fin s → E) (hβ : ∀ i, MemTateAlgebra K' w (β i)) :
    MemTateModule b y K' w (x - ∑ i, β i * b i) := by
  obtain ⟨cb, c0, hcb, hc0, rfl⟩ := h
  refine ⟨fun k => cb k - β k, c0, fun k => memTateAlgebra_sub hw (hcb k) (hβ k), hc0, ?_⟩
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

omit hw in
lemma memTateModule_self : MemTateModule b y K' w y := ⟨0, 1, fun _ => memTateAlgebra_zero, memTateAlgebra_one, by simp⟩

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E} {s : ℕ} {b : Fin s → E} {A : Subring E}

lemma exists_approx_of_reduction (hw : ∀ i, ‖w i‖ ≤ 1) (hfull : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    (hKA : K'.toSubring ≤ A)
    (hred : ∀ y ∈ A, ‖y‖ ≤ 1 → ∃ c : Fin s → E, (∀ i, Desingularization.LogResolution.DeckTransformations.MemTateAlgebra K' w 1 (c i)) ∧ ‖y - ∑ i, c i * b i‖ < 1)
    {x : E} (hx : x ∈ A) : ∃ (β : Fin s → E) (ρ : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ i, Desingularization.LogResolution.DeckTransformations.MemTateAlgebra K' w ‖x‖ (β i)) ∧ ‖x - ∑ i, β i * b i‖ ≤ ρ * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, 0, le_rfl, one_pos, fun i => by simpa using memTateAlgebra_zero_of_nonneg le_rfl, by simp⟩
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
  · have := memTateAlgebra_const_mul hw (K'.inv_mem hlK) (hc i)
    rwa [mul_one, hli] at this
  · have : x - ∑ i, l⁻¹ * c i * b i = l⁻¹ * (l * x - ∑ i, c i * b i) := by
      rw [mul_sub, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hl0, one_mul]
      simp only [mul_assoc]
    rw [this, norm_mul, hli, mul_comm]

end

end Desingularization.LogResolution.DeckTransformations.TateSubring
