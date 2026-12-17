import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace RelativelyClose

lemma v_eq_one_of_isUnit (V : PerfectCompleteValuation p O) {u : O} (hu : IsUnit u) : V.v u = 1 := by
  obtain ⟨u, rfl⟩ := hu
  have h1 : V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have ha := V.le_one (u : O)
  have hb := V.le_one ((u⁻¹ : Oˣ) : O)
  refine le_antisymm ha ?_
  calc (1 : ℝ≥0) = V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) := h1.symm
    _ ≤ V.v (u : O) := mul_le_of_le_one_right' hb

lemma span_pair_unit_mul {a b u : WittVector p O} (hu : IsUnit u) :
    Ideal.span ({u * a, b} : Set (WittVector p O)) = Ideal.span ({a, b} : Set (WittVector p O)) := by
  obtain ⟨u, rfl⟩ := hu
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)), Ideal.subset_span (by simp)⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, Ideal.subset_span (by simp)⟩
    have : a = ((u⁻¹ : (WittVector p O)ˣ) : WittVector p O) * ((u : WittVector p O) * a) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

def IsRelativelyClose (V : PerfectCompleteValuation p O) (ξ : WittVector p O) (r : ℝ≥0) (q : WittVector p O × WittVector p O) :
    Prop := untiltNorm V ξ (q.1 - q.2) ≤ r * untiltNorm V ξ q.2

variable {V : PerfectCompleteValuation p O}

lemma isRelativelyClose_one (hU : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (r : ℝ≥0) :
    IsRelativelyClose V ξ r 1 := by
  have h0 : untiltNorm V ξ 0 = 0 := ((hU ξ hξ).2.2.2.2.1 0).2 (Ideal.zero_mem _)
  simp [IsRelativelyClose, h0]

lemma isRelativelyClose_mul (hU : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {r : ℝ≥0} (hr : r ≤ 1)
    {q q' : WittVector p O × WittVector p O}
    (h : IsRelativelyClose V ξ r q) (h' : IsRelativelyClose V ξ r q') : IsRelativelyClose V ξ r (q * q') := by
  obtain ⟨-, hmul, hadd, -⟩ := hU ξ hξ
  have hle : ∀ x y : WittVector p O,
      untiltNorm V ξ (x - y) ≤ r * untiltNorm V ξ y → untiltNorm V ξ x ≤ untiltNorm V ξ y := by
    intro x y hxy
    have := hadd (x - y) y
    rw [sub_add_cancel] at this
    refine this.trans (max_le (hxy.trans ?_) le_rfl)
    exact mul_le_of_le_one_left' hr
  unfold IsRelativelyClose at *
  simp only [Prod.fst_mul, Prod.snd_mul]
  have e : q.1 * q'.1 - q.2 * q'.2 = (q.1 - q.2) * q'.1 + q.2 * (q'.1 - q'.2) := by ring
  rw [e, hmul q.2 q'.2]
  refine (hadd _ _).trans (max_le ?_ ?_)
  · rw [hmul]
    calc untiltNorm V ξ (q.1 - q.2) * untiltNorm V ξ q'.1 ≤ (r * untiltNorm V ξ q.2) * untiltNorm V ξ q'.2 :=
          mul_le_mul' h (hle _ _ h')
      _ = r * (untiltNorm V ξ q.2 * untiltNorm V ξ q'.2) := by ring
  · rw [hmul]
    calc untiltNorm V ξ q.2 * untiltNorm V ξ (q'.1 - q'.2) ≤ untiltNorm V ξ q.2 * (r * untiltNorm V ξ q'.2) :=
          mul_le_mul' le_rfl h'
      _ = r * (untiltNorm V ξ q.2 * untiltNorm V ξ q'.2) := by ring

lemma isRelativelyClose_pow (hU : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {r : ℝ≥0} (hr : r ≤ 1)
    {q : WittVector p O × WittVector p O}
    (h : IsRelativelyClose V ξ r q) (k : ℕ) : IsRelativelyClose V ξ r (q ^ k) := by
  induction k with
  | zero => simpa using isRelativelyClose_one hU hξ r
  | succ k ih => rw [pow_succ]; exact isRelativelyClose_mul hU hξ hr ih h

lemma isRelativelyClose_prod (hU : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {r : ℝ≥0} (hr : r ≤ 1)
    {ι : Type*} (s : Finset ι) (f : ι → WittVector p O × WittVector p O)
    (h : ∀ i ∈ s, IsRelativelyClose V ξ r (f i)) : IsRelativelyClose V ξ r (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsRelativelyClose V ξ r) (fun _ _ => isRelativelyClose_mul hU hξ hr) (isRelativelyClose_one hU hξ r) h

end RelativelyClose

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
