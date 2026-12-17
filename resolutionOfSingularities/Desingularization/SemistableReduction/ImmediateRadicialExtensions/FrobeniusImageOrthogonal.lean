import Mathlib

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ImmediateExtensions

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def IsOrthogonal (S : Subfield Ω) {ι : Type*} [Fintype ι] (a : ι → Ω) : Prop :=
  (∀ i, a i ≠ 0) ∧ ∀ c : ι → Ω, (∀ i, c i ∈ S) → ∀ i, w (c i * a i) ≤ w (∑ j, c j * a j)

variable {w}

theorem IsOrthogonal.mul_tower {S S' : Subfield Ω} {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → Ω}
    {b : κ → Ω} (ha : IsOrthogonal w S' a) (hb : IsOrthogonal w S b) (hbS : ∀ j, b j ∈ S') (hSS : S ≤ S') :
    IsOrthogonal w S (fun q : ι × κ => a q.1 * b q.2) := by
  refine ⟨fun q => mul_ne_zero (ha.1 _) (hb.1 _), fun c hc q => ?_⟩
  let d : ι → Ω := fun i => ∑ j, c (i, j) * b j
  have hd : ∀ i, d i ∈ S' := fun i =>
    S'.sum_mem fun j _ => S'.mul_mem (hSS (hc _)) (hbS j)
  have hs : ∑ q, c q * (a q.1 * b q.2) = ∑ i, d i * a i := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [d, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs]
  refine le_trans ?_ (ha.2 d hd q.1)
  have h1 := hb.2 (fun j => c (q.1, j)) (fun j => hc _) q.2
  calc w (c q * (a q.1 * b q.2)) = w (c (q.1, q.2) * b q.2) * w (a q.1) := by
        rw [← map_mul]; congr 1; ring
    _ ≤ w (d q.1) * w (a q.1) := mul_le_mul_left h1 _
    _ = w (d q.1 * a q.1) := (map_mul _ _ _).symm

section
variable (p : ℕ) [Fact p.Prime] [CharP Ω p]

noncomputable def frobeniusImage (S : Subfield Ω) : Subfield Ω := S.map (frobenius Ω p)

variable {p}

theorem mem_frobeniusImage_iff {S : Subfield Ω} {c : Ω} : c ∈ frobeniusImage p S ↔ ∃ u ∈ S, u ^ p = c := by
  simp [frobeniusImage, Subfield.mem_map, frobenius_def]

theorem pow_mem_frobeniusImage {S : Subfield Ω} {u : Ω} (h : u ∈ S) : u ^ p ∈ frobeniusImage p S := mem_frobeniusImage_iff.2 ⟨u, h, rfl⟩

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.ImmediateExtensions
