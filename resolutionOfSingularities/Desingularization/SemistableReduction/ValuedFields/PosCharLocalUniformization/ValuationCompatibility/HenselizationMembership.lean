import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.SemistableNormalForm
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem mem_henselization_of_mem {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω}
    (L : IntermediateField C Ω) {a : Ω} (ha : a ∈ L) : a ∈ henselization w L := by
  refine ⟨?_, fun ε hε => ⟨a, ha, by simpa using hε⟩⟩
  have hsep := isSeparable_algebraMap (F := L) (K := Ω) ⟨a, ha⟩
  simpa using hsep

theorem mem_of_mem_closure (p : ℕ) {Ω : Type u} [Field Ω] [CharP Ω p] (hp : p.Prime)
    (w : Valuation Ω ℝ≥0) {C : Subfield Ω} (L K : IntermediateField C Ω)
    (hK : (K : Set Ω) = henselization w L) {a y : Ω} (ha : a ∈ K) (hy : y ^ p - y = a)
    (hcl : ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ K, w (y - b) < ε) : y ∈ K := by
  have hKh : ∀ {b : Ω}, b ∈ K → b ∈ henselization w L := fun hb => by
    rw [← hK]; exact hb
  have hLK : L ≤ K := fun b hb => by
    have hmem : b ∈ (K : Set Ω) := by rw [hK]; exact mem_henselization_of_mem w L hb
    exact hmem
  rw [← SetLike.mem_coe, hK]
  refine ⟨?_, fun ε hε => ?_⟩
  · let E := IntermediateField.extendScalars hLK
    have hsepE : Algebra.IsSeparable L E := ⟨fun b => by
      apply IsSeparable.tower_bot (E := Ω)
      exact (hKh ((IntermediateField.mem_extendScalars hLK).1 b.2)).1⟩
    have haE : a ∈ E := (IntermediateField.mem_extendScalars hLK).2 ha
    let f : E[X] := X ^ p - X - Polynomial.C ⟨a, haE⟩
    have hf0 : aeval y f = 0 := by
      simp [f, hy]
    have hpE : (p : E) = 0 := by
      apply Subtype.ext
      simp
    have hder : derivative f = -1 := by
      simp [f, derivative_X_pow, hpE]
    have hfs : f.Separable := by
      rw [Polynomial.separable_def, hder]
      exact isCoprime_one_right.neg_right
    have hyE : IsSeparable E y := hfs.of_dvd (minpoly.dvd E y hf0)
    exact IsSeparable.of_algebra_isSeparable_of_isSeparable L hyE
  · obtain ⟨b, hbK, hb⟩ := hcl ε hε
    obtain ⟨b0, hb0, hb0'⟩ := (hKh hbK).2 ε hε
    refine ⟨b0, hb0, ?_⟩
    have hsplit : y - b0 = (y - b) + (b - b0) := by ring
    rw [hsplit]
    exact w.map_add_lt hb hb0'

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm
