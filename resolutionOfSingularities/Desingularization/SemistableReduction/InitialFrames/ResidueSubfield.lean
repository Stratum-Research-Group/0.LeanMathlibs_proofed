import Desingularization.SemistableReduction.OrthonormalFrames.OrthonormalFlag
import Desingularization.CompleteValuedFields.RingOfIntegersResidue
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ResidueSubfields
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable abbrev residue (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) := IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) a

lemma norm_coe_le_one (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : ‖(a : P)‖ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 a.2

lemma residue_eq_zero_iff_norm_lt_one (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : residue a = 0 ↔ ‖(a : P)‖ < 1 := by
  constructor
  · intro h
    exact lt_of_le_of_ne (norm_coe_le_one a) (fun h1 => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one a).2 h1 h)
  · intro h
    by_contra h0
    exact (ne_of_lt h) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one a).1 h0)

lemma residue_eq_residue_iff_norm_sub_lt_one (a b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : residue a = residue b ↔ ‖(a : P) - b‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_norm_lt_one]; rfl

noncomputable def residueSubfield (L : Subfield P) : Subfield (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) where
  carrier := {t | ∃ a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P, (a : P) ∈ L ∧ residue a = t}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, L.mul_mem ha hb, map_mul _ _ _⟩
  one_mem' := ⟨1, L.one_mem, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, L.add_mem ha hb, map_add _ _ _⟩
  zero_mem' := ⟨0, L.zero_mem, map_zero _⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, L.neg_mem ha, map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases h0 : residue a = 0
    · exact ⟨0, L.zero_mem, by simp [h0]⟩
    · have h1 : ‖(a : P)‖ = 1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one a).1 h0
      have hne : (a : P) ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
      let b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := ⟨(a : P)⁻¹, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (by rw [norm_inv, h1, inv_one])⟩
      have hab : a * b = 1 := by ext; simp [b, hne]
      refine ⟨b, L.inv_mem ha, ?_⟩
      have : residue a * residue b = 1 := by rw [← map_mul, hab, map_one]
      exact (eq_inv_of_mul_eq_one_right this).symm ▸ rfl

lemma residue_mem_residueSubfield {L : Subfield P} (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) (ha : (a : P) ∈ L) : residue a ∈ residueSubfield L := ⟨a, ha, rfl⟩

end Desingularization.SemistableReduction.AffinoidFrames.ResidueSubfields
