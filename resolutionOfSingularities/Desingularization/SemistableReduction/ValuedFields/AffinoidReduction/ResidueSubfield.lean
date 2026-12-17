import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SemistableModelProperties
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InfiniteResidueField
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable abbrev restriction (a : stalk P) : IsLocalRing.ResidueField (stalk P) := IsLocalRing.residue (stalk P) a

lemma norm_le_one (a : stalk P) : ‖(a : P)‖ ≤ 1 := mem_integers.1 a.2

lemma residue_eq_zero_iff (a : stalk P) : restriction a = 0 ↔ ‖(a : P)‖ < 1 := by
  constructor
  · intro h
    exact lt_of_le_of_ne (norm_le_one a) (fun h1 => (residue_ne_zero_iff a).2 h1 h)
  · intro h
    by_contra h0
    exact (ne_of_lt h) ((residue_ne_zero_iff a).1 h0)

lemma residue_eq_iff (a b : stalk P) : restriction a = restriction b ↔ ‖(a : P) - b‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; rfl

noncomputable def restrictedSubring (L : Subfield P) : Subfield (IsLocalRing.ResidueField (stalk P)) where
  carrier := {t | ∃ a : stalk P, (a : P) ∈ L ∧ restriction a = t}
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
    by_cases h0 : restriction a = 0
    · exact ⟨0, L.zero_mem, by simp [h0]⟩
    · have h1 : ‖(a : P)‖ = 1 := (residue_ne_zero_iff a).1 h0
      have hne : (a : P) ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
      let b : stalk P := ⟨(a : P)⁻¹, mem_integers.2 (by rw [norm_inv, h1, inv_one])⟩
      have hab : a * b = 1 := by ext; simp [b, hne]
      refine ⟨b, L.inv_mem ha, ?_⟩
      have : restriction a * restriction b = 1 := by rw [← map_mul, hab, map_one]
      exact (eq_inv_of_mul_eq_one_right this).symm ▸ rfl

lemma residue_mem_residueSubfield {L : Subfield P} (a : stalk P) (ha : (a : P) ∈ L) : restriction a ∈ restrictedSubring L := ⟨a, ha, rfl⟩

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield
