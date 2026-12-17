import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.CompleteValuedFields.RingOfIntegersResidue
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BallResidues
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable abbrev ballResidue (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) := IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) a

lemma norm_coe_le_one (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : ‖(a : P)‖ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 a.2

lemma ballResidue_eq_zero_iff (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : ballResidue a = 0 ↔ ‖(a : P)‖ < 1 := by
  constructor
  · intro h
    exact lt_of_le_of_ne (norm_coe_le_one a) (fun h1 => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one a).2 h1 h)
  · intro h
    by_contra h0
    exact (ne_of_lt h) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one a).1 h0)

lemma ballResidue_eq_iff (a b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : ballResidue a = ballResidue b ↔ ‖(a : P) - b‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, ballResidue_eq_zero_iff]; rfl

noncomputable def residueSubfield (L : Subfield P) : Subfield (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) where
  carrier := {t | ∃ a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P, (a : P) ∈ L ∧ ballResidue a = t}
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
    by_cases h0 : ballResidue a = 0
    · exact ⟨0, L.zero_mem, by simp [h0]⟩
    · have h1 : ‖(a : P)‖ = 1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one a).1 h0
      have hne : (a : P) ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
      let b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := ⟨(a : P)⁻¹, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (by rw [norm_inv, h1, inv_one])⟩
      have hab : a * b = 1 := by ext; simp [b, hne]
      refine ⟨b, L.inv_mem ha, ?_⟩
      have : ballResidue a * ballResidue b = 1 := by rw [← map_mul, hab, map_one]
      exact (eq_inv_of_mul_eq_one_right this).symm ▸ rfl

lemma ballResidue_mem_residueSubfield {L : Subfield P} (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) (ha : (a : P) ∈ L) : ballResidue a ∈ residueSubfield L := ⟨a, ha, rfl⟩

end Desingularization.LogResolution.DeckTransformations.BallResidues
