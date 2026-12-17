import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.SpreadingOut
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Mathlib
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizationIntegrality

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

theorem isUnit_iff_ne_zero_and_inv_mem {F₀ K' : Type*} [CommRing F₀] [Field K'] [Algebra F₀ K'] (R : Subalgebra F₀ K') (x : R) :
    IsUnit x ↔ (x : K') ≠ 0 ∧ (x : K')⁻¹ ∈ R := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
    have h1 : (x : K') * (y : K') = 1 := congrArg Subtype.val hy
    have h2 : (y : K') = (x : K')⁻¹ := eq_inv_of_mul_eq_one_right h1
    exact ⟨left_ne_zero_of_mul_eq_one h1, h2 ▸ y.2⟩
  · rintro ⟨h0, hi⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

def BareResidueField (R : Type u) [CommRing R] [IsLocalRing R] : Type u := IsLocalRing.ResidueField R

noncomputable instance instFieldBareResidueField (R : Type u) [CommRing R] [IsLocalRing R] : Field (Desingularization.SemistableReduction.LevelSubrings.BareResidueField R) :=
  inferInstanceAs (Field (IsLocalRing.ResidueField R))

noncomputable def bareResidue (R : Type u) [CommRing R] [IsLocalRing R] : R →+* Desingularization.SemistableReduction.LevelSubrings.BareResidueField R := IsLocalRing.residue R

theorem bareResidue_surjective (R : Type u) [CommRing R] [IsLocalRing R] : Function.Surjective (Desingularization.SemistableReduction.LevelSubrings.bareResidue R) :=
  IsLocalRing.residue_surjective

end Desingularization.SemistableReduction.LevelSubrings
