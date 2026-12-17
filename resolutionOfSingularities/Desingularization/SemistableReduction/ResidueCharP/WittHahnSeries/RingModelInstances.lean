import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.RingModelExistence
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ChosenNormedModel
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerDigits
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.WellFoundedSupport
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerExpansion
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ExpNegOrderNorm
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.LowerTranslates

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem nullIdealIsIdeal : NullIdealIsIdeal.{u} := nullIdealIsIdeal_of_wittVectorPRegular wittVector_p_regular_and_dvd_iff

theorem existsUniqueTeichmullerRepresentative : ExistsUniqueTeichmullerRepresentative.{u} := existsUniqueTeichmullerRepresentative_of_pAdicComplete wittVector_p_regular_and_dvd_iff wittVector_pAdic_separated_complete teichmullerExpansion_existsUnique isWF_add_and_finite_antidiagonal

theorem ringModel_exists : RingModelExists.{u} := ringModelExists_of_isIdeal_of_representative nullIdealIsIdeal existsUniqueTeichmullerRepresentative

theorem ringModel_subsingleton : RingModelSubsingleton.{u} := ringModelSubsingleton_of_existsUniqueRepresentative existsUniqueTeichmullerRepresentative

theorem single_mul_single : SingleMulSingle.{u} := singleMulSingle_of_singleSubPMemNullIdeal single_sub_p_mem_nullIdeal

theorem exists_normedFieldModel : ExistsNormedFieldStructure.{u} := existsNormedFieldStructure_of_ringModelExists ringModel_exists (isFieldOfField_of_zeroAndOneEqSingle zero_and_one_eq_single) order_leadingCoeff_mul_add_of_isDomain

noncomputable instance (priority := low) instModel (p : ℕ) [Fact p.Prime] (e : ℝ) [Fact (0 < e)] (R : Type u) [CommRing R] [CharP R p]
    [PerfectRing R p] : RingModel p e R :=
  chosenModel ringModel_exists p e R

noncomputable instance instNormedFieldModel (p : ℕ) [Fact p.Prime] (e : ℝ) [Fact (0 < e)] (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] :
    NormedFieldModel p e κ :=
  chosenNormedModel ringModel_exists ringModel_subsingleton exists_normedFieldModel p e κ

section
variable (p : ℕ) [Fact p.Prime] (e : ℝ) [he : Fact (0 < e)] (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p]

theorem instRingModelOfNormedFieldModel_eq_inst : NormedFieldModel.instRingModelOfNormedFieldModel p e κ = (instModel p e κ : RingModel p e κ) := rfl

end

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
