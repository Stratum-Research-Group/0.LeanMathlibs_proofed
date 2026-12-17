import LargeCharacteristic.CharZero.StageInvariant
import LargeCharacteristic.CharZero.Principalisation
import LargeCharacteristic.CharZero.Excellent
import LargeCharacteristic.StatementCharZero

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology

namespace LargeCharacteristic.CharZero

theorem equivariantPrincipalisationAllFieldsCharZero :
    EquivariantPrincipalisationAllFieldsCharZero.{u} := by
  intro d k _ _ X f hX I hI
  obtain ⟨SI⟩ := nonempty_stageInvariant.{u} d k
  exact equivariantPrincipalisation_of_stageInvariant SI f hX I hI

theorem principalisationAllFieldsCharZero : PrincipalisationAllFieldsCharZero.{u} :=
  fun d => principalisationFieldsCharZeroDimAtMost_of_equivariant
    (equivariantPrincipalisationAllFieldsCharZero d)

theorem resolutionAllFieldsCharZero : ResolutionAllFieldsCharZero.{u} :=
  resolutionAllFieldsCharZero_of_equivariant equivariantPrincipalisationAllFieldsCharZero

theorem principalisationExcellentRational : PrincipalisationExcellentRational.{u} := by
  intro d X hX hQ I hI
  have : CharP (ULift.{u} ℚ) 0 := inferInstance
  have : CharZero (ULift.{u} ℚ) := CharP.charP_to_charZero _
  obtain ⟨SI⟩ := nonempty_excStageInvariant.{u} d (ULift.{u} ℚ)
  obtain ⟨f⟩ := exists_toSpecRationals X hQ
  exact Excellent.principalisation_of_excStageInvariant SI excellentFiniteTypeStable f hX I hI

theorem resolutionExcellentRational : ResolutionExcellentRational.{u} :=
  resolutionExcellentRational_of_principalisation principalisationExcellentRational

end LargeCharacteristic.CharZero

end
