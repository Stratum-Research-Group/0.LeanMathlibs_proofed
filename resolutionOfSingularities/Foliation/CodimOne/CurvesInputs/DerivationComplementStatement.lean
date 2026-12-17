import Foliation.CodimOne.CurvesInputs.PartialDerivativesBasis
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Statement
open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem _root_.Foliation.CodimOne.CurvesInputs.derivationComplement_partialDerivatives_of_dFree (S : DenseBlockData F) : DerivationSplittingNormalModuleDual S := by
  intro hstd
  have hO := omegaFacts_of_std K F hstd.std
  have hC15 : MaxThickTowerDerivationStructure K F := hO.maxThickTower_facts
  have hB : TowerFieldsBasicFacts K F := hO.tower_basic_facts
  have h1 := CodimOne.CurvesInputs.derivationRestrictKa_injective_on_boundedDerivations_and_isCompl_Wz S hstd hC15 hB
  have hdz : S.PartialDenseExists := DenseBlockData.partialDenseExists_of_dFree S hstd hB
  have bij := restrictNNa_bijective S h1.2
  let e := LinearEquiv.ofBijective (restrictNNa S) bij
  let b := CodimOne.CurvesInputs.dzBasis S hstd hB hdz
  have : Module.Finite Ω S.relativeDerivations := Module.Finite.of_basis b
  have : Module.Finite Ω (Module.Dual Ω S.relativeDerivations) := Module.Finite.of_basis b.dualBasis
  have hfin : FiniteDimensional Ω (normalSubmodule K) := LinearEquiv.finiteDimensional e.symm
  refine ⟨h1, hdz, ⟨b, fun q => CodimOne.CurvesInputs.dzBasis_apply S hstd hB hdz q⟩, hfin, ?_, bij⟩
  rw [e.finrank_eq, Module.finrank_eq_card_basis b.dualBasis, Fintype.card_fin]

end Foliation.Statement
