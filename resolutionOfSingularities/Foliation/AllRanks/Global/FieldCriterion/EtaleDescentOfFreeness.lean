import Foliation.AllRanks.Global.FieldCriterion.DescentFromTwoHalves
import Foliation.AllRanks.Global.LocalGoodness.EtaleBaseChangeTsharp
import Foliation.AllRanks.Global.LocalGoodness.FreeLocusDescent
import Foliation.AllRanks.Global.InvariantIdeals.EtaleBaseChangeGoodCoverClosure

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification LocalGoodness InvariantIdeals Module

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem logDerivationsFreeDescendsAlongEtale (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) : LogDerivationsFreeDescendsAlongEtale K F := by
  intro hchar hK C C' P hC hKC hP hCC' he Q hQ hfree _
  letI : Algebra C C' := (Subalgebra.inclusion hCC').toRingHom.toAlgebra
  letI : Module C (foliationLogDerivations K F C' P) := Module.compHom (foliationLogDerivations K F C' P) (algebraMap C C')
  haveI : IsScalarTower C C' (foliationLogDerivations K F C' P) := ⟨fun c c' t => by
    show (c • c') • t = algebraMap C C' c • (c' • t)
    rw [Algebra.smul_def, mul_smul]⟩
  haveI : Algebra.Etale C C' := he
  haveI : Module.Flat C C' := inferInstance
  obtain ⟨f, hf⟩ := tsharp_isBaseChange_of_etale K hK F C C' P hC hKC hP hCC' he
  haveI : Module.Finite C (foliationLogDerivations K F C P) := tsharp_moduleFinite K F C hC P
  haveI : Module.Finite C' (foliationLogDerivations K F C' P) := Module.Finite.equiv hf.equiv
  haveI : Module.Flat C' (foliationLogDerivations K F C' P) := inferInstance
  have hQfree : (⟨Q, hQ⟩ : PrimeSpectrum C') ∈ Module.freeLocus C' (foliationLogDerivations K F C' P) := by
    rw [Module.freeLocus_eq_univ]; trivial
  have hpfree := mem_freeLocus_comap_of_isBaseChange f hf _ hQfree
  haveI : FaithfulSMul C C' := (faithfulSMul_iff_algebraMap_injective C C').2
    (fun a b hab => Subtype.ext (show (a : E) = (b : E) from congrArg (fun z : C' => (z : E)) hab))
  exact ⟨Ideal.comap_isPrime _ _, hpfree, (IsBaseChange.finrank_eq hf).symm⟩

theorem descentSt_of_divisorialSpanDescends {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K}
    {π : IdealSheaf k K} (hD2 : DivisorialSpanConditionDescends K F X π) : GoodKummerChartDescends K F X π :=
  descentSt_of_freeDescends_of_divisorialSpanDescends (logDerivationsFreeDescendsAlongEtale K F) hD2

theorem kummerChartGoodOfHenselianCover_of_normalisationCommutesEtaleBaseChange_of_divisorialSpanDescends {K : IntermediateField k E} {F : Submodule K (Derivation k K K)}
    {X : Model k K} {π : IdealSheaf k K} (hNEB : NormalisationCommutesEtaleBaseChange k E) (hL5 : FinerCoverGood.{u})
    (hD2 : DivisorialSpanConditionDescends K F X π) : KummerChartGoodOfHenselianCover K F X π :=
  kummerChartGoodOfHenselianCover_of_freeDescends_of_divisorialSpanDescends etaleBaseChangeGoodCoverStable hNEB hL5 (logDerivationsFreeDescendsAlongEtale K F) hD2

end Foliation.AllRanks.Global.FieldCriterion
