import Foliation.AllRanks.Global.FieldCriterion.FieldCriterionFromInputs
import Foliation.AllRanks.Global.FieldCriterion.TsharpModuleFinite
import Foliation.AllRanks.Global.FieldCriterion.EtaleSubalgebraLocalization
import Foliation.AllRanks.Global.FieldCriterion.TransportOfGoodCovers
import Foliation.AllRanks.Global.LocalGoodness.LogTangentBasicOpens
import Foliation.AllRanks.Global.LocalGoodness.FreeOnSpanningCover
import Foliation.AllRanks.Global.LocalGoodness.KummerChartAway
import Foliation.AllRanks.Global.LocalGoodness.PiGeneratorsAway
import Foliation.AllRanks.Global.EtaleSpreading.TrivialisedAffineKummerData

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Compat.Torification LocalGoodness InvariantIdeals Module

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def LogDerivationsFreeDescendsAlongEtale (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) : Prop :=
  CharZero k → Algebra.IsAlgebraic K E →
  ∀ (C C' : Subalgebra k E) (P : Set E), C.FG → K ≤ fractionFieldIn C → P ⊆ C →
  ∀ (hCC' : C ≤ C'), IsEtaleInclusion hCC' →
  ∀ (Q : Ideal C'), Q.IsPrime →
    Module.Free C' (foliationLogDerivations K F C' P) → Module.Finite C' (foliationLogDerivations K F C' P) →
    ∃ hq : (Q.comap (Subalgebra.inclusion hCC').toRingHom).IsPrime,
      (⟨_, hq⟩ : PrimeSpectrum C) ∈ Module.freeLocus C (foliationLogDerivations K F C P) ∧
      Module.finrank C (foliationLogDerivations K F C P) = Module.finrank C' (foliationLogDerivations K F C' P)

attribute [local instance] algebraAway

theorem tsharp_awayE_free_of_localizedModule_free [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (hfg : C.FG) (hKC : K ≤ fractionFieldIn C) {g : E}
    (hg : g ∈ C) (hg0 : g ≠ 0) {P : Set E} (hPC : P ⊆ C)
    (h : Module.Free (Localization.Away (⟨g, hg⟩ : C)) (LocalizedModule.Away (⟨g, hg⟩ : C) (foliationLogDerivations K F C P))) :
    Module.Free (awayIn C g) (foliationLogDerivations K F (awayIn C g) P) ∧
      Module.finrank (awayIn C g) (foliationLogDerivations K F (awayIn C g) P) = Module.finrank C (foliationLogDerivations K F C P) := by
  have := isLocalization_awayIn C hg hg0
  have := isLocalizedModule_tsharpInclusionAway K F C hfg hg hg0 hPC
  haveI : IsLocalizedModule (Submonoid.powers (⟨g, hg⟩ : C))
      ((tsharpInclusionAway K F C hg hg0 hPC) ∘ₗ (restrictLinearEquiv K hK F C P hKC).symm.toLinearMap) :=
    IsLocalizedModule.of_linearEquiv_right _ _ _
  haveI : Module.Free (awayIn C g) (logDerivationExtensionSubmodule K F (awayIn C g) P) :=
    (Foliation.AllRanks.Global.LocalGoodness.free_localizedModule_away_iff (⟨g, hg⟩ : C) (awayIn C g) (logDerivationExtensionSubmodule K F (awayIn C g) P)
      ((tsharpInclusionAway K F C hg hg0 hPC) ∘ₗ (restrictLinearEquiv K hK F C P hKC).symm.toLinearMap)).1 h
  refine ⟨Module.Free.of_equiv (restrictLinearEquiv K hK F (awayIn C g) P (le_fractionFieldIn_awayIn K hKC hg)), ?_⟩
  have hnz : Submonoid.powers (⟨g, hg⟩ : C) ≤ nonZeroDivisors C := by
    apply powers_le_nonZeroDivisors_of_noZeroDivisors
    intro h0
    exact hg0 (congrArg Subtype.val h0)
  have h1 : Module.finrank C (logDerivationExtensionSubmodule K F (awayIn C g) P) = Module.finrank C (foliationLogDerivations K F C P) :=
    IsLocalizedModule.finrank_eq (Submonoid.powers (⟨g, hg⟩ : C))
      ((tsharpInclusionAway K F C hg hg0 hPC) ∘ₗ (restrictLinearEquiv K hK F C P hKC).symm.toLinearMap) hnz
  have h2 : Module.finrank (awayIn C g) (logDerivationExtensionSubmodule K F (awayIn C g) P) = Module.finrank C (logDerivationExtensionSubmodule K F (awayIn C g) P) :=
    IsLocalization.finrank_eq (awayIn C g) (Submonoid.powers (⟨g, hg⟩ : C)) hnz
  have h3 := (restrictLinearEquiv K hK F (awayIn C g) P (le_fractionFieldIn_awayIn K hKC hg)).finrank_eq
  exact h3.symm.trans (h2.trans h1)

end Foliation.AllRanks.Global.FieldCriterion
