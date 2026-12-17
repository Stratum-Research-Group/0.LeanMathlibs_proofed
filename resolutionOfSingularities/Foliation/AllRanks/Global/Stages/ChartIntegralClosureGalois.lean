import Mathlib
import Foliation.AllRanks.Global.Stages.GaloisTransitivityIntegralClosure
import Foliation.AllRanks.Global.Stages.CoarseIdealAssemblyInputs
import Foliation.AllRanks.Global.Stages.CoarseIdealLocalGlue
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem ChartLocalization.isFractionRing_of_isChart (K : IntermediateField k E) (A : Subalgebra k K) (hA : IsAffineChart A) :
    IsFractionRing A K := by
  refine IsFractionRing.of_field (R := A) (K := K) fun z => ?_
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 z
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem ChartLocalization.isIntegrallyClosed_of_isChart (K : IntermediateField k E) (A : Subalgebra k K) (hA : IsAffineChart A)
    [IsFractionRing A K] : IsIntegrallyClosed A := by
  refine (isIntegrallyClosed_iff K).2 fun {x} hx => ?_
  exact ⟨⟨x, hA.2.2 x hx⟩, rfl⟩

theorem ChartLocalization.isGalois_of_autStable (K : IntermediateField k E) [CharZero k] [IsAlgClosed E] [Algebra.IsAlgebraic K E]
    (L : IntermediateField K E) [FiniteDimensional K L] (hst : ∀ σ : E ≃ₐ[K] E, ∀ x ∈ L, σ x ∈ L) : IsGalois K L := by
  haveI : IsAlgClosure K E := ⟨inferInstance, inferInstance⟩
  haveI : Normal K E := IsAlgClosure.normal K E
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Normal K L := IntermediateField.normal_iff_forall_map_le'.2 fun σ => by
    rintro _ ⟨x, hx, rfl⟩; exact hst σ x hx
  exact IsGalois.mk

end Foliation.AllRanks.Global.Stages
