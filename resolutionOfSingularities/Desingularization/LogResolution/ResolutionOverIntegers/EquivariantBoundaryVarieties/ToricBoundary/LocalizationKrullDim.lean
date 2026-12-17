import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialUnit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion

universe u

attribute [local instance] algebraMonoidAlgebra

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {A : Subalgebra k K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

section

variable (T : ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime]

noncomputable def localizationRingEquiv : LocalizationQuotient (comapPrime T P) (chartEquation T) ≃+* localizationAt A P :=
  RingEquiv.ofBijective ((quotientLift T P).codRestrict (localizationAt A P) (quotientLift_mem_localizationAt T P))
    ⟨fun a b h => quotientLift_injective T P (congrArg Subtype.val h), fun x => by
      obtain ⟨o, ho⟩ := (mem_localizationAt_iff_exists_quotientLift_eq T P x).1 x.2
      exact ⟨o, Subtype.ext ho⟩⟩

theorem localizationRingEquiv_apply_coe (o : LocalizationQuotient (comapPrime T P) (chartEquation T)) : ((localizationRingEquiv T P o : localizationAt A P) : K) = quotientLift T P o := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit
