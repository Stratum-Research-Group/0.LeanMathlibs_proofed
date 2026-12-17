import Mathlib
import Foliation.AllRanks.Local.Slicing.StronglyGoodRenamingReduction
import Foliation.AllRanks.Local.Slicing.LogFoliationEssEtaleBaseChange
import Foliation.AllRanks.Local.Slicing.FlatDescentFreeness

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts CodimOne.PowerSeries Slicing

variable {k : Type u} [Field k] [CharZero k]

set_option maxHeartbeats 1000000 in
theorem isFreeStronglyGoodEssEtaleInvariant : IsFreeStronglyGoodEssEtaleInvariant.{u} k := by
  intro E _ _ K F S S' hle halg hfrac hft hreg hreg' hloc hess r x
  haveI := halg
  haveI : IsRegularLocalRing S := hreg
  haveI : IsRegularLocalRing S' := hreg'
  have hEq := logFoliationOn_essentiallyEtale_eq_span K F S S' hle hfrac hft hloc hess x
  letI : Algebra S S' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower k S S' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower S S' E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyEtale S S' := Curves.LocalToGlobal.essentiallyEtale_formallyEtale hess
  haveI : IsLocalHom (algebraMap S S') := ⟨fun a ha => hloc.map_nonunit a ha⟩
  have hie : Algebra.LocalIndEtale S S' := GoodLocus.localIndEtale_of_essentiallyEtale hess
  haveI : Module.Flat S S' := Algebra.flat_of_localIndEtale hie
  have hm : (maximalIdeal S).map (algebraMap S S') = maximalIdeal S' := GoodLocus.map_maximalIdeal_eq_of_localIndEtale hie
  have hext : GoodLocus.IsDerivationExtension (logFoliationOn K F S x) (extendDerivation (A := S) (B := S')) := isDerivationExtension_extendDerivation _
  have hH : GoodLocus.ExtensionMapsIntoMaximalIdeal (logFoliationOn K F S x) (extendDerivation (A := S) (B := S')) := GoodLocus.extensionMapsIntoMaximalIdeal_of_localIndEtale hext hie
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k S).1 hft
  let g : Fin σ.card → S := fun l => (σ.equivFin.symm l : S)
  have hrg : Set.range g = (σ : Set S) := by
    ext z
    constructor
    · rintro ⟨l, rfl⟩; exact (σ.equivFin.symm l).2
    · intro hz; exact ⟨σ.equivFin ⟨z, hz⟩, by simp [g]⟩
  rw [← hrg] at hσ
  have hinj : ∀ X ∈ logFoliationOn K F S x, (∀ l, X (g l) = 0) → X = 0 := fun X _ h =>
    Derivation.ext (derivation_eq_zero_of_localization_generators (Set.range g) hσ X (by rintro _ ⟨l, rfl⟩; exact h l))
  constructor
  · rintro ⟨_, hfree, hfin, hSG⟩
    let Z := Module.finBasis S (logFoliationOn K F S x)
    have hli := GoodLocus.isDerivationExtension_basis_linearIndependent (logFoliationOn K F S x) Z hext
    have hspan := GoodLocus.extendedDerivations_eq_span hext Z
    have hfree' : Module.Free S' (GoodLocus.extendedDerivations (logFoliationOn K F S x) (extendDerivation (A := S) (B := S'))) := by
      rw [← hspan]; exact Module.Free.of_basis (Module.Basis.span hli)
    have hfin' : Module.Finite S' (GoodLocus.extendedDerivations (logFoliationOn K F S x) (extendDerivation (A := S) (B := S'))) := by
      rw [← hspan]; exact Module.Finite.span_of_finite S' (Set.finite_range _)
    refine ⟨inferInstance, ?_, ?_, ?_⟩
    · rw [hEq]; exact hfree'
    · rw [hEq]; exact hfin'
    · rw [hEq]; exact (isStronglyGood_extendedDerivations_iff hm (logFoliationOn K F S x) hext hH).2 hSG
  · rintro ⟨_, hfree', hfin', hSG'⟩
    rw [hEq] at hfree' hfin' hSG'
    haveI : Module.Finite S (logFoliationOn K F S x) := module_finite_of_injective_eval g hinj
    haveI : Module.Free S' (GoodLocus.extendedDerivations (logFoliationOn K F S x) (extendDerivation (A := S) (B := S'))) := hfree'
    haveI : Module.Free S (logFoliationOn K F S x) :=
      module_free_of_free_extendedDerivations (Subalgebra.inclusion_injective hle) hext g hinj
    exact ⟨inferInstance, inferInstance, inferInstance, (isStronglyGood_extendedDerivations_iff hm (logFoliationOn K F S x) hext hH).1 hSG'⟩

end Foliation.AllRanks.Local.Slicing
