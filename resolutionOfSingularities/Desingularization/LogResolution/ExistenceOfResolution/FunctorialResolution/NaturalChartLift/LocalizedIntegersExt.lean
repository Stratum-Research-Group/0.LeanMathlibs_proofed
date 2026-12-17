import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.AwayLiftToFraction
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.LocalizedIntegersExt
section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.ringHom_ext_localizedIntegers {p : ℕ} [Fact p.Prime] {R : Type*} [Ring R] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* R) : f = g := by
  apply IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p)
  have key : ∀ h1 h2 : ULift.{u} ℤ →+* R, h1 = h2 := fun h1 h2 => by
    ext x
    have hx : x = ((x.down : ℤ) : ULift.{u} ℤ) := by ext; simp
    rw [hx, map_intCast, map_intCast]
  exact key _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_finset_generating_range {p : ℕ} [Fact p.Prime] {S F : Type u} [CommRing S] [CommRing F] (f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S)
    (hf : f.FiniteType) (T : S →+* F) :
    ∃ s0 : Finset S, ∀ A : Subring F, (∀ c, T (f c) ∈ A) → (∀ s ∈ s0, T s ∈ A) → ∀ s, T s ∈ A := by
  letI := f.toAlgebra
  have hft : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S := hf
  obtain ⟨s0, hs0⟩ := hft.out
  refine ⟨s0, fun A hA hgen s => ?_⟩
  let R0 : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S :=
    { toSubsemiring := (A.comap T).toSubsemiring, algebraMap_mem' := fun c => hA c }
  have hle : Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (s0 : Set S) ≤ R0 :=
    Algebra.adjoin_le (fun x hx => hgen x hx)
  have hs : s ∈ R0 := hle (hs0 ▸ Algebra.mem_top)
  exact hs

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.LocalizedIntegersExt
