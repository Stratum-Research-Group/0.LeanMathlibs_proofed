import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPBasisChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RelativelyPerfectFormallyEtale
universe u u' v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace FlatnessOfRelativelyPerfect
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatRelativelyPerfectRecognition

variable {p : ℕ} [Fact p.Prime]

theorem formallyEtale_of_isRelativelyPerfect {A : Type u'} {B : Type u} [CommRing A] [CommRing B] [Algebra A B] [CharP A p]
    [CharP B p] (h : IsRelativelyPerfect p A B) : Algebra.FormallyEtale A B := by
  have : Algebra.FormallyUnramified A B := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.RelativelyPerfectUnramified.formallyUnramified_of_isRelativelyPerfect (p := p) h
  have : Algebra.FormallySmooth A B :=
    Algebra.FormallySmooth.of_comp_surjective
      (fun C _ _ J hJ f => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.RelativelyPerfectUnramified.exists_lift_of_sq_eq_bot (p := p) h J hJ f)
  exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth

theorem flat_of_isRelativelyPerfect (hFS : FlatOfFormallySmoothNoetherian.{u', u}) {A : Type u'} {B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [CharP A p] [CharP B p] [IsNoetherianRing A] [IsNoetherianRing B] (h : IsRelativelyPerfect p A B) :
    Module.Flat A B := by
  have := formallyEtale_of_isRelativelyPerfect (p := p) h
  exact hFS A B inferInstance

theorem isNoetherianRing_toricPolynomialRing {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hQ : IsToric Q) (c : ℕ) :
    IsNoetherianRing (ToricPolynomialRing (ZMod p) Q c) := by
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).mpr hQ.1
  have : IsNoetherianRing (AddMonoidAlgebra (ZMod p) Q) := Algebra.FiniteType.isNoetherianRing (ZMod p) _
  infer_instance

theorem existsAwayFlatOfRelativelyPerfect_of_flatOfFormallySmooth (hFS : FlatOfFormallySmoothNoetherian.{0, u}) : ExistsAwayFlatOfRelativelyPerfect.{u} p := by
  intro r Q C _ _ χ c' c'' y' y'' z _ _ H h hh hrel
  refine ⟨h, hh, ?_, hrel⟩
  haveI := charP_away z h hh
  letI := (toricPolynomialToAway (p := p) χ (Fin.append y' y'') h).toAlgebra
  haveI := ToricRelativeFrobenius.charP_toricPolynomialRing (p := p) Q (c' + c'')
  haveI : IsNoetherianRing C := H.noeth
  haveI : IsNoetherianRing (Localization.Away h) :=
    IsLocalization.isNoetherianRing (Submonoid.powers h) _ inferInstance
  haveI := isNoetherianRing_toricPolynomialRing (p := p) Q H.toric (c' + c'')
  exact flat_of_isRelativelyPerfect (p := p) hFS hrel

end FlatnessOfRelativelyPerfect
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
