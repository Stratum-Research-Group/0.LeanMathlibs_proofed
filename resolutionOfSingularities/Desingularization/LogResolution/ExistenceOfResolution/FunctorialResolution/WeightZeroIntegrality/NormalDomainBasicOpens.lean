import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupSectionsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.NormalDomainBasicOpens
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_basicOpen_normal_domain {X : Scheme.{u}} [IsLocallyNoetherian X] [IsReduced X]
    (hnorm : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.affineOpens) {z : X} (hzU : z ∈ U.1) :
    ∃ u : Γ(X, U.1), z ∈ X.basicOpen u ∧ IsDomain Γ(X, X.basicOpen u) ∧
      IsIntegrallyClosed Γ(X, X.basicOpen u) := by
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨y, rfl⟩ : z ∈ Set.range U.2.fromSpec := by rw [U.2.range_fromSpec]; exact hzU
  haveI : y.asIdeal.IsPrime := y.2
  have hxU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.fromSpec_apply_mem U y
  letI : Algebra Γ(X, U.1) (X.presheaf.stalk (U.2.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨_, hxU⟩
  have hloc := U.2.isLocalization_stalk' y hxU
  have hloc2 : IsLocalization y.asIdeal.primeCompl (X.presheaf.stalk (U.2.fromSpec y)) := hloc
  have hdx : IsDomain (X.presheaf.stalk (U.2.fromSpec y)) := (hnorm _).1
  have : IsDomain (Localization.AtPrime y.asIdeal) :=
    (IsLocalization.algEquiv y.asIdeal.primeCompl (Localization.AtPrime y.asIdeal)
      (X.presheaf.stalk (U.2.fromSpec y))).injective.isDomain _
  have h1 : (1 : Γ(X, U.1)) ∉ y.asIdeal := y.asIdeal.ne_top_iff_one.mp y.2.ne_top
  obtain ⟨t, hut, hdom⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_mul_notMem_isDomain_away y.asIdeal 1 h1
  refine ⟨1 * t, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.fromSpec_apply_mem_basicOpen_iff U y _).2 hut, ?_, ?_⟩
  · have := U.2.isLocalization_basicOpen (1 * t)
    exact (IsLocalization.algEquiv (Submonoid.powers (1 * t)) Γ(X, X.basicOpen (1 * t))
      (Localization.Away (1 * t))).injective.isDomain _
  · set D := X.basicOpen (1 * t) with hDdef
    have hD : IsAffineOpen D := U.2.basicOpen _
    have : IsDomain Γ(X, D) := by
      have := U.2.isLocalization_basicOpen (1 * t)
      exact (IsLocalization.algEquiv (Submonoid.powers (1 * t)) Γ(X, X.basicOpen (1 * t))
        (Localization.Away (1 * t))).injective.isDomain _
    refine IsIntegrallyClosed.of_localization_maximal fun p _ hpm => ?_
    let w : PrimeSpectrum Γ(X, D) := ⟨p, hpm.isPrime⟩
    have hw : hD.fromSpec w ∈ D := by
      have : hD.fromSpec w ∈ Set.range hD.fromSpec := ⟨w, rfl⟩
      rwa [hD.range_fromSpec] at this
    letI : Algebra Γ(X, D) (X.presheaf.stalk (hD.fromSpec w)) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨_, hw⟩
    have hloc' := hD.isLocalization_stalk' w hw
    have hic : IsIntegrallyClosed (X.presheaf.stalk (hD.fromSpec w)) := (hnorm _).2
    have hloc3 : IsLocalization p.primeCompl (X.presheaf.stalk (hD.fromSpec w)) := hloc'
    exact IsIntegrallyClosed.of_equiv
      (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk (hD.fromSpec w))
        (Localization.AtPrime p)).toRingEquiv

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.NormalDomainBasicOpens
