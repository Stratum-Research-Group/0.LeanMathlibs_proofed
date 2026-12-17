import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.SmoothLocusRegularStalk
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpenFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpenOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpenOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpenFiniteTypeSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

section

universe u v

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OpennessOfRegularLocus.finiteType_sections {X : Scheme.{u}} (f : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) (hf : LocallyOfFiniteType f)
    {U : X.Opens} (hU : IsAffineOpen U) : Algebra.FiniteType ℤ Γ(X, U) := by
  have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f hf ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩
    (by simp)
  have H2 : ((f.appLE ⊤ U (by simp)).hom.comp ((Scheme.ΓSpecIso _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}).inv.hom.comp
      (ULift.ringEquiv.{0, u} (R := ℤ)).symm.toRingHom)).FiniteType :=
    RingHom.FiniteType.comp H (RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}).inv).2)
      (RingHom.FiniteType.of_surjective _ (ULift.ringEquiv.{0, u} (R := ℤ)).symm.surjective))
  have hE : ((f.appLE ⊤ U (by simp)).hom.comp ((Scheme.ΓSpecIso _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}).inv.hom.comp
      (ULift.ringEquiv.{0, u} (R := ℤ)).symm.toRingHom)) = algebraMap ℤ Γ(X, U) :=
    RingHom.ext_int _ _
  rw [hE] at H2
  exact RingHom.finiteType_algebraMap.mp H2

end

section

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.schemeRegularLocusOpen_of_ring (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLocusOpenOfFiniteTypeInt) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchemeRegularLocusOpenOverInt.{u} := by
  intro X f hf
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Algebra.FiniteType ℤ Γ(X, U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OpennessOfRegularLocus.finiteType_sections f hf hU
  have hO := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OpennessOfRegularLocus.isOpen_regularLocus_of_finiteType h Γ(X, U)
  have _ := hU.isOpenImmersion_fromSpec
  refine ⟨(fun p : PrimeSpectrum Γ(X, U) => hU.fromSpec p) ''
    {p : PrimeSpectrum Γ(X, U) | IsRegularLocalRing (Localization.AtPrime p.asIdeal)}, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := hp
    obtain ⟨e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.nonempty_ringEquiv_stalk_fromSpec_localization hU p
    exact IsRegularLocalRing.of_ringEquiv e.symm
  · exact hU.fromSpec.isOpenEmbedding.isOpenMap _ hO
  · refine ⟨hU.primeIdealOf ⟨x, hxU⟩, ?_, hU.fromSpec_primeIdealOf ⟨x, hxU⟩⟩
    obtain ⟨e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.nonempty_ringEquiv_stalk_fromSpec_localization hU (hU.primeIdealOf ⟨x, hxU⟩)
    have : IsRegularLocalRing (X.presheaf.stalk (hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩))) := by
      rw [hU.fromSpec_primeIdealOf]; exact hx
    exact IsRegularLocalRing.of_ringEquiv e

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpenFiniteTypeSupplement
