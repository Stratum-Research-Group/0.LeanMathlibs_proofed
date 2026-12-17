import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
open AlgebraicGeometry

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.RegularityUnderCompletion

lemma isRegular_stalk_iff {Y : Scheme.{u}} {V : Y.Opens} (hV : IsAffineOpen V) (q : PrimeSpectrum Γ(Y, V))
    (hq : hV.fromSpec q ∈ V) :
    IsRegularLocalRing (Y.presheaf.stalk (hV.fromSpec q)) ↔
      IsRegularLocalRing (Localization.AtPrime q.asIdeal) := by
  let : Algebra Γ(Y, V) (Y.presheaf.stalk (hV.fromSpec q)) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨hV.fromSpec q, hq⟩
  have : IsLocalization.AtPrime (Y.presheaf.stalk (hV.fromSpec q)) q.asIdeal :=
    hV.isLocalization_stalk' q hq
  let e := (IsLocalization.algEquiv q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal)
    (Y.presheaf.stalk (hV.fromSpec q))).toRingEquiv
  constructor
  · intro _
    exact IsRegularLocalRing.of_ringEquiv e.symm
  · intro _
    exact IsRegularLocalRing.of_ringEquiv e

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.RegularityUnderCompletion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem isClosed_singularLocus_of_finiteType : IsClosedSingularLocusOfFiniteType.{u} := by
  intro X Y _ f _ hX
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  have hyreg : IsRegularLocalRing (Y.presheaf.stalk y) := by
    by_contra h
    exact hy h
  obtain ⟨U, hfyU, hexc⟩ := hX (f y)
  obtain ⟨V, hV, hyV, hVle⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
    (show y ∈ f ⁻¹ᵁ U.1 from hfyU)
  have hV' : IsAffineOpen V := hV
  let : Algebra Γ(X, U.1) Γ(Y, V) := (f.appLE U.1 V hVle).hom.toAlgebra
  have : Algebra.FiniteType Γ(X, U.1) Γ(Y, V) := f.finiteType_appLE U.2 hV' hVle
  have hO := hexc.2.2 Γ(Y, V)
  refine ⟨hV'.fromSpec '' {Q : PrimeSpectrum Γ(Y, V) | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)},
    ?_, hV'.fromSpec.isOpenEmbedding.isOpenMap _ hO, ?_⟩
  · rintro z ⟨q, hq, rfl⟩
    have hqV : hV'.fromSpec q ∈ V := by
      show hV'.fromSpec q ∈ (V : Set Y)
      rw [← hV'.range_fromSpec]
      exact ⟨q, rfl⟩
    intro hsing
    exact hsing ((RegularityUnderCompletion.isRegular_stalk_iff hV' q hqV).mpr hq)
  · refine ⟨hV'.primeIdealOf ⟨y, hyV⟩, ?_, hV'.fromSpec_primeIdealOf ⟨y, hyV⟩⟩
    have hqV : hV'.fromSpec (hV'.primeIdealOf ⟨y, hyV⟩) ∈ V := by
      rw [hV'.fromSpec_primeIdealOf ⟨y, hyV⟩]
      exact hyV
    refine (RegularityUnderCompletion.isRegular_stalk_iff hV' _ hqV).mp ?_
    rw [hV'.fromSpec_primeIdealOf ⟨y, hyV⟩]
    exact hyreg

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
