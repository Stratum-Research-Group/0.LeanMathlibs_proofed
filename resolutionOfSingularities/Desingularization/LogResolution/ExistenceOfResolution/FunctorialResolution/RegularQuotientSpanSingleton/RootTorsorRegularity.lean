import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotientRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ParameterRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.QuotientEquivalence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.StalkLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularOfQuotientSpanSingleton
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.RootTorsorRegularity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

variable {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (r0 : ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsor_regular_at (h1 : 1 ≤ r0) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0) (hx : x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).zeroLocus (U := ⊤) {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0}) :
    IsRegularLocalRing ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).presheaf.stalk x) ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).presheaf.germ ⊤ x trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0) ∉
        (IsLocalRing.maximalIdeal ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).presheaf.stalk x)) ^ 2 := by
  have hnzd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsor_regular_and_param_not_mem_sq E r0 h1 x hx
  have hτm := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.mem_zeroLocus_singleton_iff _ _).mp hx
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    E.EE.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E r0) x)) isOpen_univ
  have hxV : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U := hyU
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isLocallyNoetherian_rootTorsor E r0
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection_isAffineHom E r0
  have hVa : IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U) := hU.preimage (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorProjection E r0)
  have : IsAffine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U).toScheme := hVa
  have : IsNoetherianRing Γ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U).toScheme, ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isNoetherianRing_globalSections
  obtain ⟨x', rfl⟩ : ∃ x' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U).toScheme, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U).ι x' = x := ⟨⟨x, hxV⟩, rfl⟩
  obtain ⟨P, rfl⟩ : ∃ P, (isAffineOpen_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U).toScheme).fromSpec P = x' :=
    ⟨_, (isAffineOpen_top _).fromSpec_primeIdealOf ⟨x', trivial⟩⟩
  have hPp : P.asIdeal.IsPrime := P.isPrime
  obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.exists_stalk_ringEquiv_localization (Y := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U).toScheme) P
  let e1 := (asIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U).ι.stalkMap ((isAffineOpen_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U).toScheme).fromSpec P))).commRingCatIsoToRingEquiv
  let ψ := e1.trans e
  have hτ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U).ι.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.preimageToRootTorsor, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hψ : ψ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).presheaf.germ ⊤ _ trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0)) =
      algebraMap _ (Localization.AtPrime P.asIdeal) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U) := by
    change e ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U).ι.stalkMap _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).presheaf.germ ⊤ _ trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0))) = _
    rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U).ι.germ_stalkMap_apply ⊤ _ trivial, ← hτ]
    exact he _
  have htL : algebraMap _ (Localization.AtPrime P.asIdeal) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U) ∈
      maximalIdeal (Localization.AtPrime P.asIdeal) := by
    rw [← hψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ringEquiv_mem_maximalIdeal_iff]; exact hτm
  have hregL : IsSMulRegular (Localization.AtPrime P.asIdeal)
      (algebraMap _ (Localization.AtPrime P.asIdeal) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U)) := by
    rw [← hψ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isSMulRegular_ringEquiv ψ hnzd
  have hτP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U ∈ P.asIdeal :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P.asIdeal) P.asIdeal _).mp htL
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U})) ≤ P.asIdeal := by
    rw [Ideal.mk_ker]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hτP)
  have hQ : (P.asIdeal.map (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U}))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hcomap : (P.asIdeal.map (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U}))).comap
      (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U})) = P.asIdeal := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.mpr hker]
  obtain ⟨f⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.nonempty_localization_quotient_ringEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U) P.asIdeal _ hcomap
  obtain ⟨g⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.nonempty_quotient_ringEquiv_laurentQuotient E r0 U hU h1
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isRegularRing_laurentQuotient E U hU
  have : IsRegularRing (Γ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsorPreimage E r0 U).toScheme, ⊤) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U}) :=
    IsRegularRing.of_ringEquiv g.symm
  have hqreg := IsRegularLocalRing.of_ringEquiv f.symm
  have : IsLocalRing (Localization.AtPrime P.asIdeal ⧸
      Ideal.span {algebraMap _ (Localization.AtPrime P.asIdeal) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootCoordinate E r0 U)}) := hqreg.toIsLocalRing
  obtain ⟨hL, hL2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isRegularLocalRing_of_quotient_span_singleton htL hregL hqreg
  refine ⟨IsRegularLocalRing.of_ringEquiv ψ.symm, ?_⟩
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ringEquiv_not_mem_maximalIdeal_sq ψ.symm hL2
  rwa [← hψ, RingEquiv.symm_apply_apply] at h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsor_regular_on_param_zero : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorRegularOnParamZero.{u} p := fun E r0 h1 x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.rootTorsor_regular_at E r0 h1 x hx

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.RootTorsorRegularity
