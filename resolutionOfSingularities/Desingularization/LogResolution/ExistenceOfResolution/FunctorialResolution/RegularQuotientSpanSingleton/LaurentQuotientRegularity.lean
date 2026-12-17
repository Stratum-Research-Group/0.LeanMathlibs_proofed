import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.QuotientEquivalence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.RegularRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.StalkLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotientRegularity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.mem_zeroLocus_singleton_iff {X : Scheme.{u}} (f : Γ(X, ⊤)) (x : X) :
    x ∈ X.zeroLocus (U := ⊤) {f} ↔
      X.presheaf.germ ⊤ x trivial f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe, Scheme.mem_basicOpen_top,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isNoetherianRing_globalSections {X : Scheme.{u}} [IsLocallyNoetherian X] [IsAffine X] : IsNoetherianRing Γ(X, ⊤) :=
  IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩

variable {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isLocallyNoetherian_setup : IsLocallyNoetherian E.EE := by
  have := E.lft
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian E.s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isRegularRing_paramQuotient (U : E.EE.Opens) (hU : IsAffineOpen U) : IsRegularRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ParamQuotient E U) := by
  have : IsAffine U.toScheme := hU
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isLocallyNoetherian_setup E
  have : IsNoetherianRing Γ(U.toScheme, ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isNoetherianRing_globalSections
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isRegularRing_quotient_span_singleton
  intro P hP hTP
  let y := (isAffineOpen_top U.toScheme).fromSpec ⟨P, hP⟩
  obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.exists_stalk_ringEquiv_localization (Y := U.toScheme) ⟨P, hP⟩
  let e1 := (asIso (U.ι.stalkMap y)).commRingCatIsoToRingEquiv
  let φ := e1.trans e
  have hφ : φ (E.EE.presheaf.germ ⊤ (U.ι y) trivial E.T) =
      algebraMap _ (Localization.AtPrime P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.paramSection E U) := by
    change e (U.ι.stalkMap y (E.EE.presheaf.germ ⊤ (U.ι y) trivial E.T)) = _
    rw [U.ι.germ_stalkMap_apply ⊤ y trivial]
    exact he _
  have := E.reg (U.ι y)
  have hreg : IsRegularLocalRing (Localization.AtPrime P) := IsRegularLocalRing.of_ringEquiv φ
  have hmem : U.ι y ∈ E.EE.zeroLocus (U := ⊤) {E.T} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.mem_zeroLocus_singleton_iff, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ringEquiv_mem_maximalIdeal_iff φ, hφ]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).mpr hTP
  refine ⟨hreg, ?_⟩
  rw [← hφ]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.ringEquiv_not_mem_maximalIdeal_sq φ (E.T_param _ hmem)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isRegularRing_laurentQuotient (U : E.EE.Opens) (hU : IsAffineOpen U) : IsRegularRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotient E U) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.isRegularRing_paramQuotient E U hU
  infer_instance

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton.LaurentQuotientRegularity
