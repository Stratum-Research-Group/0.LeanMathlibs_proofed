import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.OpenImmersionStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.PullbackIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EffectiveCartierPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularStalkImageSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StrictNormalCrossingsRegularitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltPointsLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.GoodPullback
open AlgebraicGeometry CategoryTheory

universe u

section

section

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.isNoetherianRing_intLocalizationAtPrime

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.germ_ne_zero_of_mem_nonZeroDivisors {X : Scheme.{u}} (U : X.affineOpens) {x : X} (hx : x ∈ (U : X.Opens)) {f : Γ(X, (U : X.Opens))}
    (hf : f ∈ nonZeroDivisors Γ(X, (U : X.Opens))) : (X.presheaf.germ (U : X.Opens) x hx).hom f ≠ 0 := by
  let _ : Algebra Γ(X, (U : X.Opens)) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (U := (U : X.Opens)) ⟨x, hx⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (U.2.primeIdealOf ⟨x, hx⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨x, hx⟩
  intro h0
  have h0' : algebraMap Γ(X, (U : X.Opens)) (X.presheaf.stalk x) f = 0 := h0
  obtain ⟨⟨s, hs⟩, hsf⟩ := (IsLocalization.map_eq_zero_iff (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) f).1 h0'
  have hs0 : s = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff hf).1 hsf
  exact hs (hs0 ▸ Ideal.zero_mem _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.good_pullback_at_point {p : ℕ} [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.SncOfPrincipalBoundary.{u} (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s)
    {SB : Scheme.{u}} [IsIntegral SB] (W : X.V.Opens) [IsIntegral W] {Kf : Type u} [Field Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel SB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel W (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (ν : W.toScheme ⟶ SB) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MB MV ν) (I : SB.IdealSheafData)
    (hI : I.comap ν = X.π.comap W.ι) (x : W.toScheme) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLogRegular (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback MB.pointSpace (MB.idealOfSheaf I)) (MV.point x) := by
  obtain ⟨-, -, -, -, hreg, -, -, -, hcl, hun, hgood⟩ := X.crs
  have hsupp : ∀ x' : W.toScheme, x' ∈ ((I.comap ν).support : Set W.toScheme) ↔ W.ι.base x' ∈ (X.π.support : Set X.V) := by
    intro x'; rw [hI, Scheme.IdealSheafData.support_comap]; rfl
  by_cases hz : W.ι.base x ∈ (X.π.support : Set X.V)
  · obtain ⟨hr0, m, z, hspan, hdim, hσ, ⟨U₀, f₀, hxU₀, hnzd, hU₀⟩, -⟩ := hgood _ hz
    have hGL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsSimpleNormalCrossingAt W.toScheme (fun n => W.ι.base ⁻¹' X.B n) x :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.isGoodAtPoint_of_isOpenImmersion W.ι X.B x ⟨hr0, m, z, hspan, hdim, hσ⟩
    obtain ⟨V, hV, U₁, hxU₁, e₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.exists_affineOpens_le_preimage ν x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUle⟩ := W.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ ((U₁ : W.toScheme.Opens) ⊓ W.ι ⁻¹ᵁ (U₀ : X.V.Opens) : W.toScheme.Opens) from ⟨hxU₁, hxU₀⟩)
      ((U₁ : W.toScheme.Opens) ⊓ W.ι ⁻¹ᵁ (U₀ : X.V.Opens)).isOpen
    let Ua : W.toScheme.affineOpens := ⟨U, hU⟩
    have e : (Ua : W.toScheme.Opens) ≤ ν ⁻¹ᵁ (V : SB.Opens) := fun y hy => e₁ (hUle hy).1
    have e' : (Ua : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ (U₀ : X.V.Opens) := fun y hy => (hUle hy).2
    set f := (W.ι.appLE (U₀ : X.V.Opens) (Ua : W.toScheme.Opens) e').hom f₀ with hfdef
    have hf : (I.comap ν).ideal Ua = Ideal.span {f} := by
      rw [hI, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_span_image X.π W.ι U₀ Ua e' {f₀} hU₀, Set.image_singleton]
    have hπ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.pullback_ideal_eq_span_germ MB MV ν hC I x V hV Ua hxU e f hf
    have hgerm : (W.toScheme.presheaf.germ (Ua : W.toScheme.Opens) x hxU).hom f =
        (W.ι.stalkMap x).hom ((X.V.presheaf.germ (U₀ : X.V.Opens) (W.ι.base x) hxU₀).hom f₀) := by
      rw [hfdef, Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply,
        TopCat.Presheaf.germ_res_apply]
    have hfne : f ≠ 0 := by
      intro h0
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.germ_ne_zero_of_mem_nonZeroDivisors U₀ hxU₀ hnzd
      rw [h0, map_zero] at hgerm
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.stalkEquivOfOpenImmersion W.ι x).injective (by rw [map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.stalkEquivOfOpenImmersion_apply]; exact hgerm.symm)
    have hnz : f ∈ nonZeroDivisors Γ(W.toScheme, (Ua : W.toScheme.Opens)) := by
      have : Nonempty (Ua : W.toScheme.Opens) := ⟨⟨x, hxU⟩⟩
      exact mem_nonZeroDivisors_of_ne_zero hfne
    have hunit : ∀ (x' : W.toScheme) (h : x' ⤳ x),
        (¬ IsUnit (W.toScheme.presheaf.stalkSpecializes h (W.toScheme.presheaf.germ Ua.1 x hxU f)) ↔
          ∃ n, x ∈ W.ι.base ⁻¹' X.B n ∧ x' ∈ W.ι.base ⁻¹' X.B n) := by
      intro x' h
      have hx' : x' ∈ (Ua : W.toScheme.Opens) := h.mem_open (Ua : W.toScheme.Opens).isOpen hxU
      rw [show (W.toScheme.presheaf.stalkSpecializes h).hom ((W.toScheme.presheaf.germ Ua.1 x hxU).hom f) =
          (W.toScheme.presheaf.germ Ua.1 x' hx').hom f by
        rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]]
      rw [← Scheme.mem_basicOpen _ _ _ hx']
      have h1 : x' ∉ W.toScheme.basicOpen f ↔ x' ∈ ((I.comap ν).support : Set W.toScheme) := by
        change _ ↔ x' ∈ (I.comap ν).support
        rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := Ua) hx', hf, Scheme.zeroLocus_span,
          Scheme.zeroLocus_singleton]
        rfl
      rw [h1, hsupp, ← hun, Set.mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, (W.ι.base.hom.map_specializes h).mem_closed (hcl n) hn, hn⟩
      · rintro ⟨n, -, hn⟩
        exact ⟨n, hn⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isLogRegular_of_isStrictNormalCrossingsPrincipal (hS Kf W.toScheme MV (fun n => W.ι.base ⁻¹' X.B n) x hGL Ua f hxU hnz hunit _ hπ)
  · have := hreg (W.ι.base x)
    have hr : IsRegularLocalRing (W.toScheme.presheaf.stalk x) :=
      IsRegularLocalRing.of_ringEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.stalkEquivOfOpenImmersion W.ι x)
    have : IsRegularLocalRing (MV.point x) := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.stalk_isRegular_iff_image (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) Kf W.toScheme MV x).1.1 hr
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogRegularFrames.isLogRegular_of_one_mem _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.one_mem_pullback_ideal_of_not_mem_support MB MV ν hC I x (by rwa [hsupp]))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.GoodPullback
