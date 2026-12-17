import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.LaurentShear
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.LaurentEvaluation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe u

section

variable {X W : Scheme.{u}} {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X} {pr act : W ⟶ X} {τ : Γ(W, ⊤)ˣ}

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation (pr : W ⟶ X) (τ : Γ(W, ⊤)ˣ) (U : X.affineOpens) :
    LaurentPolynomial Γ(X, U.1) →+* Γ(W, pr ⁻¹ᵁ U.1) :=
  LaurentPolynomial.eval₂ (pr.app U.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ (pr ⁻¹ᵁ U.1))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.projection_appLE_eq (U : X.affineOpens) :
    (pr.appLE U.1 (pr ⁻¹ᵁ U.1) le_rfl).hom = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation pr τ U).comp C := by
  ext a
  simp [Scheme.Hom.appLE, LaurentPolynomial.eval₂_C]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.action_appLE_eq (U : X.affineOpens) (h : act ⁻¹ᵁ U.1 = pr ⁻¹ᵁ U.1)
    (hact : ∀ f : Γ(X, U.1), W.presheaf.map (homOfLE h.ge).op (act.app U.1 f) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation pr τ U (c.coaction U f)) :
    (act.appLE U.1 (pr ⁻¹ᵁ U.1) h.ge).hom = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation pr τ U).comp (c.coaction U) := by
  ext f
  exact hact f

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.iSup_preimage_chart_eq_top (hc : c.IsAdmissible) :
    (⨆ i : {U : X.affineOpens // U ∈ c.charts}, pr ⁻¹ᵁ i.1.1) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  obtain ⟨U, hU, hw⟩ := hc.1 (pr w)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hw⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.projection_smooth (hc : c.IsAdmissible) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ) : Smooth pr := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @Smooth)
    (RingHom.Smooth.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.Smooth.holdsForLocalizationAway).left]
  intro w
  obtain ⟨U, hU, hw⟩ := hc.1 (pr w)
  obtain ⟨h, haff, hbij, -⟩ := hA U hU
  refine ⟨U, ⟨_, haff⟩, hw, le_rfl, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.projection_appLE_eq]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentPolynomial_C_smooth.comp (RingHom.Smooth.of_bijective hbij)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.action_smooth (hc : c.IsAdmissible) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ) : Smooth act := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @Smooth)
    (RingHom.Smooth.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.Smooth.holdsForLocalizationAway).left]
  intro w
  obtain ⟨U, hU, hw⟩ := hc.1 (pr w)
  obtain ⟨h, haff, hbij, hact⟩ := hA U hU
  refine ⟨U, ⟨_, haff⟩, hw, h.ge, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.action_appLE_eq U h hact]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.coaction_smooth (c.coaction U) (hc.2.2.1 U hU) (hc.2.2.2.1 U hU)).comp (RingHom.Smooth.of_bijective hbij)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.projection_isAffineHom (hc : c.IsAdmissible) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ) : IsAffineHom pr := by
  refine isAffineHom_of_forall_exists_isAffineOpen pr fun x => ?_
  obtain ⟨U, hU, hx⟩ := hc.1 x
  exact ⟨U.1, hx, U.2, (hA U hU).2.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.comap_action_eq_comap_projection (hc : c.IsAdmissible) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ) (I : X.IdealSheafData) (hI : c.IsHomogeneousIdeal I) :
    I.comap act = I.comap pr := by
  have hV : ∀ i : {U : X.affineOpens // U ∈ c.charts}, IsAffineOpen (pr ⁻¹ᵁ i.1.1) :=
    fun i => (hA i.1 i.2).2.1
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun i : {U : X.affineOpens // U ∈ c.charts} => (⟨pr ⁻¹ᵁ i.1.1, hV i⟩ : W.affineOpens)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.iSup_preimage_chart_eq_top hc) ?_
  intro i
  obtain ⟨h, haff, hbij, hact⟩ := hA i.1 i.2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine X W act I i.1 ⟨_, hV i⟩ h.ge, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine X W pr I i.1 ⟨_, hV i⟩ le_rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.action_appLE_eq i.1 h hact,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.projection_appLE_eq, ← Ideal.map_map, ← Ideal.map_map,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.map_coaction_eq_map_C (c.coaction i.1) (hc.2.2.1 i.1 i.2) (hc.2.2.2.1 i.1 i.2) _ (hI i.1 i.2)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.action_preimage_support_eq (hc : c.IsAdmissible) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ) (I : X.IdealSheafData) (hI : c.IsHomogeneousIdeal I) :
    act ⁻¹' (I.support : Set X) = pr ⁻¹' (I.support : Set X) := by
  have e := congrArg (fun J : W.IdealSheafData => (J.support : Set W)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.comap_action_eq_comap_projection hc hA I hI)
  simpa only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage] using e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ringKrullDim_sections_le {Y : Scheme.{u}} (U : Y.affineOpens) (n : WithBot ℕ∞)
    (h : ∀ y : Y, ringKrullDim (Y.presheaf.stalk y) ≤ n) : ringKrullDim Γ(Y, U.1) ≤ n := by
  have hU : IsAffineOpen U.1 := U.2
  refine (ringKrullDim_le_iff_height_le _).mpr fun P hP => ?_
  let q : Spec Γ(Y, U.1) := (⟨P, hP⟩ : PrimeSpectrum Γ(Y, U.1))
  set y : U.1 := hU.isoSpec.inv q
  have hy : (hU.primeIdealOf y).asIdeal = P := by
    have e : (hU.isoSpec.inv ≫ hU.isoSpec.hom) q = q := by rw [Iso.inv_hom_id]; rfl
    rw [Scheme.Hom.comp_apply] at e
    exact congrArg PrimeSpectrum.asIdeal e
  let := Y.presheaf.algebra_section_stalk (U := U.1) y
  have := hU.isLocalization_stalk y
  have e := IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf y).asIdeal (Y.presheaf.stalk y.1)
  rw [hy] at e
  exact e ▸ h y.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ringKrullDim_stalk_le_sections {Y : Scheme.{u}} (U : Y.affineOpens) (x : Y) (hx : x ∈ U.1) :
    ringKrullDim (Y.presheaf.stalk x) ≤ ringKrullDim Γ(Y, U.1) := by
  let := Y.presheaf.algebra_section_stalk (U := U.1) ⟨x, hx⟩
  have := U.2.isLocalization_stalk ⟨x, hx⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (U.2.primeIdealOf ⟨x, hx⟩).asIdeal (Y.presheaf.stalk x)]
  exact Ideal.height_le_ringKrullDim_of_isPrime

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.stalk_ringKrullDim_le_succ (hc : c.IsAdmissible) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ) [IsLocallyNoetherian X] (n : ℕ)
    (hn : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ n) (w : W) :
    ringKrullDim (W.presheaf.stalk w) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨U, hU, hw⟩ := hc.1 (pr w)
  obtain ⟨h, haff, hbij, -⟩ := hA U hU
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ringKrullDim_stalk_le_sections ⟨_, haff⟩ w hw).trans ?_
  rw [← ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective _ hbij)]
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ringKrullDim_laurentPolynomial_le (A := Γ(X, U.1))).trans ?_
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ringKrullDim_sections_le U n hn
  push_cast
  gcongr

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.LaurentEvaluation
