import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.NormalizedBlowupOfFiber
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.AffinePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOnStandardOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.GluingCoactionData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.SectionsOverSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.PullbackLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.RootTorsorMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.SpecLaurentSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.CoactionExistence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

variable {p : ℕ} [Fact p.Prime]

section
variable {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE}
  {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t) {U0 : E.EE.Opens}
  (hA : IsAffineOpen (q ⁻¹ᵁ U0))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.coactionHom : Γ(Er.EE, q ⁻¹ᵁ U0) →+* LaurentPolynomial Γ(Er.EE, q ⁻¹ᵁ U0) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.ringHomOfSpecMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap h hA) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap_preimage h hA)

include h in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.coactionHom_pullback (g : Γ(E.EE, U0)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.coactionHom h hA (q.app U0 g) = (AddMonoidAlgebra.single (0 : ℤ) (q.app U0 g) : LaurentPolynomial Γ(Er.EE, q ⁻¹ᵁ U0)) := by
  have e' : (⊤ : (Spec (CommRingCat.of (LaurentPolynomial Γ(Er.EE, q ⁻¹ᵁ U0)))).Opens) ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA ≫ q) ⁻¹ᵁ U0 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap_comp_projection h hA]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap_preimage h hA
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.coactionHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.ringHomOfSpecMap_app]
  refine (congrArg (Scheme.ΓSpecIso _).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.appLE_congr_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap_comp_projection h hA) U0 ⊤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap_preimage h hA) e' g)).trans ?_
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme_appLE hA e' (q.app U0 g)

include h in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.coactionHom_param : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.coactionHom h hA (Er.EE.presheaf.map (homOfLE le_top).op Er.T') =
    (AddMonoidAlgebra.single (1 : ℤ) (Er.EE.presheaf.map (homOfLE le_top).op Er.T') :
      LaurentPolynomial Γ(Er.EE, q ⁻¹ᵁ U0)) := by
  have e : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap h hA).appTop Er.T' = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA).appTop Er.T' * (Scheme.ΓSpecIso _).inv (LaurentPolynomial.T 1) := by
    conv_lhs => rw [h.2.1]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap_comp_param, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap_coord_zero]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.coactionHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.ringHomOfSpecMap_map_top, e, map_mul, (Scheme.ΓSpecIso _).inv_hom_id_apply,
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA).appTop Er.T' = _ from _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_top_spec_map_fromSpec hA _ Er.T', (Scheme.ΓSpecIso _).inv_hom_id_apply,
    LaurentPolynomial.single_eq_C_mul_T]

include h in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.coactionHom_unit : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.coactionHom h hA (Er.EE.presheaf.map (homOfLE le_top).op Er.w) =
    (AddMonoidAlgebra.single (-(Er.r0 : ℤ)) (Er.EE.presheaf.map (homOfLE le_top).op Er.w) :
      LaurentPolynomial Γ(Er.EE, q ⁻¹ᵁ U0)) := by
  have e : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap h hA).appTop Er.w =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA).appTop Er.w * (Scheme.ΓSpecIso _).inv (LaurentPolynomial.T (-(Er.r0 : ℤ))) := by
    conv_lhs => rw [h.2.2.1]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap_comp_param, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap_coord_one]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.coactionHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.ringHomOfSpecMap_map_top, e, map_mul, (Scheme.ΓSpecIso _).inv_hom_id_apply,
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA).appTop Er.w = _ from _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_top_spec_map_fromSpec hA _ Er.w, (Scheme.ΓSpecIso _).inv_hom_id_apply,
    LaurentPolynomial.single_eq_C_mul_T]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.param_mem_nonZeroDivisors (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (V : Er.EE.Opens) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er (𝟙 Er.EE) V ∈ nonZeroDivisors Γ(Er.EE, V) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.isReduced Er
  have hD : Dense (Er.EE.basicOpen (Scheme.Hom.appTop (𝟙 Er.EE) Er.T') : Set Er.EE) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.dense_basicOpen_of_germ_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.germ_root_ne_zero Er)
  have key : ∀ x : Γ(Er.EE, V), x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er (𝟙 Er.EE) V = 0 → x = 0 := by
    intro x hx
    apply AlgebraicGeometry.eq_zero_of_basicOpen_eq_bot
    have h0 : Er.EE.basicOpen x ⊓ Er.EE.basicOpen (Scheme.Hom.appTop (𝟙 Er.EE) Er.T') = ⊥ := by
      have hb := congrArg Er.EE.basicOpen hx
      rw [Scheme.basicOpen_mul, Scheme.basicOpen_zero] at hb
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection at hb
      rw [Scheme.basicOpen_res] at hb
      rw [← hb, ← inf_assoc, inf_eq_left.mpr (Er.EE.basicOpen_le x)]
    by_contra hne
    obtain ⟨z, hz⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hne
    obtain ⟨w, hw1, hw2⟩ := hD.inter_open_nonempty _ (Er.EE.basicOpen x).2 ⟨z, hz⟩
    have hw : w ∈ (Er.EE.basicOpen x ⊓ Er.EE.basicOpen (Scheme.Hom.appTop (𝟙 Er.EE) Er.T')) := ⟨hw1, hw2⟩
    rw [h0] at hw
    exact hw
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.local_homogeneity_id {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE}
    {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.LocalCoactionHypotheses Er (𝟙 Er.EE) q where
  affine U := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isAffineHom_of_isUpOf h
    exact ⟨U.2.preimage q, U.2.preimage q⟩
  inf_affine := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.inf_isAffineOpen E
  tSection_mem_nonZeroDivisors := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.param_mem_nonZeroDivisors Er
  ringHom_ext := fun U _ _ f g h1 h2 h3 => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.ringHom_ext_of_pullback h U f g h1 h2 h3
  birational U b := ⟨0, b, by rw [pow_zero, one_mul]; rfl⟩
  exists_coaction U := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isAffineHom_of_isUpOf h
    have hA : IsAffineOpen (q ⁻¹ᵁ U.1) := U.2.preimage q
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.coactionHom h hA, fun g => ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.coactionHom_param h hA, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.coactionHom_unit h hA⟩
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.pullbackSection (𝟙 Er.EE) q U ((𝟙 Er.EE) ⁻¹ᵁ (q ⁻¹ᵁ U.1)) le_rfl g = q.app U.1 g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.presheaf_map_self_apply _ _
    rw [e]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.coactionHom_pullback h hA g

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torus_coaction_exists : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.TorusCoactionExists.{u} p := by
  intro E Er q t hU
  have h := hU.1
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isAffineHom_of_isUpOf h
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum Er (𝟙 Er.EE) q, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum_ok (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.local_homogeneity_id h), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionDatum_isUp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.local_homogeneity_id h), ?_⟩
  rintro O ⟨U, s, l, -, hO⟩
  refine ⟨U, U.2.preimage q, ?_⟩
  rw [hO]
  exact Er.EE.basicOpen_le s

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.CoactionExistence
