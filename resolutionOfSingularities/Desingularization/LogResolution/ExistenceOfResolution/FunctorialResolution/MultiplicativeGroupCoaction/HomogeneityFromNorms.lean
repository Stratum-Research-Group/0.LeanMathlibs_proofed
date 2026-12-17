import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ActionHomogeneity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.HomogeneityFromNorms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.mem_weight_of_locally_mem {X : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (W : X.affineOpens) (hW : W ∈ c.charts)
    (f : Γ(X, W.1)) (l : ℤ)
    (h : ∀ x ∈ W.1, ∃ W' ∈ c.charts, x ∈ W'.1 ∧ ∃ hle : W'.1 ≤ W.1, X.presheaf.map (homOfLE hle).op f ∈ c.weight W' l) :
    f ∈ c.weight W l := by
  obtain ⟨-, -, -, -, hres, -⟩ := hc
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.mem_weight_iff]
  ext m
  apply TopCat.Presheaf.section_ext X.sheaf W.1
  intro x hx
  obtain ⟨W', hW', hxW', hle, hf⟩ := h x hx
  change X.presheaf.germ W.1 x hx _ = X.presheaf.germ W.1 x hx _
  rw [← X.presheaf.germ_res_apply (homOfLE hle) x hxW', ← X.presheaf.germ_res_apply (homOfLE hle) x hxW']
  congr 1
  rw [← hres W hW W' hW' hle f m, hf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite]
  split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.tower_boundary_eq_comap {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0}
    {I : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {J K : ∀ j, (T.level j).2.V.IdealSheafData}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) : ∀ j, j ≤ L → (T.level j).2.π = X0.π.comap (T.toBase j)
  | 0, _ => by
    show (T.level 0).2.π = X0.π.comap (𝟙 X0.V)
    rw [Scheme.IdealSheafData.comap_id]; rfl
  | j + 1, hj => by
    rw [(hT j (by omega)).2.2.2.2.2.2.1, tower_boundary_eq_comap hT j (by omega), ← Scheme.IdealSheafData.comap_comp]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.isHomog_span_of_weight_zero {X : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (I : X.IdealSheafData) (s : Γ(X, ⊤))
    (hI : I = Scheme.IdealSheafData.ofIdealTop (Ideal.span {s}))
    (hs : ∀ W ∈ c.charts, X.presheaf.map (homOfLE le_top).op s ∈ c.weight W 0) : c.IsHomogeneousIdeal I := by
  intro W hW g hg l
  subst hI
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton] at hg ⊢
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hg
  rw [map_mul, hs W hW, AddMonoidAlgebra.coeff_mul_single_zero]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.boundary_ideal_homogeneous {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.BoundaryIdealHomogeneous.{u} p := by
  intro Tr κ E Er q t U hR cV hc hUp
  obtain ⟨-, -, hπ0, -, -, -, hT1, -, hMorD, -⟩ := hR.2.2.2.2.2.2
  have hπ : U.firstOpen.π = Scheme.IdealSheafData.ofIdealTop (Ideal.span {U.firstOpenToBase.appTop Er.boundaryFunction}) := by
    rw [hMorD.1.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.tower_boundary_eq_comap hT1 κ.L le_rfl, hπ0, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_ideal_eq_map, Ideal.map_span, Set.image_singleton]
    rfl
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.isHomog_span_of_weight_zero cV _ _ hπ fun W hW => ?_
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.mem_weight_of_locally_mem cV hc W hW _ 0 fun x hx => ?_
  obtain ⟨U', hU', U0, -, hxU', hU'le⟩ := hUp.1 x
  obtain ⟨W', hW', hxW', hW'W, hW'U'⟩ := hc.2.1 W hW U' hU' x hx hxU'
  refine ⟨W', hW', hxW', hW'W, ?_⟩
  obtain ⟨-, hT', hw⟩ := hUp.2 U0 W' hW' (hW'U'.trans hU'le)
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  have e : U.firstOpenToBase.appTop Er.boundaryFunction = U.firstOpenToBase.appTop Er.T' ^ Er.r0 * U.firstOpenToBase.appTop Er.w := by
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction]
  rw [e, map_mul, map_pow]
  have := cV.mul_mem_weight W' (cV.pow_mem_weight W' hT' Er.r0) hw
  convert this using 2
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.centre_ideals_homogeneous_of_norms {p : ℕ} [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CentreIdealNormsAgreeUnderAction.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ActionPullbackEqOfNormsAgree.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.RunIdealsHomogeneous.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.homogeneity_of_action _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.boundary_ideal_homogeneous hN hE

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.HomogeneityFromNorms
