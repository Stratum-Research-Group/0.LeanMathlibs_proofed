import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.HomogeneousIdealStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.InitialTowerModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.OpenRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.TransferToModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.InitialVariety
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

section
variable {W : Scheme.{u}} {p : ℕ} [Fact p.Prime] (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {Y0 : Scheme.{u}} (q : Er.EE ⟶ Y0)
  (ρ : W ⟶ Er.EE)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.isHomogeneousIdeal_comap_span_global (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (s : Γ(Er.EE, ⊤)) {m : ℤ} (U0 : Y0.affineOpens) (hQ : IsAffineOpen (q ⁻¹ᵁ U0.1))
    {O : W.affineOpens} (h : O.1 ≤ ρ ⁻¹ᵁ (q ⁻¹ᵁ U0.1))
    (hs : W.presheaf.map (homOfLE (le_top : O.1 ≤ ⊤)).op (ρ.appTop s) ∈ c.weight O m) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.IsHomogeneousIdeal c O (((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).comap ρ).ideal O) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine Er.EE W ρ _ ⟨q ⁻¹ᵁ U0.1, hQ⟩ O h,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, Ideal.map_span, Set.image_singleton]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.isHomogeneousIdeal_span_singleton c O (m := m) ?_
  rw [RingHom.comp_apply]
  exact (congrArg (· ∈ c.weight O m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.appLE_map_global Er ρ (q ⁻¹ᵁ U0.1) O.1 h s)).mpr hs

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.coaction_on_initial_of_torus {p : ℕ} [Fact p.Prime] (hTor : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.TorusCoactionExists.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionOnInitialVariety.{u} p := by
  intro Tr κ E Er q t U hRH
  obtain ⟨-, -, hUp, -, -, -, hRun⟩ := hRH
  have hEr : Er.I = E.I.comap q := hUp.1.2.2.2.1
  obtain ⟨hiso, -, hπ, hTm, -⟩ := hRun
  obtain ⟨c, hc, hcu, hcin⟩ := hTor E Er q t hUp
  have hsurj : ∀ x : Er.EE, x ∈ Set.range U.e0.base := fun x =>
    ⟨(inv U.e0).base x, by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
  have hS : ∀ y : U.X0.V, ∃ O ∈ c.charts, U.e0.base y ∈ O.1 ∧ (O.1 : Set Er.EE) ⊆ Set.range U.e0.base := by
    intro y
    obtain ⟨O, hO, hy⟩ := hc.1 (U.e0.base y)
    exact ⟨O, hO, hy, fun x _ => hsurj x⟩
  let cX := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict U.e0 c
  have hcX : cX.IsAdmissible := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_valid U.e0 c hc hS
  have hcXu : cX.IsWeightedOver Er q U.e0 := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_compatible_comp U.e0 c hc hS Er q (𝟙 _) hcu
    rwa [Category.comp_id] at this
  have hin : ∀ O ∈ cX.charts, ∃ U0 : E.EE.affineOpens, IsAffineOpen (q ⁻¹ᵁ U0.1) ∧
      O.1 ≤ U.e0 ⁻¹ᵁ (q ⁻¹ᵁ U0.1) := by
    intro O hO
    obtain ⟨U0, hQ, hle⟩ := hcin _ hO
    exact ⟨U0, hQ, fun x hx => hle (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.mem_image_of_mem U.e0 hx)⟩
  have hpi : cX.IsHomogeneousIdeal U.X0.π := by
    intro V hV
    obtain ⟨U0, hQ, hle⟩ := hin V hV
    rw [hπ]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.isHomogeneousIdeal_comap_span_global Er q U.e0 cX Er.boundaryFunction U0 hQ hle (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.global_section_mem_weight_zero Er q U.e0 cX hcXu U0 hV hle)
  refine ⟨cX, hcX, hcXu, ⟨hpi, ?_, fun m => ⟨U.X0.π, hpi, ?_⟩⟩, ?_⟩
  · intro V hV
    obtain ⟨U0, hQ, hle⟩ := hin V hV
    rw [hTm]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.isHomogeneousIdeal_comap_span_global Er q U.e0 cX Er.T' U0 hQ hle (hcXu.2 U0 V hV hle).2.1
  · have hu := U.X0.crs.2.2.2.2.2.2.2.2.2.1
    rw [← hu]
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ => Subsingleton.elim n m ▸ hn, fun hx => ⟨m, hx⟩⟩
  · intro V hV
    obtain ⟨U0, hQ, hle⟩ := hin V hV
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.HomogeneousIdealStability.isHomogeneousIdeal_comap_levelIdeal Er U.e0 q E.I hEr cX hcXu κ.N U0 hQ hV hle

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.InitialVariety
