import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.EquivariantComparisonMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.LocalWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.RefinementOfStandardOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.HomogeneousBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.StandardOpensRefine
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.EquivariantComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.exists_small_standard_opens {X Y : Scheme.{u}} (cX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y) (ι : Y ⟶ X) (hcX : cX.IsAdmissible) (hcY : cY.IsAdmissible)
    (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant cX cY ι) (U1' : X.affineOpens) (hU1' : U1' ∈ cX.charts) (V' : Y.affineOpens) (hV' : V' ∈ cY.charts)
    (y : Y) (hyV' : y ∈ V'.1) (hy : ι y ∈ U1'.1) :
    ∃ V'' ∈ cY.charts, ∃ U'' ∈ cX.charts, y ∈ V''.1 ∧ V''.1 ≤ V'.1 ∧ V''.1 ≤ ι ⁻¹ᵁ U''.1 ∧ U''.1 ≤ U1'.1 := by
  obtain ⟨V1, hV1, U1, hU1, hyV1, hV1U1⟩ := hH.1 y
  obtain ⟨f, l, hfl, hyf, hfU1'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.exists_homogeneous_basicOpen_in_inter cX hcX U1 U1' hU1 hU1' _ (hV1U1 hyV1) hy
  have hUf : X.affineBasicOpen f ∈ cX.charts := hcX.2.2.2.2.2 U1 hU1 l f hfl
  let f' : Γ(Y, V1.1) := Y.presheaf.map (homOfLE hV1U1).op (ι.app U1.1 f)
  have hf' : f' ∈ cY.weight V1 l := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.weight_pullback cX cY _ hH U1 hU1 V1 hV1 hV1U1 f l hfl
  have hVf : Y.affineBasicOpen f' ∈ cY.charts := hcY.2.2.2.2.2 V1 hV1 l f' hf'
  have hVfe : Y.basicOpen f' = V1.1 ⊓ ι ⁻¹ᵁ X.basicOpen f := by
    rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
  have hyVf : y ∈ Y.basicOpen f' := by rw [hVfe]; exact ⟨hyV1, hyf⟩
  obtain ⟨V2, hV2, hyV2, hV2V, hV2f⟩ := hcY.2.1 V' hV' _ hVf y hyV' hyVf
  refine ⟨V2, hV2, _, hUf, hyV2, hV2V, fun x hx => ?_, hfU1'⟩
  have hx2 := hV2f hx
  change x ∈ Y.basicOpen f' at hx2
  rw [hVfe] at hx2
  exact hx2.2

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.isUpStableUnderEquivariantMaps : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.IsUpStableUnderEquivariantMaps.{u} p := by
  intro Er X0 X Y q cX cY ι f hcX hcY hH hu
  refine ⟨fun y => ?_, fun U0 V hV hle => ?_⟩
  · obtain ⟨U1', hU1', U0, hA, hy, hle⟩ := hu.1 (ι y)
    obtain ⟨V0, hV0, hyV0⟩ := hcY.1 y
    obtain ⟨V'', hV'', U'', -, hyV'', -, hV''U, hU''⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.exists_small_standard_opens cX cY ι hcX hcY hH U1' hU1' V0 hV0 y hyV0 hy
    exact ⟨V'', hV'', U0, hA, hyV'', fun x hx => hle (hU'' (hV''U hx))⟩
  · have key : ∀ (O : Er.EE.Opens) (z : Γ(Er.EE, O)) (hO : V.1 ≤ (ι ≫ f) ⁻¹ᵁ O) (l : ℤ)
        (hO2 : ∀ V2 : X.Opens, V2 ≤ f ⁻¹ᵁ (q ⁻¹ᵁ U0.1) → V2 ≤ f ⁻¹ᵁ O),
        (∀ V2 ∈ cX.charts, ∀ h2 : V2.1 ≤ f ⁻¹ᵁ (q ⁻¹ᵁ U0.1),
          X.presheaf.map (homOfLE (hO2 V2.1 h2)).op (f.app O z) ∈ cX.weight V2 l) →
        Y.presheaf.map (homOfLE hO).op ((ι ≫ f).app O z) ∈ cY.weight V l := by
      intro O z hO l hO2 hw
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.mem_weight_of_local cY hcY V hV _ l fun y hy => ?_
      obtain ⟨U1, hU1, hyU1⟩ := hcX.1 (ι y)
      obtain ⟨U2, hU2, hy2, -, h2U0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.isUp_refine cX hcX f hu U1 hU1 U0 (ι y) hyU1 (hle hy)
      obtain ⟨V'', hV'', U'', hU'', hyV'', hV''V, hV''U, hU''2⟩ :=
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.exists_small_standard_opens cX cY ι hcX hcY hH U2 hU2 V hV y hy hy2
      have hU''0 : U''.1 ≤ f ⁻¹ᵁ (q ⁻¹ᵁ U0.1) := hU''2.trans h2U0
      refine ⟨V'', hV'', hV''V, hyV'', ?_⟩
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.pullback_comp_restrict ι f O z U''.1 (hO2 U''.1 hU''0) V''.1 V.1 hV''U hV''V hO]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.weight_pullback cX cY ι hH U'' hU'' V'' hV'' hV''U _ l (hw U'' hU'' hU''0)
    refine ⟨fun g => key _ (q.app U0.1 g) hle 0 (fun _ h => h) fun V2 hV2 h2 => (hu.2 U0 V2 hV2 h2).1 g,
      key ⊤ Er.T' le_top 1 (fun _ _ => le_top) fun V2 hV2 h2 => (hu.2 U0 V2 hV2 h2).2.1,
      key ⊤ Er.w le_top _ (fun _ _ => le_top) fun V2 hV2 h2 => (hu.2 U0 V2 hV2 h2).2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.comparisonMapEquivariant : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.CoactionTransfersAlongLift.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.comparisonMapEquivariant_of_upComp_of_refinement _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.isUpStableUnderEquivariantMaps _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.standardOpensRefineAlongComparison

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.EquivariantComparison
