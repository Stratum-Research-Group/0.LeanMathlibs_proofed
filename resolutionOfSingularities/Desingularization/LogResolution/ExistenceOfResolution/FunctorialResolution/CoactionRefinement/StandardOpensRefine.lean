import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.EquivariantComparisonMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.LocalWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.SmallOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.TorsionFreeness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ActionIdentity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ActionMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.HomogeneousBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NormalizedBlowupOfUnitIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.BoundaryFunctionIso
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.StandardOpensRefine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.pullback_weight {X Y B : Scheme.{u}} (cX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y) (ι : Y ⟶ X) (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant cX cY ι)
    (F : X ⟶ B) (O : B.Opens) (Uf : X.affineOpens) (hUf : Uf ∈ cX.charts) (hUO : Uf.1 ≤ F ⁻¹ᵁ O)
    (V2 : Y.affineOpens) (hV2 : V2 ∈ cY.charts) (h : V2.1 ≤ ι ⁻¹ᵁ Uf.1) (s : Γ(B, O)) (l : ℤ)
    (hs : F.appLE O Uf.1 hUO s ∈ cX.weight Uf l) (hh : V2.1 ≤ (ι ≫ F) ⁻¹ᵁ O) :
    (ι ≫ F).appLE O V2.1 hh s ∈ cY.weight V2 l := by
  have e : (ι ≫ F).appLE O V2.1 hh s = ι.appLE Uf.1 V2.1 h (F.appLE O Uf.1 hUO s) := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  rw [e]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.weight_pullback cX cY ι hH Uf hUf V2 hV2 h _ l hs

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.standardOpensRefineAlongComparison : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.StandardOpensRefineAlongComparison.{u} p := by
  intro Tr κ E Er q t U hRH Nu ν hν φ hφ cN hcN hNu cW hcW hWu cY hcY hH W hW V hV y hyV hyW
  have hRH' := hRH
  obtain ⟨-, -, hUp, -, -, -, hRun⟩ := hRH'
  have hP := hUp.1.1
  have hT := hUp.1.2.1
  have hw := hUp.1.2.2.1
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.isIso_restrict_basicOpen_boundaryFunction (Er := Er) hν
  haveI : IsSeparated ν := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.finiteType_quasiCompact_separated_normal_of_normalizedBlowup_unitIdeal hν).2.2.1
  have hs := hRun.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htf : ∀ (V : U.Ifff.subscheme.Opens) (a : Γ(U.Ifff.subscheme, V)),
      U.Ifff.subscheme.presheaf.map (homOfLE le_top).op ((U.Ifff.subschemeι ≫ U.secondTowerToBase).appTop Er.T') * a = 0 →
        a = 0 := by
    intro V a ha
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.torsionFree_of_saturated U.Ifff (U.secondTowerToBase.appTop Er.T') (fun W g hg => ?_) V a ha
    obtain ⟨k, hk⟩ := (hs W _).mp hg
    exact (hs W g).mpr ⟨k + 1, by rw [pow_succ, mul_assoc]; exact hk⟩
  obtain ⟨W1, hW1, U0, -, hyW1, hW1le⟩ := hNu.1 (φ y)
  obtain ⟨W2, hW2, hyW2, hW2W, hW2W1⟩ := hcN.2.1 W hW W1 hW1 (φ y) hyW hyW1
  have hW20 : W2.1 ≤ (ν ≫ Er.I.subschemeι) ⁻¹ᵁ (q ⁻¹ᵁ U0.1) := hW2W1.trans hW1le
  obtain ⟨hN0, hN1, hN2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.weights_of_isUp hT hw cN _ hNu U0 W2 hW2 hW20
  have eq : (ν ≫ Er.I.subschemeι) ≫ q = ν ≫ Er.I.subschemeι ≫ q := Category.assoc _ _ _
  have et : (ν ≫ Er.I.subschemeι) ≫ t = ν ≫ Er.I.subschemeι ≫ t := Category.assoc _ _ _
  obtain ⟨V1, hV1, U1, hU1, hyV1, hV1U1⟩ := hH.1 y
  obtain ⟨U1', hU1', U0', -, hyU1', hU1'le⟩ := hWu.1 (U.Ifff.subschemeι y)
  obtain ⟨f, l, hfl, hyf, hfU1'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.exists_homogeneous_basicOpen_in_inter cW hcW U1 U1' hU1 hU1' _ (hV1U1 hyV1) hyU1'
  let Uf : (U.T2.level κ.L').2.V.affineOpens := (U.T2.level κ.L').2.V.affineBasicOpen f
  have hUf : Uf ∈ cW.charts := hcW.2.2.2.2.2 U1 hU1 l f hfl
  have hUf0 : Uf.1 ≤ U.secondTowerToBase ⁻¹ᵁ (q ⁻¹ᵁ U0'.1) := hfU1'.trans hU1'le
  let f' : Γ(U.Ifff.subscheme, V1.1) :=
    U.Ifff.subscheme.presheaf.map (homOfLE hV1U1).op (U.Ifff.subschemeι.app U1.1 f)
  have hf' : f' ∈ cY.weight V1 l := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.weight_pullback cW cY _ hH U1 hU1 V1 hV1 hV1U1 f l hfl
  let Vf : U.Ifff.subscheme.affineOpens := U.Ifff.subscheme.affineBasicOpen f'
  have hVf : Vf ∈ cY.charts := hcY.2.2.2.2.2 V1 hV1 l f' hf'
  have hVfe : Vf.1 = V1.1 ⊓ U.Ifff.subschemeι ⁻¹ᵁ Uf.1 := by
    change U.Ifff.subscheme.basicOpen f' = _
    rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    rfl
  have hyVf : y ∈ Vf.1 := by rw [hVfe]; exact ⟨hyV1, hyf⟩
  obtain ⟨V2, hV2, hyV2, hV2V, hV2f⟩ := hcY.2.1 V hV Vf hVf y hyV hyVf
  have hV2Uf : V2.1 ≤ U.Ifff.subschemeι ⁻¹ᵁ Uf.1 := fun x hx => by
    have := hV2f hx; rw [hVfe] at this; exact this.2
  have hV20 : V2.1 ≤ (U.Ifff.subschemeι ≫ U.secondTowerToBase) ⁻¹ᵁ (q ⁻¹ᵁ U0'.1) := fun x hx => hUf0 (hV2Uf hx)
  obtain ⟨hW0', hW1', hW2'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.weights_of_isUp hT hw cW U.secondTowerToBase hWu U0' Uf hUf hUf0
  have eYq : U.Ifff.subschemeι ≫ U.secondTowerToBase ≫ q = (U.Ifff.subschemeι ≫ U.secondTowerToBase) ≫ q := (Category.assoc _ _ _).symm
  have eYt : U.Ifff.subschemeι ≫ U.secondTowerToBase ≫ t = (U.Ifff.subschemeι ≫ U.secondTowerToBase) ≫ t := (Category.assoc _ _ _).symm
  have hV0w : ∀ g : Γ(E.EE, U0'.1), ((U.Ifff.subschemeι ≫ U.secondTowerToBase) ≫ q).appLE U0'.1 V2.1 hV20 g ∈ cY.weight V2 0 :=
    fun g => by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_eq_of_eq eYq _ _ hV20]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.pullback_weight cW cY _ hH (U.secondTowerToBase ≫ q) _ Uf hUf hUf0 V2 hV2 hV2Uf g 0 (hW0' g) _
  have hV1w : ((U.Ifff.subschemeι ≫ U.secondTowerToBase) ≫ t).appLE ⊤ V2.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) ∈ cY.weight V2 1 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_eq_of_eq eYt _ _ le_top]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.pullback_weight cW cY _ hH (U.secondTowerToBase ≫ t) ⊤ Uf hUf le_top V2 hV2 hV2Uf _ 1 hW1' _
  have hV2w : ((U.Ifff.subschemeι ≫ U.secondTowerToBase) ≫ t).appLE ⊤ V2.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) ∈ cY.weight V2 (-(Er.r0 : ℤ)) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_eq_of_eq eYt _ _ le_top]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.pullback_weight cW cY _ hH (U.secondTowerToBase ≫ t) ⊤ Uf hUf le_top V2 hV2 hV2Uf _ _ hW2' _
  obtain ⟨F, m, hFm, hyF, hFW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.stable_of_local cY hcY V2 hV2 (φ ⁻¹ᵁ W2.1) (fun y' hy'V hy'W => by
      obtain ⟨g, hgW, hyg⟩ := (show IsAffineOpen V2.1 from V2.2).exists_basicOpen_le ⟨y', hy'W⟩ hy'V
      refine ⟨g, hyg, fun z => ?_⟩
      have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.action_eq hP hT ν φ _ hφ htf cN cY V2 U0' hV20 hV0w hV1w hV2w W2 U0 hW20
        (fun g0 => by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_eq_of_eq eq]; exact hN0 g0)
        (by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_eq_of_eq et]; exact hN1) (by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_eq_of_eq et]; exact hN2) g hgW
      show φ (V2.2.fromSpec (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap cY V2 g)) z)) ∈ W2.1
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.fromSpec_mem W2.2 _) y hyV2 hyW2
  refine ⟨U.Ifff.subscheme.affineBasicOpen F, hcY.2.2.2.2.2 V2 hV2 m F hFm, hyF,
    (U.Ifff.subscheme.basicOpen_le F).trans hV2V, fun x hx => ?_⟩
  exact hW2W (hFW hx)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.StandardOpensRefine
