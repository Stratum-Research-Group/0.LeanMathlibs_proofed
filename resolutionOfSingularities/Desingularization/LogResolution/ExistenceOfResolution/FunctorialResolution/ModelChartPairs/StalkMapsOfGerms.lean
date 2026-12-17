import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ChartAlgebras
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ChartImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ChartOfOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.StalkMapsOfGerms
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.stalkMap_germ_image {X Z : Scheme.{u}} (c : X ⟶ Z) [IsOpenImmersion c] (U' : X.Opens) (x : X) (hx : x ∈ U')
    (hcx : c.base x ∈ c ''ᵁ U') (a : Γ(Z, c ''ᵁ U')) :
    c.stalkMap x (Z.presheaf.germ (c ''ᵁ U') (c.base x) hcx a) =
      X.presheaf.germ U' x hx ((c.appIso U').hom a) := by
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appIso_hom, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.stalkMap_germ_congr {X Z : Scheme.{u}} (h h' : X ⟶ Z) (e : h = h') (V : Z.Opens) (x : X)
    (hx : h.base x ∈ V) (hx' : h'.base x ∈ V) (t : Γ(Z, V)) :
    h.stalkMap x (Z.presheaf.germ V (h.base x) hx t) = h'.stalkMap x (Z.presheaf.germ V (h'.base x) hx' t) := by
  subst e; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.modelChartPairExists (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.ModelChartPairExists.{u} p := by
  intro Y YB I IB ρ UB _ _ Kf _ _ _ MB MV hC hNB hNV χ χB hχ hχB hD hDB hR hRB hI hIB Φ f hf1 hf2
  obtain ⟨y0⟩ : Nonempty (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p})))
  set yB := (Spec.map (CommRingCat.ofHom f)).base y0 with hyB
  set c := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen (ρ ⁻¹ᵁ UB) χ hR with hc
  set cB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen UB χB hRB with hcB
  set g : (ρ ⁻¹ᵁ UB).toScheme ⟶ UB.toScheme := ρ ∣_ UB with hg
  have sq : c ≫ g = Spec.map (CommRingCat.ofHom f) ≫ cB := by
    rw [← cancel_mono UB.ι, Category.assoc, Category.assoc, hg, morphismRestrict_ι, hcB, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen_comp_ι, ← Category.assoc,
      hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartToOpen_comp_ι, hf2]
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra (ρ ⁻¹ᵁ UB) χ hR MV y0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap (ρ ⁻¹ᵁ UB) χ hR MV y0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra UB χB hRB MB yB, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap UB χB hRB MB yB,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra_isChart _ χ hR MV y0 hNV, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.spec_chartAlgebra_subset _ χ hR MV y0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap_surjective _ χ hR MV y0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap_ker _ χ hR MV y0, ?_,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra_isChart UB χB hRB MB yB hNB, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.spec_chartAlgebra_subset UB χB hRB MB yB, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap_surjective UB χB hRB MB yB, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap_ker UB χB hRB MB yB,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra_ideal_eq_span UB χB hRB MB yB IB hIB, ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebra_ideal_eq_span _ χ hR MV y0 I hI
  · intro sB
    set x := c.base y0 with hx
    have hxV : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage (ρ ⁻¹ᵁ UB) χ hR := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.mem_chartImage _ χ hR y0
    have hgx : g.base x = cB.base yB := congrArg (fun k : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) ⟶ UB.toScheme =>
      k.base y0) sq
    have hxB : g.base x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage UB χB hRB := by rw [hgx]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.mem_chartImage UB χB hRB yB
    set t1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.toChartImageSections (ρ ⁻¹ᵁ UB) χ hR (Ideal.Quotient.mk _ (Φ sB)) with ht1
    set t2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.toChartImageSections UB χB hRB (Ideal.Quotient.mk _ sB) with ht2
    have hgerm : (ρ ⁻¹ᵁ UB).toScheme.presheaf.germ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage (ρ ⁻¹ᵁ UB) χ hR) x hxV t1 =
        g.stalkMap x (UB.toScheme.presheaf.germ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage UB χB hRB) (g.base x) hxB t2) := by
      apply (ConcreteCategory.bijective_of_isIso (c.stalkMap y0)).1
      have hy0 : y0 ∈ (⊤ : (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).Opens) := by simp
      have hyB0 : yB ∈ (⊤ : (Spec (CommRingCat.of (χB.S ⧸ Ideal.span {χB.C.equation p}))).Opens) := by simp
      have hxB' : (Spec.map (CommRingCat.ofHom f) ≫ cB).base y0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage UB χB hRB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.mem_chartImage UB χB hRB yB
      have e1 : (c.appIso ⊤).hom.hom t1 =
          (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv.hom (Ideal.Quotient.mk _ (Φ sB)) := by
        show (c.appIso ⊤).hom.hom ((c.appIso ⊤).inv.hom ((Scheme.ΓSpecIso _).inv.hom _)) = _
        rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
      have e2 : (cB.appIso ⊤).hom.hom t2 =
          (Scheme.ΓSpecIso (CommRingCat.of (χB.S ⧸ Ideal.span {χB.C.equation p}))).inv.hom (Ideal.Quotient.mk _ sB) := by
        show (cB.appIso ⊤).hom.hom ((cB.appIso ⊤).inv.hom ((Scheme.ΓSpecIso _).inv.hom _)) = _
        rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
      have hn := congrArg (fun φ => φ.hom (Ideal.Quotient.mk (Ideal.span {χB.C.equation p}) sB))
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f))
      dsimp only at hn
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hn
      have hf1' : f (Ideal.Quotient.mk _ sB) = Ideal.Quotient.mk _ (Φ sB) := RingHom.congr_fun hf1 sB
      have L : c.stalkMap y0 ((ρ ⁻¹ᵁ UB).toScheme.presheaf.germ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage (ρ ⁻¹ᵁ UB) χ hR) x hxV t1) =
          (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.germ ⊤ y0 hy0
            ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv.hom (Ideal.Quotient.mk _ (Φ sB))) := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.stalkMap_germ_image c ⊤ y0 hy0 hxV t1, e1]
      have h1 : ∀ z, c.stalkMap y0 (g.stalkMap x z) = (c ≫ g).stalkMap y0 z := fun z => by
        rw [Scheme.Hom.stalkMap_comp]; rfl
      have Rr : c.stalkMap y0 (g.stalkMap x (UB.toScheme.presheaf.germ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage UB χB hRB) (g.base x) hxB t2)) =
          (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.germ ⊤ y0 hy0
            ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).inv.hom (Ideal.Quotient.mk _ (Φ sB))) := by
        rw [h1]
        refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.stalkMap_germ_congr (c ≫ g) (Spec.map (CommRingCat.ofHom f) ≫ cB) sq _ y0 hxB hxB' t2).trans ?_
        have h3 : ∀ z, (Spec.map (CommRingCat.ofHom f) ≫ cB).stalkMap y0 z =
            (Spec.map (CommRingCat.ofHom f)).stalkMap y0 (cB.stalkMap yB z) := fun z => by
          rw [Scheme.Hom.stalkMap_comp]; rfl
        refine (h3 _).trans ?_
        have h4 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.stalkMap_germ_image cB ⊤ yB hyB0 hxB' t2
        erw [h4, e2, Scheme.Hom.germ_stalkMap_apply]
        rw [← hf1']
        erw [← hn]
        rfl
      rw [L, Rr]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap_val, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartAlgebraMap_val, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.stalkToField_germ MV (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage (ρ ⁻¹ᵁ UB) χ hR) x hxV, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.stalkToField_germ MB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.chartImage UB χB hRB) (g.base x) hxB]
    show MV.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom _) = MB.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField (g.base x)).hom _)
    rw [hgerm]
    exact hC x _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelChartPairs.StalkMapsOfGerms
