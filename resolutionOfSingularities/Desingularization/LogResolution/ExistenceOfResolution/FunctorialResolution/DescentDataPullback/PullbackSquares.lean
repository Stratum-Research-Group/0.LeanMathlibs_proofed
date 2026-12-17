import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.BlowupUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatBaseChangeOfTowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackSquares
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNormalizedBlowup_of_descent {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup D.πb ((D.weightZeroIdeal δ).comap E.I.subschemeι) :=
  by first
    | exact hD.2.2.2.2.2.2.2.2.2.2.2.2
    | exact hD.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isPullback_of_iso_pullback {A B C W : Scheme.{u}} (a : A ⟶ C) (b : B ⟶ C) (q : W ⟶ B) (e : W ≅ pullback a b)
    (he : e.hom ≫ pullback.snd a b = q) : IsPullback (e.hom ≫ pullback.fst a b) q a b := by
  have h1 : IsPullback e.hom q (pullback.snd a b) (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  simpa using h1.paste_horiz (IsPullback.of_hasPullback a b)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.normalized_blowup_pullback_square (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.NormalizedBlowupUnique.{u}) (hNS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange.{u}) {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents}
    {E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {f : E'.EE ⟶ E.EE} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E} {D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E'} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f) (hs : Surjective f)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D) (hD' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E' D') (hJb : D'.weightZeroIdeal δ = (D.weightZeroIdeal δ).comap f) :
    ∃ (fF : E'.I.subscheme ⟶ E.I.subscheme) (g : D'.Fb ⟶ D.Fb),
      IsPullback fF E'.I.subschemeι E.I.subschemeι f ∧ IsPullback g D'.πb D.πb fF ∧ Smooth g ∧ Surjective g := by
  obtain ⟨hsm, -, hI⟩ := hf
  obtain ⟨fF, hsq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.fiber_subscheme_pullback_square f hI
  have hFs : Smooth fF := MorphismProperty.of_isPullback (P := @Smooth) hsq.flip hsm
  have hFu : Surjective fF := MorphismProperty.of_isPullback (P := @Surjective) hsq.flip hs
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_fiber_subscheme E
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_fiber_subscheme E'
  have h1 := hNS _ _ _ D.πb ((D.weightZeroIdeal δ).comap E.I.subschemeι) fF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNormalizedBlowup_of_descent hD)
  have h2 : ((D.weightZeroIdeal δ).comap E.I.subschemeι).comap fF = (D'.weightZeroIdeal δ).comap E'.I.subschemeι := by
    rw [← Scheme.IdealSheafData.comap_comp, hsq.w, Scheme.IdealSheafData.comap_comp, hJb]
  rw [h2] at h1
  obtain ⟨e, he⟩ := hU _ _ _ _ D'.πb _ h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNormalizedBlowup_of_descent hD')
  have hg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isPullback_of_iso_pullback D.πb fF D'.πb e he
  exact ⟨fF, _, hsq, hg, MorphismProperty.of_isPullback (P := @Smooth) hg.flip hFs,
    MorphismProperty.of_isPullback (P := @Surjective) hg.flip hFu⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.pullback_parameter_eq_unit_mul {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {f : E'.EE ⟶ E.EE} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E} {D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E'}
    (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f) {fF : E'.I.subscheme ⟶ E.I.subscheme} {g : D'.Fb ⟶ D.Fb}
    (hsq : IsPullback fF E'.I.subschemeι E.I.subschemeι f) (hg : IsPullback g D'.πb D.πb fF) :
    ∃ u : Γ(D'.Fb, ⊤), IsUnit u ∧ g.appTop D.boundaryFunction = u * D'.boundaryFunction := by
  obtain ⟨-, ⟨v, hv, hfT⟩, -⟩ := hf
  have e1 : g ≫ D.πb ≫ E.I.subschemeι = (D'.πb ≫ E'.I.subschemeι) ≫ f := by
    rw [reassoc_of% hg.w, hsq.w, Category.assoc]
  refine ⟨(D'.πb ≫ E'.I.subschemeι).appTop v, hv.map _, ?_⟩
  have e2 : g.appTop D.boundaryFunction = ((D'.πb ≫ E'.I.subschemeι) ≫ f).appTop E.T := by
    rw [← e1]; rfl
  rw [e2]
  show (D'.πb ≫ E'.I.subschemeι).appTop (f.appTop E.T) = _
  rw [hfT, map_mul]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.thickened_ideal_pullback (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.NormalizedBlowupNoetherian.{u}) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.BlowupQuasiCompact.{u}) (hBF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange.{u}) {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s}
    {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} (Mk : ℕ × ℕ) (R : ∀ V : Scheme.{u}, Γ(V, ⊤) → V.IdealSheafData)
    {E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {f : E'.EE ⟶ E.EE} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E} {D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E'} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D) (hJb : D'.weightZeroIdeal δ = (D.weightZeroIdeal δ).comap f)
    {fF : E'.I.subscheme ⟶ E.I.subscheme} {g : D'.Fb ⟶ D.Fb}
    (hsq : IsPullback fF E'.I.subschemeι E.I.subschemeι f) (hg : IsPullback g D'.πb D.πb fF) [Smooth g]
    (hR : R D'.Fb D'.boundaryFunction = (R D.Fb D.boundaryFunction).comap g)
    {B : Scheme.{u}} (π : B ⟶ D.Fb) (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (R D.Fb D.boundaryFunction))
    {B' : Scheme.{u}} (π' : B' ⟶ D'.Fb) (hπ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π' (R D'.Fb D'.boundaryFunction)) :
    D'.outputIdealAlong δ Mk R π' = (D.outputIdealAlong δ Mk R π).comap f := by
  have hsm : Smooth f := hf.1
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_fiber_subscheme E
  obtain ⟨hFbN, hπbQ⟩ := hN _ _ D.πb _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNormalizedBlowup_of_descent hD)
  have hπQ : QuasiCompact π := hQ _ _ π _ hπ
  have h1 := hBF _ _ _ π (R D.Fb D.boundaryFunction) g hπ
  rw [hR] at hπ'
  obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.blowup_unique_up_to_iso h1 hπ'
  have hG := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isPullback_of_iso_pullback π g π' e he
  generalize e.hom ≫ pullback.fst π g = G at hG
  have hfull : IsPullback G (π' ≫ D'.πb ≫ E'.I.subschemeι) (π ≫ D.πb ≫ E.I.subschemeι) f := by
    simpa only [Category.assoc] using (hG.paste_vert hg).paste_vert hsq
  have hw : G ≫ π = π' ≫ g := hG.w
  have hw2 := hfull.w
  have hA : (D'.weightZeroIdeal δ).comap (π' ≫ D'.πb ≫ E'.I.subschemeι) =
      ((D.weightZeroIdeal δ).comap (π ≫ D.πb ≫ E.I.subschemeι)).comap G := by
    rw [hJb, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hw2]
  have hB : ((R D.Fb D.boundaryFunction).comap g).comap π' = ((R D.Fb D.boundaryFunction).comap π).comap G := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hw]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.outputIdealAlong
  rw [hA, hR, hB, ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul,
    ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ker_comap_of_flat_pullback hfull _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.descent_ideal_comap_of_data_pullback (hData : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.DescentDataCommutesWithPullback.{u} p) (hQC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.DescentMapsQuasiCompact.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.DescentIdealCommutesWithPullback.{u} p := by
  intro Tr hTr κ δ E E' f D D' hE hE' hf hs hD hD'
  obtain ⟨h, hY, hNu, hF, hLL, hIS⟩ := hData Tr hTr κ δ E E' f D D' hE hE' hf hs hD hD'
  obtain ⟨hq1, hq2⟩ := hQC Tr hTr κ δ E D hE hD
  have hsm : Smooth f := hf.1
  have hfl : Flat h := MorphismProperty.of_isPullback (P := @Flat) hNu.flip inferInstance
  have hJp : D'.pushforwardProductIdeal δ = (D.pushforwardProductIdeal δ).comap h := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.pushforwardProductIdeal
    rw [hLL, ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ker_comap_of_flat_pullback hF _
  have hJs : D'.pushforwardWeightedIdeal δ = (D.pushforwardWeightedIdeal δ).comap h := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.pushforwardWeightedIdeal
    rw [hJp, hIS, ← Scheme.IdealSheafData.comap_comp, ← hF.w, Scheme.IdealSheafData.comap_comp,
      ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ker_comap_of_flat_pullback hF _
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.weightZeroIdeal
  rw [hJs, ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ker_comap_of_flat_pullback hNu _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackSquares
