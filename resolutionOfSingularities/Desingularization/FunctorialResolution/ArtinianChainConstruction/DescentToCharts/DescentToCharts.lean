import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.ChartLocalizations
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartsToFractions
import Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentOfLifts
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ElementRepresentations
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FiniteGeneration.FiniteGeneration
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.FractionRings
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.BlowupChartFiniteness.FiniteGeneration
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.NormalizedChartCompatibility.WeightedFittingIdeals
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.TorusInvariantDescent.ChartCoaction
import Desingularization.FunctorialResolution.TorusInvariantDescent.PsiIdealDescent
import Desingularization.FunctorialResolution.TorusInvariantDescent.PsiNormTorusBound
import Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation
import Desingularization.FunctorialResolution.ValuativeIdealBounds.LiftAndDescent
import Desingularization.FunctorialResolution.ValuativeIdealBounds.NonZeroDivisorsAndSpans
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentToCharts.DescentToCharts
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentToCharts.hasFractions_generatedAlgebra_of_reesDatum {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) {mc : ℕ}
    {cc : Fin mc → K} (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (b : K) (hb : IsUnit b) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.HasFractions (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc b) :=
  hR.2.2.2.2.1.elim fun _ hu => hR.2.2.2.2.2.1.elim fun _ hg =>
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.hasFractions_centreAlgebra hspan b hb hu.1 hu.2 hg.1 hg.2 hR.2.2.2.2.2.2.2.2

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentToCharts.generatedAlgebra_fg (k : Type u) [Field k] [PerfectField k] [Algebra k A] (hft : Algebra.FiniteType k A)
    (hred : IsReduced A) {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) {mc : ℕ}
    (cc : Fin mc → K) (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (b : K) (hb : IsUnit b) :
    (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b).FG := by
  have : IsArtinianRing K := hR.1
  exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.integralClosure_fg_of_finiteType_perfectField k A K hft hred hR.2.1 (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc b) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra_fg cc b) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.isLocalization_of_hasFractions _ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentToCharts.hasFractions_generatedAlgebra_of_reesDatum hR hspan b hb))
    (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc b) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra_fg cc b) le_rfl

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentToCharts.normalizedBlowup_fg_of_reduced (k : Type u) [Field k] [PerfectField k] [Algebra k A] (hft : Algebra.FiniteType k A)
    (hred : IsReduced A) {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) {mc : ℕ}
    (cc : Fin mc → K) (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (b : K) (hb : IsUnit b)
    (I : Ideal (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) b)) (g' : K) :
    (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b : Set K)
      ((fun y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) b => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb (y : Localization.Away b)) '' (I : Set _)) g').FG := by
  classical
  have : IsArtinianRing K := hR.1
  let 𝔟 := 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)
  let τ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b →+* _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b := (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions 𝔟 b hb).codRestrict _ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.chartEmbedding_mem 𝔟 b hb cc hspan)
  have hτ : Function.Surjective τ := fun z =>
    (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.mem_range_chartEmbedding_of_mem 𝔟 b hb cc hspan z.2).elim fun r hr => ⟨r, Subtype.ext hr⟩
  have hXfg := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentToCharts.generatedAlgebra_fg k hft hred hR cc hspan b hb
  have := _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.isNoetherianRing_of_fg k hft _ hXfg
  obtain ⟨F', hF'⟩ := (IsNoetherian.noetherian (I.map τ) : (I.map τ).FG)
  have hF'G : ∀ f ∈ F', ∃ y ∈ I, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions 𝔟 b hb y = (f : K) := fun f hf => by
    have : f ∈ I.map τ := by rw [← hF']; exact Submodule.subset_span hf
    obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective τ hτ).1 this
    exact ⟨y, hy, congrArg Subtype.val e⟩
  have hEq := _root_.Desingularization.FunctorialResolution.BlowupChartFiniteness.adjoin_union_mul_inverse_eq (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b)
    ((fun y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 b => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions b hb (y : Localization.Away b)) '' (I : Set _))
    (Subtype.val '' (F' : Set (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b))) g'
    (by rintro _ ⟨f, hf, rfl⟩; obtain ⟨y, hy, e⟩ := hF'G f hf; exact ⟨y, hy, e⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩
      have hG : τ y ∈ I.map τ := Ideal.mem_map_of_mem τ hy
      rw [← hF'] at hG
      exact (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.mem_span_image_val_iff _ _ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.chartEmbedding_mem 𝔟 b hb cc hspan y)).2 hG)
  have hR₂ : (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b : Set K) ∪
      (fun n => n * Ring.inverse g') '' (Subtype.val '' (F' : Set (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b))))).FG :=
    _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.adjoin_union_finite_fg (by rw [Algebra.adjoin_eq]; exact hXfg) ((F'.finite_toSet.image _).image _)
  have key : ∀ R : Subalgebra A K, R = Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b : Set K) ∪
      (fun n => n * Ring.inverse g') '' (Subtype.val '' (F' : Set (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc b)))) →
      ((integralClosure R K).restrictScalars A).FG := by
    rintro R rfl
    exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.integralClosure_fg_of_finiteType_perfectField k A K hft hred hR.2.1 (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra (A := A) cc b) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.centreAlgebra_fg cc b)
      (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.isLocalization_of_hasFractions _ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentToCharts.hasFractions_generatedAlgebra_of_reesDatum hR hspan b hb)) _ hR₂
      (fun x hx => Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FractionRings.adjoin_le_integralClosureOfBlowupAlgebra (A := A) _ _ _ hx)))
  exact key _ hEq

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentToCharts.exists_descent_map {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hE : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.EmbeddingRelationOfLift.{u})
    (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS) {mc : ℕ} (cc : Fin mc → K)
    (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) {c c' : K} (hc : c ∈ Q.piece (0 + 1, 0))
    (hc' : c' ∈ Q.piece (0, 0 + 1)) (hc𝔈 : c ∈ 𝔈) (hc'𝔈 : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (hu : IsUnit (c * c'))
    (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc') (hXX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ)
    (I : Ideal (Q.Chart hc hc')) (g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'))
    (hgU : IsUnit (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') hu g)) :
    ∃ θ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedBlowupChartAlgebra (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') hu cc g (Ideal.comap ρ I) →+* _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g),
      (∀ h : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedBlowupChartAlgebra (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') hu cc g (Ideal.comap ρ I),
        _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g))).comp (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')))
          (h : K) (θ h)) ∧
      ∀ y ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g, ∃ h : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedBlowupChartAlgebra (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') hu cc g (Ideal.comap ρ I),
        ((θ h : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) : Localization.Away (ρ g)) = Localization.awayMap ρ g y := by
  have hbB : c * c' ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := Submodule.mul_mem_mul hc𝔈 hc'𝔈
  let e₀ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g →+* _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedBlowupChartAlgebra (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') hu cc g (Ideal.comap ρ I) :=
    ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') hu g hgU).comp
      (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g).val.toRingHom).codRestrict _
      (fun y => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_mem (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') hu cc hspan g hgU _ y.1 y.2)
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun y z h => Subtype.val_injective
      (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_injective (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') hu g hgU (congrArg Subtype.val h)), fun x => ?_⟩
    obtain ⟨y, hy, hyx⟩ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartLocalizations.localizedChartMap_surjOn (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') hu cc hspan g hgU _ x.1 x.2
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  let eX := RingEquiv.ofBijective e₀ he₀
  let aw : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g →+* _root_.Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) :=
    ((Localization.awayMap ρ g).comp (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g).val.toRingHom).codRestrict _
      (fun y => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.awayMap_mem_normalizedBlowupChartSubalgebra ρ I g y.1 y.2)
  refine ⟨aw.comp eX.symm.toRingHom, fun h ν xa xb ha hb hrel => ?_, fun y hy => ⟨eX ⟨y, hy⟩, ?_⟩⟩
  · have hψy : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayNormalizedBlowupChartToFractions (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') hu g hgU
        ((eX.symm h : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart _ g) : Localization.Away g) = h :=
      congrArg Subtype.val (eX.apply_symm_apply h)
    apply Subtype.ext
    exact hE A K Q 𝔈 IS c c' hc hc' hR.2.2.1 hbB hu ρ hXX g hgU
      ((eX.symm h : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart _ g) : Localization.Away g) ν xa xb ha hb (by rw [← hrel, ← hψy]; rfl)
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
    rfl

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentToCharts.descent_of_equivariant_map {k : Type u} [Field k] [Algebra k A] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)]
    (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)
    {R : Type u} [CommRing R] [Algebra k R] (toR : Q.bigradedAlgebra →+* R) (Tch : R)
    (γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)) (hγ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.IsTorusCoaction γ) (U₁ U₂ : Rˣ)
    (hU₁ : γ U₁ = single (1, 0) (U₁ : R)) (hU₂ : γ U₂ = single (0, 1) (U₂ : R))
    (X : Subalgebra A K) [IsNoetherianRing X] (θ : X →+* R) (hθ : ∀ h : X, _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation toR (h : K) (θ h))
    (hdesc : ∀ w : R, γ w = single 0 w → ∃ h : X, θ h = w)
    (hL : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
      (P₀ : X →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), S.IsGoodPoint P t → _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀ →
      ∃ η : R →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ, (∀ x, P.eval x = η (toR x)) ∧ η Tch = t)
    (htor : ∀ φ ∈ _root_.Desingularization.FunctorialResolution.jetIdealSet S Ach J d toR Tch, ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), S.IsGoodPoint P t → ∀ (η : R →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), (∀ x, P.eval x = η (toR x)) →
      η Tch = t → ∀ (i₀ : ι) (y₀ : Ach i₀ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y₀ ⟨_, hv⟩ = S.basePointCoordinates P t v) →
      ∀ ν : ℤ × ℤ, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η ((γ φ).coeff ν)) ≤
        _root_.Desingularization.FunctorialResolution.setNorm y₀ {z : Ach i₀ | (z : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d) :
    ∃ G : Finset X, (∀ h ∈ G, (h : K) ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d X) ∧
      ∀ φ ∈ _root_.Desingularization.FunctorialResolution.jetIdealSet S Ach J d toR Tch, φ ∈ Ideal.span {r : R | ∃ h ∈ G, _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation toR (h : K) r} := by
  classical
  obtain ⟨G₀, hG₀⟩ := (IsNoetherian.noetherian (_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.boundedValuationSetIdeal S Ach J d X) : (_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.boundedValuationSetIdeal S Ach J d X).FG)
  refine ⟨G₀, fun h hh => ?_, fun φ hφ => ?_⟩
  · have : h ∈ _root_.Desingularization.FunctorialResolution.TorusInvariantDescent.boundedValuationSetIdeal S Ach J d X := hG₀ ▸ Ideal.subset_span hh
    exact this
  set Sp := Ideal.span {r : R | ∃ h ∈ G₀, _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation toR (h : K) r}
  have hθSp : ∀ h ∈ _root_.Desingularization.FunctorialResolution.TorusInvariantDescent.boundedValuationSetIdeal S Ach J d X, θ h ∈ Sp := by
    intro h hh
    rw [← hG₀] at hh
    have := Ideal.mem_map_of_mem θ hh
    rw [Ideal.map_span] at this
    refine Ideal.span_mono ?_ this
    rintro _ ⟨h', hh', rfl⟩
    exact ⟨h', hh', hθ h'⟩
  have hcomp : ∀ ν, (γ φ).coeff ν ∈ Sp := by
    intro ν
    obtain ⟨cν, hcνdef⟩ : ∃ x, x = (γ φ).coeff ν := ⟨_, rfl⟩
    have hcν : γ cν = single ν cν := by rw [hcνdef]; exact hγ.apply_coeff φ ν
    let uu : ℤ × ℤ → R := fun μ => ((U₁ ^ μ.1 * U₂ ^ μ.2 : Rˣ) : R)
    have hV : ∀ μ, γ (uu μ) = single μ (uu μ) := fun μ => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.coaction_units_zpow_homogeneous U₁ U₂ hU₁ hU₂ μ
    have hu1 : uu (-ν) * uu ν = 1 := by
      simp only [uu, ← Units.val_mul]
      rw [show U₁ ^ (-ν).1 * U₂ ^ (-ν).2 * (U₁ ^ ν.1 * U₂ ^ ν.2) = 1 by
        rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, Prod.fst_neg, Prod.snd_neg, neg_add_cancel, neg_add_cancel,
          zpow_zero, zpow_zero, one_mul]]
      exact Units.val_one
    obtain ⟨w, hwdef⟩ : ∃ w, w = cν * uu (-ν) := ⟨_, rfl⟩
    have hw : γ w = single 0 w := by
      rw [hwdef, map_mul γ, hcν, hV (-ν), single_mul_single, add_neg_cancel]
    have hcw : cν = w * uu ν := by rw [hwdef, mul_assoc, hu1, mul_one]
    obtain ⟨h, hθh⟩ := hdesc w hw
    have hhI : h ∈ _root_.Desingularization.FunctorialResolution.TorusInvariantDescent.boundedValuationSetIdeal S Ach J d X := by
      refine ⟨h.2, fun κ _ _ hκ P t P₀ hG hO i₀ y₀ hy₀ => ?_⟩
      show _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ h) ≤ _
      obtain ⟨η, hη, ht⟩ := hL κ hκ P t P₀ hG hO
      have hP₀ : P₀ h = η (θ h) := (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.eval_of_embeddingRelation toR P P₀ hO η.toRingHom (fun x => hη x) h (θ h) (hθ h)).symm
      have hb := htor φ hφ κ hκ P t hG η hη ht i₀ y₀ hy₀ ν
      rw [hP₀, hθh, hwdef, map_mul η, _root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_mul, hcνdef]
      have hu' : IsUnit (η (uu (-ν))) := (Units.isUnit _).map η
      rw [_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.isUnit_iff_hahnNorm_eq_one.1 hu', mul_one]
      exact hb
    rw [← hcνdef, hcw, ← hθh]
    exact Ideal.mul_mem_right _ _ (hθSp h hhI)
  rw [hγ.sum_coeff_eq φ, Finsupp.sum]
  exact Sp.sum_mem fun ν _ => hcomp ν

end

end

end

section

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.descended_chart_algebra_fg : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LocalizedChartAlgebraFG.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR h𝔈 h𝔈I hD hFF hP
    mc cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgnz
  exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentToCharts.normalizedBlowup_fg_of_reduced k hft hred hR cc hspan (c * c') hu _ _

open AddMonoidAlgebra in
theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.descent_of_lift : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentOfLiftAndRelation.{u} := by
  intro hE hLi k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d sD eD hR h𝔈 h𝔈I hD
    hFF hP mc cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgn
  classical
  letI : Algebra k (Q.Chart hc hc') := _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra hc hc'
  letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD) (ρ g)) :=
    ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD) (ρ g))).comp
      (algebraMap k (Q.Chart hc hc'))).toAlgebra
  intro toR Tch
  have : Algebra.FiniteType k A := hft
  have : IsArtinianRing K := hR.1
  have hγ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_isTorusCoaction Q hc hc'
  have hρr : ∀ z, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc' z = single 0 z ↔ z ∈ Set.range ρ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_eq_single_zero_iff Q hc hc' ρ hXX.2.2
  have hI := _root_.Desingularization.FunctorialResolution.NormalizedChartCompatibility.map_weightedFittingIdeal_homogeneous_le Q hc hc' k hR.2.2.2.2.2.2.1 sD eD
  have hU₁ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.isUnit_firstGenerator Q hc hc'
  have hU₂ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.isUnit_secondGenerator Q hc hc'
  have hw₁ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc' (hU₁.unit : Q.Chart hc hc') = single (1, 0) (hU₁.unit : Q.Chart hc hc') := by
    rw [IsUnit.unit_spec]; exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_firstGenerator Q hc hc'
  have hw₂ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc' (hU₂.unit : Q.Chart hc hc') = single (0, 1) (hU₂.unit : Q.Chart hc hc') := by
    rw [IsUnit.unit_spec]; exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_secondGenerator Q hc hc'
  have hmap : Ideal.map ρ (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD)) = _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD :=
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.map_comap_eq_of_homogeneous hγ hU₁.unit hU₂.unit hw₁ hw₂ ρ (fun z hz => (hρr z).mp hz) _ hI
  have hN := _root_.Desingularization.FunctorialResolution.TorusInvariantDescent.chartCoaction_isCoaction hρr g (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD) hI hγ
  set γN := _root_.Desingularization.FunctorialResolution.TorusInvariantDescent.chartCoaction hρr g (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD) hI with hγN
  have hhom : ∀ (z : Q.Chart hc hc') (μ : ℤ × ℤ), _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc' z = single μ z →
      γN (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD) (ρ g)) z) =
        single μ (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD) (ρ g)) z) := by
    intro z μ hz; rw [hγN, _root_.Desingularization.FunctorialResolution.TorusInvariantDescent.chartCoaction_algebraMap, hz, mapRingHom_single]
  have hγk : ∀ r : k, γN (algebraMap k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD) (ρ g)) r) =
      single 0 (algebraMap k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD) (ρ g)) r) :=
    fun r => hhom _ _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_algebraMap_base Q hc hc' (algebraMap k A r))
  have hγA : ∀ x : A, γN (toR (algebraMap A Q.bigradedAlgebra x)) = single 0 (toR (algebraMap A Q.bigradedAlgebra x)) := by
    intro x
    show γN (algebraMap (Q.Chart hc hc') _ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (algebraMap A Q.bigradedAlgebra x))) = single 0
      (algebraMap (Q.Chart hc hc') _ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (algebraMap A Q.bigradedAlgebra x)))
    rw [← IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart hc hc')]
    exact hhom _ _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_algebraMap_base Q hc hc' x)
  have hγM : ∀ (μ : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece μ),
      γN (toR (Q.generator hx)) = single ((μ.1 : ℤ), (μ.2 : ℤ)) (toR (Q.generator hx)) :=
    fun μ x hx => hhom _ _ (by rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_algebraMap_reesAlgebra, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.reesCoactionToChart_reesMonomial]; rfl)
  have hγT : γN Tch = single (1, -1) Tch := hhom _ _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_exceptionalGenerator Q hc hc')
  have hUc : IsUnit (toR (Q.generator hc * Q.generator hc')) :=
    (IsLocalization.Away.algebraMap_isUnit (Q.generator hc * Q.generator hc')).map (algebraMap (Q.Chart hc hc') _)
  have hgU : IsUnit (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedBlowupChartToFractions (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') hu g) := IsArtinianRing.isUnit_of_mem_nonZeroDivisors hgn
  have : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS sD eD cc c c' hc hc' hu ρ g) :=
    _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.isNoetherianRing_of_fg k hft _ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentToCharts.normalizedBlowup_fg_of_reduced k hft hred hR cc hspan (c * c') hu _ _)
  have hθ := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentToCharts.exists_descent_map hE hR cc hspan hc hc' hc𝔈 hc'𝔈 hu ρ hXX (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD) g hgU
  refine hθ.elim fun θ hθ' => ?_
  exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentToCharts.descent_of_equivariant_map S Ach J d toR Tch γN hN
    (Units.map (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD) (ρ g))).toMonoidHom hU₁.unit)
    (Units.map (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD) (ρ g))).toMonoidHom hU₂.unit)
    (hhom _ _ hw₁) (hhom _ _ hw₂) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS sD eD cc c c' hc hc' hu ρ g) θ hθ'.1
    (fun w hw => (_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.degree_zero_descends hρr g (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD) hI hγ hXX.1 hmap w hw).elim fun y hy =>
      (hθ'.2 y hy.1).elim fun h hh => ⟨h, Subtype.ext (hh.trans hy.2)⟩)
    (fun κ _ _ hκ P t P₀ hG hO =>
      (hLi k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d sD eD hR h𝔈 h𝔈I hD hFF hP
        mc cc hspan hcu c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgn κ hκ P t P₀ hG hO).elim fun η hη =>
        ⟨η, hη, _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.eval_chartParameter hc hc' P hG.2.1
          ((η.toRingHom).comp (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' sD eD) (ρ g))))
          (fun x => hη x)⟩)
    (fun φ hφ κ _ _ hκ P t hG η hη ht i₀ y₀ hy₀ ν =>
      _root_.Desingularization.FunctorialResolution.TorusInvariantDescent.psi_norm_torus_bound S T6 hρ F ι Λ Ach ci cj hh J k₀ d hP hc hc' toR Tch γN hγk hγA hγM hγT hUc φ hφ κ hκ P t hG
        η hη ht i₀ y₀ hy₀ ν)

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.DescentToCharts.DescentToCharts
