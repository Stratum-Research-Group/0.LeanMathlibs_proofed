import Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.Basic
import Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.LocalizedReesModules
import Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.PairRings
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.ChartOverlaps
import Desingularization.FunctorialResolution.FiberPointConstruction.OverlapsIntegrallyClosed
import Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.JacobianClauseOnOverlaps
import Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.NormalizedIdealsAtPoints
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidFoundations
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.SmoothPairIndependence.AgreementAtPrimes
import Desingularization.FunctorialResolution.SmoothPairIndependence.AgreementNearPoints
import Desingularization.FunctorialResolution.SmoothPairIndependence.SecondCenterNorms
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.JacobianClausesOfPairRings
universe u

section

open scoped TensorProduct

noncomputable section

attribute [local instance] _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.awayAlgebraOfAway

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔞 IS : Ideal A} {B KB : Type u} [CommRing B] [Algebra k B] [CommRing KB] [Algebra B KB]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.algebraMap_away_base (s : B) (x : B) :
    algebraMap KB (Localization.Away (algebraMap B KB s)) (algebraMap B KB x) =
      algebraMap (Localization.Away s) (Localization.Away (algebraMap B KB s)) (algebraMap B (Localization.Away s) x) := by
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_pow_smul_eq_zero_of_away (s : B) (z : KB) (hz : algebraMap KB (Localization.Away (algebraMap B KB s)) z = 0) :
    ∃ n : ℕ, s ^ n • z = 0 :=
  _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.exists_pow_smul_eq_zero_of_algebraMap_eq_zero (KB' := Localization.Away (algebraMap B KB s)) s z hz

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.normalizedClause_away (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (P : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair k A K Q 𝔞 IS B KB) (𝔈B : Submodule B KB)
    (hRB : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum P.baseData 𝔈B (IS.map P.firstMap)) (s : B) (y : Ideal B) [y.IsPrime] (hs : s ∉ y)
    (h : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C y P.firstFractionMap P.secondFractionMap) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C (y.map (algebraMap B (Localization.Away s))) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.pairRingAway P 𝔈B hRB s y hs).firstFractionMap
      (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.pairRingAway P 𝔈B hRB s y hs).secondFractionMap := by
  intro i i'
  have := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.agreeNear_map_away s (algebraMap KB (Localization.Away (algebraMap B KB s)))
    (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.algebraMap_away_base s) hs (P.firstFractionMap '' (C.chartAlgebra i : Set K) ∪ P.secondFractionMap '' (C.chartAlgebra i' : Set K)) _ _ ((Set.finite_range _).image _)
    ((Set.finite_range _).image _) (h i i')
  rw [Set.image_union, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp] at this
  exact this

end

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.jacobianClause_of_pairRing_of_overlap (hO : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChartOverlapsNormal.{u}) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsAgreeUnderSmoothPairs.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ _ Q 𝔈 𝔞 IS hR q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d C hI hPsi hPI hC hJV
    hNn hJN hJI B KB _ _ _ _ _ _ P 𝔈B hRB y _ hl hnn i l i' l'
  have : Nontrivial B := ⟨⟨0, 1, fun h => ‹y.IsPrime›.ne_top
    (Ideal.eq_top_of_isUnit_mem _ y.zero_mem (by rw [h]; exact isUnit_one))⟩⟩
  have hr₁ : letI := (P.firstMap : A →+* B).toAlgebra
      Module.finrank y.ResidueField (y.ResidueField ⊗[B] KaehlerDifferential A B) = P.relativeDimension := by
    letI := (P.firstMap : A →+* B).toAlgebra
    obtain ⟨hF, hr⟩ := P.free_kaehler_first
    rw [Module.finrank_baseChange, hr]
  have hr₂ : letI := (P.secondMap : A →+* B).toAlgebra
      Module.finrank y.ResidueField (y.ResidueField ⊗[B] KaehlerDifferential A B) = P.relativeDimension := by
    letI := (P.secondMap : A →+* B).toAlgebra
    obtain ⟨hF, hr⟩ := P.free_kaehler_second
    rw [Module.finrank_baseChange, hr]
  obtain ⟨β, hel, hely, hβ₁, hβ₂⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.frame_groupoid_foundations.2.2.2.2 k A B P.firstMap P.secondMap P.smooth_first P.smooth_second y P.relativeDimension hr₁ hr₂ hl
  let Bh := Localization.Away hel
  let Ph := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.pairRingAway P 𝔈B hRB hel y hely
  have hRBh : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Ph.baseData (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule 𝔈B) (IS.map Ph.firstMap) := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.reesDatum_pairRingAway P 𝔈B hRB hel y hely
  haveI hyh : (y.map (algebraMap B Bh)).IsPrime := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.isPrime_map_away hel Bh y hely
  have hnnh := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.normalizedClause_away C P 𝔈B hRB hel y hely hnn
  obtain ⟨s, hs, hs₁, hs₂⟩ := hnnh i i'
  let Bhs := Localization.Away s
  haveI hyhs : ((y.map (algebraMap B Bh)).map (algebraMap Bh Bhs)).IsPrime :=
    _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.isPrime_map_away s Bhs _ hs
  let Phs := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.pairRingAway Ph (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule 𝔈B) hRBh s (y.map (algebraMap B Bh)) hs
  have hRBhs : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Phs.baseData (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule 𝔈B)) (IS.map Phs.firstMap) :=
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.reesDatum_pairRingAway Ph (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule 𝔈B) hRBh s (y.map (algebraMap B Bh)) hs
  let β' : Fin Phs.relativeDimension → Bhs := fun m => algebraMap Bh Bhs (algebraMap B Bh (β m))
  have hloc : (algebraMap Bh Bhs).Etale := RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway s)
  have het : ∀ a : A →ₐ[k] B,
      ((algebraMap B Bh).comp (MvPolynomial.eval₂Hom (a : A →+* B) β)).Etale →
      (MvPolynomial.eval₂Hom ((algebraMap Bh Bhs).comp ((algebraMap B Bh).comp (a : A →+* B))) β').Etale := by
    intro a ha
    have := RingHom.Etale.stableUnderComposition _ _ ha hloc
    rw [MvPolynomial.comp_eval₂Hom, MvPolynomial.comp_eval₂Hom] at this
    exact this
  have hnnEq : Submodule.span (Algebra.adjoin Bhs ((Phs.firstFractionMap '' (C.chartAlgebra i : Set K)) ∪ Phs.secondFractionMap '' (C.chartAlgebra i' : Set K)))
        (Phs.firstFractionMap '' Set.range (C.centerGenerator i)) =
      Submodule.span (Algebra.adjoin Bhs ((Phs.firstFractionMap '' (C.chartAlgebra i : Set K)) ∪ Phs.secondFractionMap '' (C.chartAlgebra i' : Set K)))
        (Phs.secondFractionMap '' Set.range (C.centerGenerator i')) := by
    have := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.span_eq_away_of_mul_mem (Bs := Bhs) s (algebraMap _ (Localization.Away (algebraMap Bh _ s)))
      (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.algebraMap_away_base s) (Ph.firstFractionMap '' (C.chartAlgebra i : Set K) ∪ Ph.secondFractionMap '' (C.chartAlgebra i' : Set K))
      (Ph.firstFractionMap '' Set.range (C.centerGenerator i)) (Ph.secondFractionMap '' Set.range (C.centerGenerator i'))
      (fun x hx => by have := hs₁ x (Submodule.subset_span hx); rwa [Algebra.smul_def] at this)
      (fun x hx => by have := hs₂ x (Submodule.subset_span hx); rwa [Algebra.smul_def] at this)
    rw [Set.image_union, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp] at this
    exact this
  obtain ⟨u, hu, huu⟩ := hR.2.2.2.2.1
  obtain ⟨g, hg, hgu⟩ := hR.2.2.2.2.2.1
  have hcore := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.jacobianClause_of_overlap_of_setup hO k hR C hC hJI Phs (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule 𝔈B)) hRBhs i l i' l' hnnEq hu huu hg hgu
    (fun hDic κ _ _ hκ η hηk hT => _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.normalizedIdeals_eq_at_point k hR S hI Ach J d C hPsi hC hJN Phs β' (het P.firstMap hβ₁)
      (het P.secondMap hβ₂) i l i' l' _ (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
      (fun f hf => Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)) hDic κ hκ η hηk hu hg hT)
  have hag := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.agreeNear_of_eq (P := (y.map (algebraMap B Bh)).map (algebraMap Bh Bhs))
    (congrArg (fun N => Submodule.restrictScalars Bhs N) hcore)
  have hag' := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.agreeNear_of_away_map s (algebraMap _ (Localization.Away (algebraMap Bh _ s)))
    (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.algebraMap_away_base s) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_pow_smul_eq_zero_of_away s) hs
    (Ph.firstFractionMap '' (C.secondChartAlgebra i l : Set K) ∪ Ph.secondFractionMap '' (C.secondChartAlgebra i' l' : Set K))
    (Ph.firstFractionMap '' Set.range (C.jetGenerator i l)) (Ph.secondFractionMap '' Set.range (C.jetGenerator i' l'))
    ((Set.finite_range _).image _) ((Set.finite_range _).image _)
    (by rw [Set.image_union, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp]; exact hag)
  exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.agreeNear_of_away_map hel (algebraMap KB (Localization.Away (algebraMap B KB hel)))
    (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.algebraMap_away_base hel) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.exists_pow_smul_eq_zero_of_away hel) hely
    (P.firstFractionMap '' (C.secondChartAlgebra i l : Set K) ∪ P.secondFractionMap '' (C.secondChartAlgebra i' l' : Set K))
    (P.firstFractionMap '' Set.range (C.jetGenerator i l)) (P.secondFractionMap '' Set.range (C.jetGenerator i' l'))
    ((Set.finite_range _).image _) ((Set.finite_range _).image _)
    (by rw [Set.image_union, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp]; exact hag')

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.jacobianClause_of_pairRing : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsAgreeUnderSmoothPairs.{u} := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.jacobianClause_of_pairRing_of_overlap _root_.Desingularization.FunctorialResolution.FiberPointConstruction.overlap_isIntegrallyClosed_isNoetherian

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ValuationBounds.JacobianClausesOfPairRings
