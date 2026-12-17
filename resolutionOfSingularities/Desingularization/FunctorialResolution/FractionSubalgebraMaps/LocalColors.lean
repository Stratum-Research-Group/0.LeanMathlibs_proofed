import Desingularization.FunctorialResolution.BaseChangeTheorem
import Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartColorIdeals
import Desingularization.FunctorialResolution.FractionSubalgebraMaps.NonZeroDivisors
import Desingularization.FunctorialResolution.FractionSubalgebraMaps.TransformedColors
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LocalBlowupTower.Specialization
import Desingularization.FunctorialResolution.NormalizedBlowupComposition.ProperSupport
import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SecondStage
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.LocalStageSchemes
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.FractionSubalgebraMaps.LocalColors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj Z : Scheme.{u}}
  (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj) [IsAffine W.variety.X] {m : ℕ}
  {Cn : ℕ → Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))} (e : ∀ i, i < m → (Spec (CommRingCat.of (Cn i)) ⟶ Z))
  (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ))

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_localColors_iff (hoi : ∀ i (hi : i < m), IsOpenImmersion (e i hi))
    (hov : ∀ i (hi : i < m), e i hi ≫ σ ≫ ν ≫ (R.tower W).p j =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) ≫ W.variety.X.isoSpec.inv)
    (hcov : ∀ z : Z, ∃ i, ∃ hi : i < m, z ∈ Set.range (e i hi).base)
    (hcl : IsClosed (R.unresolvedLocus W)) (hw : R.IsGenericUnresolvedPoint W w) (J : (R.localStage W w).IdealSheafData)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ) J) (hJs : (J.support : Set (R.localStage W w)) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.closedFiber R W w)
    (hcolC : ∀ i < m, ∀ c ∈ NC, ∀ g ∈ col i c, g ∈ Cn i)
    (hovl : ∀ i < m, ∀ i' < m, ∀ c ∈ NC,
      Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((Cn i : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ Cn i'))
          {g | g ∈ col i c} =
        Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((Cn i : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ Cn i'))
          {g | g ∈ col i' c})
    (hold : ∀ i < m, ∀ m' : ℕ, Sum.inl m' ∈ NC →
      (∀ (Q : Ideal (Cn i)) [Q.IsPrime], ¬ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) (Cn i)) ≤ Q →
        (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i (Sum.inl m') ≤ Q ↔ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal.{u} k s j R W (Cn i) m' ≤ Q)) ∧
      ∀ Q ∈ (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i (Sum.inl m')).minimalPrimes, ¬ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) (Cn i)) ≤ Q)
    (hnot : ∀ i < m, ∀ m' : ℕ, Sum.inl m' ∉ NC → ∀ (Q : Ideal (Cn i)) [Q.IsPrime],
      Q.comap (algebraMap Γ(W.variety.X, ⊤) (Cn i)) ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W inferInstance w).asIdeal →
        ¬ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal.{u} k s j R W (Cn i) m' ≤ Q)
    (x : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) (n : ℕ ⊕ ℕ) (i : ℕ) (hi : i < m) (Q : Spec (CommRingCat.of (Cn i)))
    (hQ : (e i hi) Q = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x) :
    x ∈ R.localColors (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ m Cn col NC e J hJ) n ↔ n ∈ NC ∧ _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i n ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal := by
  cases n with
  | inl m' =>
    exact _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_transformed_color_iff R W w ν σ e col NC hoi hov hcov hcl hw J hJs hold hnot x m' i hi Q hQ
  | inr c =>
    exact _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_exceptional_color_iff R W w ν σ e col NC hoi hov hcolC hovl x c i hi Q hQ

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.isLocallyNoetherian_chartPullback (K2 : Nj.IdealSheafData) (hνN : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalization ν) (hσ : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup σ K2) :
    IsLocallyNoetherian (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) := by
  haveI : IsNoetherian W.variety.X := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety W
  haveI : IsProper ((R.tower W).p j) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isProper_stage R W j
  haveI : IsLocallyNoetherian ((R.tower W).Y j) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isLocallyNoetherian_stage R W j
  obtain ⟨hSN, hSR⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isNoetherian_and_isReduced R W w
  haveI := hSN
  haveI := hSR
  haveI : IsFinite ν := hνN.1
  haveI : IsLocallyNoetherian Nj := LocallyOfFiniteType.isLocallyNoetherian ν
  have hsq : IsPullback (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w) (R.localStageToSpecStalk W w) ((R.tower W).p j) (W.variety.X.fromSpecStalk w) :=
    IsPullback.of_hasPullback _ _
  have hsqN : IsPullback (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w) := IsPullback.of_hasPullback _ _
  have hbigN := hsqN.paste_vert hsq
  obtain ⟨-, hBCnrm, -⟩ := _root_.Desingularization.FunctorialResolution.local_base_change W.variety.X ((R.tower W).Y j) (R.localStage W w) w ((R.tower W).p j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w) _ hsq
  have hνw : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalization (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) := hBCnrm Nj ν hνN
  haveI : IsFinite (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν) := hνw.1
  haveI : IsLocallyNoetherian (pullback ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w)) := LocallyOfFiniteType.isLocallyNoetherian (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackSnd R W w ν)
  obtain ⟨hBCnblN, -, -⟩ :=
    _root_.Desingularization.FunctorialResolution.local_base_change W.variety.X Nj (pullback ν (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localStageProj R W w)) w (ν ≫ (R.tower W).p j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν) _ hbigN
  have hσw : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) (K2.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) := hBCnblN Z σ K2 hσ
  haveI : IsProper (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν)) := _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.isProper_of_isNormalizedBlowup hσw
  exact LocallyOfFiniteType.isLocallyNoetherian (pullback.snd σ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.normalizationPullbackFst R W w ν))

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.map_principal_at (i : ℕ) (x : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) (Q : Spec (CommRingCat.of (Cn i)))
    (ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal ≃+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x)
    (hψ : ∀ a : Γ(W.variety.X, ⊤), ψ (algebraMap (CommRingCat.of (Cn i)) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal)
          (algebraMap Γ(W.variety.X, ⊤) (Cn i) a)) =
        ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j).appTop ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.germ ⊤ x trivial).hom a)
    (I : Ideal Γ(W.variety.X, ⊤)) (t : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal) (ht : t ∈ nonZeroDivisors _)
    (hIt : I.map (algebraMap Γ(W.variety.X, ⊤) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal)) = Ideal.span {t}) :
    ∃ t' ∈ nonZeroDivisors ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x),
      I.map ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j).appTop ≫
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.germ ⊤ x trivial).hom = Ideal.span {t'} := by
  have hγ : ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j).appTop ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.germ ⊤ x trivial).hom =
      (ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x).comp
        (algebraMap Γ(W.variety.X, ⊤) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal)) := by
    ext a
    exact (hψ a).symm
  refine ⟨(ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x) t,
    _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.ringEquiv_mem_nonZeroDivisors ψ ht, ?_⟩
  have hmm : (I.map (algebraMap Γ(W.variety.X, ⊤) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal))).map
      (ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x) =
      I.map ((ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x).comp
        (algebraMap Γ(W.variety.X, ⊤) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal))) := Ideal.map_map _ _
  have hsp : (Ideal.span {t}).map
      (ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x) =
      Ideal.span {(ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x) t} :=
    (Ideal.map_span _ _).trans (congrArg Ideal.span (Set.image_singleton
      (f := ⇑(ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x)) (a := t)))
  exact (congrArg (fun f => Ideal.map f I) hγ).trans (hmm.symm.trans
    ((congrArg (Ideal.map (ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x)) hIt).trans
      hsp))

end

end Desingularization.FunctorialResolution.FractionSubalgebraMaps.LocalColors
