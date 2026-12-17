import Desingularization.FunctorialResolution.EffectiveCartierFromStalks
import Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartColorIdeals
import Desingularization.FunctorialResolution.FractionSubalgebraMaps.ChartPullbacks
import Desingularization.FunctorialResolution.FractionSubalgebraMaps.LocalColors
import Desingularization.FunctorialResolution.FractionSubalgebraMaps.NonZeroDivisors
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.LocalBlowupTower.SpecStalkPullback
import Desingularization.FunctorialResolution.LocalBlowupTower.Specialization
import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
namespace Desingularization.FunctorialResolution.FractionSubalgebraMaps.NormalCrossingsOnCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {Nj Z : Scheme.{u}}
  (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj) [IsAffine W.variety.X] {m : ℕ}
  {Cn : ℕ → Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))} (e : ∀ i, i < m → (Spec (CommRingCat.of (Cn i)) ⟶ Z))
  (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ))

theorem _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.isNormalCrossingsAt_chartPullback (hoi : ∀ i (hi : i < m), IsOpenImmersion (e i hi))
    (hov : ∀ i (hi : i < m), e i hi ≫ σ ≫ ν ≫ (R.tower W).p j =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) (Cn i))) ≫ W.variety.X.isoSpec.inv)
    (hcov : ∀ z : Z, ∃ i, ∃ hi : i < m, z ∈ Set.range (e i hi).base)
    (hcl : IsClosed (R.unresolvedLocus W)) (hw : R.IsGenericUnresolvedPoint W w) (J : (R.localStage W w).IdealSheafData)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ) J) (hJs : (J.support : Set (R.localStage W w)) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.closedFiber R W w)
    (K2 : Nj.IdealSheafData) (hνN : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalization ν) (hσN : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup σ K2)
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
    (hlast : ∀ i < m, ∀ (Q : Ideal (Cn i)) [Q.IsPrime],
      Q.comap (algebraMap Γ(W.variety.X, ⊤) (Cn i)) ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W inferInstance w).asIdeal →
        IsRegularLocalRing (Localization.AtPrime Q) ∧
        (∃ (d : ℕ) (y : Fin d → Cn i), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt Q y ∧
          ∃ σ : {c : NC // _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i c.1 ≤ Q} → Fin d, Function.Injective σ ∧
            ∀ c, (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i c.1.1).map (algebraMap (Cn i) (Localization.AtPrime Q)) =
              Ideal.span {algebraMap (Cn i) (Localization.AtPrime Q) (y (σ c))}) ∧
        (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
          (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩).map (algebraMap Γ(W.variety.X, ⊤) (Localization.AtPrime Q)) =
            Ideal.span {t}) ∧
        ((W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩).map (algebraMap Γ(W.variety.X, ⊤) (Cn i)) ≤ Q →
          ∃ c ∈ NC, _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i c ≤ Q))
    (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ) (R.localColors (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ m Cn col NC e J hJ))
      (W.ideal.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ ≫ R.localStageToStage W w ≫ (R.tower W).p j)) b := by
  have hloc := _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.mem_localColors_iff R W w ν σ e col NC hoi hov hcov hcl hw J hJ hJs hcolC hovl hold hnot
  have hWI : W.ideal = Scheme.IdealSheafData.ofIdealTop (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) :=
    Scheme.IdealSheafData.ext_of_isAffine (by simp)
  have hπ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ ≫ R.localStageToStage W w ≫ (R.tower W).p j = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j := by
    rw [← Category.assoc, _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartPullbackToLocalStage_comp_toStage]
    simp only [Category.assoc]
  have hI : W.ideal.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ ≫ R.localStageToStage W w ≫ (R.tower W).p j) =
      (Scheme.IdealSheafData.ofIdealTop (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩)).comap
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j) := by
    rw [hπ]
    exact congrArg (fun I => Scheme.IdealSheafData.comap I (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j)) hWI
  haveI := _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.isLocallyNoetherian_chartPullback R W w ν σ K2 hνN hσN
  have hEC : _root_.Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor ((Scheme.IdealSheafData.ofIdealTop
      (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩)).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j)) := by
    refine _root_.Desingularization.FunctorialResolution.LocalBlowupTower.isEffectiveCartier_comap_of_stalkwise_principal _root_.Desingularization.FunctorialResolution.isEffectiveCartier_of_stalks _ _ fun x => ?_
    refine (hcov (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x)).elim fun i hi => hi.elim fun hi hx => hx.elim fun Q hQ => ?_
    haveI := hoi i hi
    refine (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.exists_stalkEquiv_localization R W w ν σ e i hi (hov i hi) x Q hQ).elim fun ψ hψ => ?_
    have hL := (hlast i hi (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.comap_chart_prime_le R W w ν σ e i hi (hov i hi) x Q hQ)).2.2.1
    exact hL.elim fun t ht => _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.map_principal_at R W w ν σ i x Q ψ hψ _ t ht.1 ht.2
  refine (hcov (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ b)).elim fun i hi => hi.elim fun hi hb => hb.elim fun Q hQ => ?_
  haveI := hoi i hi
  refine (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.exists_stalkEquiv_localization R W w ν σ e i hi (hov i hi) b Q hQ).elim fun ψ hψ => ?_
  have hL := hlast i hi (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.comap_chart_prime_le R W w ν σ e i hi (hov i hi) b Q hQ)
  refine hL.2.1.elim fun d hd => hd.elim fun y hy => hy.2.elim fun σ0 hσ0 => ?_
  haveI : IsRegularLocalRing (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal) := hL.1
  have hr := _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.map_regular_system_of_parameters (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal ψ y hy.1.1 hy.1.2
  let σ' : {n : ℕ ⊕ ℕ // b ∈ R.localColors (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ m Cn col NC e J hJ) n} → Fin d := fun n =>
    σ0 ⟨⟨n.1, ((hloc b n.1 i hi Q hQ).1 n.2).1⟩, ((hloc b n.1 i hi Q hQ).1 n.2).2⟩
  refine ⟨IsRegularLocalRing.of_ringEquiv ψ, d,
    fun l => ψ (algebraMap (CommRingCat.of (Cn i)) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal) (y l)),
    hr.1, hr.2, ⟨σ', fun n₁ n₂ h => Subtype.ext (congrArg (fun c => c.1.1) (hσ0.1 h)), ?_⟩, ?_, ?_⟩
  · intro n x' h
    have hx'r : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x' ∈ Set.range (e i hi).base :=
      (h.map (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ).continuous).mem_open (e i hi).isOpenEmbedding.isOpen_range ⟨Q, hQ⟩
    refine hx'r.elim fun Q' hQ' => ?_
    refine (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.exists_stalkEquiv_localization R W w ν σ e i hi (hov i hi) x' Q' hQ').elim fun ψ' hψ' => ?_
    have hn := (hloc b n.1 i hi Q hQ).1 n.2
    have hgp := _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.localization_prime_of_specializes R W w ν σ i b x' h Q Q' ψ hψ ψ' hψ'
    have hle := _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.le_comap_iff_mem_of_map_eq_span_singleton (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal ψ (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i n.1) (y (σ' n))
      (hσ0.2 ⟨⟨n.1, hn.1⟩, hn.2⟩)
      ((IsLocalRing.maximalIdeal ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x')).comap
        ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalkSpecializes h).hom)
    have h1 : _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i n.1 ≤ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q').asIdeal ↔ _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartColorIdeal Cn col i n.1 ≤
        ((IsLocalRing.maximalIdeal ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk x')).comap
          ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalkSpecializes h).hom).comap
        ((ψ : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal →+* (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullback R W w ν σ).presheaf.stalk b).comp
          (algebraMap (CommRingCat.of (Cn i)) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal))) := by
      rw [hgp]
    exact (hloc x' n.1 i hi Q' hQ').trans ((and_iff_right hn.1).trans (h1.trans (hle.trans
      (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.not_isUnit_iff_mem_maximalIdeal _).symm)))
  · rw [hI]; exact hEC b
  · intro x' _ hx'
    rw [hI] at hx'
    refine (hcov (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ x')).elim fun i'' hi'' => hi''.elim fun hi'' hx'' => hx''.elim fun Q'' hQ'' => ?_
    have hs : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackFst R W w ν σ ≫ σ ≫ ν ≫ (R.tower W).p j) x' ∈
        (Scheme.IdealSheafData.ofIdealTop (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩)).support :=
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.1 hx'
    rw [_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.chartPullback_image_eq R W w ν σ e i'' hi'' (hov i'' hi'') x' Q'' hQ'', _root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.isoSpec_inv_mem_support_iff] at hs
    have hL'' := (hlast i'' hi'' (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q'').asIdeal (_root_.Desingularization.FunctorialResolution.FractionSubalgebraMaps.comap_chart_prime_le R W w ν σ e i'' hi'' (hov i'' hi'') x' Q'' hQ'')).2.2.2
      (Ideal.map_le_iff_le_comap.2 hs)
    exact hL''.elim fun c hc => ⟨c, (hloc x' c i'' hi'' Q'' hQ'').2 hc⟩

end

end Desingularization.FunctorialResolution.FractionSubalgebraMaps.NormalCrossingsOnCharts
