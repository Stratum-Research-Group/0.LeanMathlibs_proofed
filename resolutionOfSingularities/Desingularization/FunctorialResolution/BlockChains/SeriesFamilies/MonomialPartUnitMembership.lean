import Desingularization.SemistableReduction.SeriesFamilies.MonomialPartUnitMembership
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.RankAndRestrictionConditions
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StableBlowupCodimConditions
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.RelativeSpan
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.oneMemOfOneMemMonomialPart_of_coeffSpanProperties (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) (hGO : BallPresentations.GoodLocusIsOpen k) (hCR : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodAtOfCodimLE k)
    (hR0 : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MaximalIdealMonomialOfCodZero k) (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hGam : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k)
    (hSer : BallFamilies.CoeffSpanProperties k) (hKeep : BallFamilies.CoeffPreservationProperties k) (hBall : BallFamilies.LogChartBallPresentationProperties k) (hBase : BirationalAlgebra.SubalgebraSpectrumProperties k)
    (hCoherentIdealProperties : BirationalAlgebra.CoherentIdealProperties k) (hModel : BirationalAlgebra.NormalizedBlowupModelProperties k) (hVar : BirationalAlgebra.NormalVarietyProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.OneMemOfOneMemMonomialPart k := by
  intro K _ _ j F W V c hW hV hIV w hw z hz hwz hgood hcod I MI hst hM h1
  classical
  obtain ⟨⟨η, hη, -⟩, hη2⟩ := hGaussPointUnique K j F W V c hW hV hIV w hw
  obtain ⟨hηt, -, -⟩ := hη2 η hη
  obtain ⟨-, -, ξ, hξV, hηξ⟩ := hηt
  obtain ⟨hξz, -, -, -, -, -, hunit⟩ := hGam.gaussPointOfNormalizedBlowup c hW hV hIV w hw η hη z hz ξ hξV hwz hηξ
  have hzξ : z ≤ ξ := ((hBase.spec_iff).1 hξz).2.1
  have hVW : V ⊆ W := hV.1
  obtain ⟨hWvar, -, -, hQW, -, -⟩ := hModel.var hW
  have hVvar : Desingularization.LogRegularModels.IsNormalVariety V := hVar.openVar K V W hWvar hV ⟨z, hz⟩
  have hVV : Desingularization.LogRegularModels.IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.2 R hR⟩
  have hWW : Desingularization.LogRegularModels.IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hVar.pt hWvar hR⟩
  have hzpt : IsPoint z := by
    obtain ⟨A, hA, hzA, -⟩ := hV.2 z hz
    exact ⟨A, hA, hzA⟩
  have hzloc : IsLocalSubalgebra z := (hBase.pt hzpt).1
  have hgξ : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) ξ := by
    obtain ⟨A, -, hzA, hAg⟩ := (hGO K j F W hW).1.2 z ⟨hVW hz, hgood⟩
    exact (hAg (hBase.trans hzA hξz)).2
  obtain ⟨hπz, -, T, -, ⟨f₀, hf₀T, hf₀⟩, hT⟩ := hCoherentIdealProperties.at_pt hWW hQW.1 (hVW hz)
  have hnz : ∃ f ∈ Desingularization.LogRegularModels.pullback F.X F.π z, f ≠ 0 := ⟨f₀, by rw [hT]; exact subset_spanIn hf₀T, hf₀⟩
  have hπξ : Desingularization.LogRegularModels.pullback F.X F.π ξ = Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.pullback F.X F.π z) :=
    hCoherentIdealProperties.gen hWvar hQW.1 (hVW hz) (hVW hξV) hzξ
  have hca : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEAt c z 0 := hCR K j F W V c V hW hV hIV (Or.inl rfl) w hw z hz hwz 0 hcod
  have hNU := hR0 K j F W V c hW hV hIV w hw η hη z hz ξ hξV hwz hηξ hgξ hca
  obtain ⟨l, hl, -⟩ := id hca
  have : Finite (composeList l).σ := (composeList l).fin
  obtain ⟨τ, hτ, hτm⟩ := hSer.word_hom l
  have hτeq : (⇑τ : K → MvPowerSeries (composeList l).σ K) = (composeList l).τ := funext hτ
  have hgen : IsGenericTranslate (⇑τ) z ξ := by
    rw [hτeq]; exact (hGam.gen0 c hW hV hIV w hw η hη z hz ξ hξV hwz hηξ l hl).2
  have hmem := (hChF.word_ok c hz hl).1
  have hkp : ∀ p ∈ l, PreservesCoeffs p.τ (z : Set K) := fun p hp => (hChF.mapsCoeffsInto_of_isMember c hVvar hIV hz (hmem p hp)).1
  have hkτ : PreservesCoeffs (⇑τ) (z : Set K) := by
    rw [hτeq]; exact hSer.word_keeps l (zero_mem z) hkp
  have hrad : ∀ f ∈ Desingularization.LogRegularModels.pullback F.X F.π z, HasCoeffsIn (Desingularization.LogRegularModels.radical z (Desingularization.LogRegularModels.pullback F.X F.π z)) (τ f) := by
    have hkr : ∀ p ∈ l, PreservesCoeffs p.τ (Desingularization.LogRegularModels.radical z (Desingularization.LogRegularModels.pullback F.X F.π z)) := fun p hp =>
      hKeep.krad p.τ (hkp p hp) hπz (((hChF.pi c hW hV hIV).2 z hz p (hmem p hp)).1)
    have h0 : (0 : K) ∈ Desingularization.LogRegularModels.radical z (Desingularization.LogRegularModels.pullback F.X F.π z) := ⟨zero_mem z, 1, by rw [pow_one]; exact zero_mem_spanIn⟩
    have hw' := hSer.word_keeps l h0 hkr
    intro f hf
    rw [hτ]
    exact hw' f ⟨hπz hf, 1, by rw [pow_one]; exact subset_spanIn hf⟩
  have hP := (hGD τ z ξ (Desingularization.LogRegularModels.pullback F.X F.π) hτm hzpt hkτ hgen hπz hnz hπξ hrad).2.2.1
  obtain ⟨C0, θ, hθ0, hθT, hMI⟩ := hM
  have hLS := ((hBall.pt (Desingularization.LogRegularModels.pullback F.X F.π) z C0 hzpt hπz hnz).2 θ hθ0).1 hθT
  by_cases hex : ∃ f ∈ I z, Desingularization.LogRegularModels.IsUnitIn ξ f
  · obtain ⟨f, hfI, hfU⟩ := hex
    have hIξ : I ξ = Desingularization.LogRegularModels.spanIn ξ (I z) := hCoherentIdealProperties.gen hVvar hst.1.1 hz hξV hzξ
    have hone : (1 : K) ∈ I ξ := by
      rw [hIξ]
      have h := mul_mem_spanIn hfU.2.2 (subset_spanIn (R := ξ) hfI)
      rwa [inv_mul_cancel₀ hfU.2.1] at h
    exact hunit I ⟨hst.1.1, hst.1.2.1, hst.2⟩ hone
  · exfalso
    have hIz : I z ⊆ z := (hCoherentIdealProperties.at_pt hVV hst.1.1 hz).1
    have hIP : I z ⊆ Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z ∩ Desingularization.LogRegularModels.nonUnits z) := by
      intro f hf
      have hfξ : f ∈ Desingularization.LogRegularModels.nonUnits ξ := ⟨hzξ (hIz hf), fun hu => hex ⟨f, hf, hu⟩⟩
      rw [← hP]
      refine ⟨?_, hIz hf⟩
      rw [← hNU]; exact hfξ
    have hθP : ∀ f ∈ Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z ∩ Desingularization.LogRegularModels.nonUnits z),
        HasCoeffsIn (Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z ∩ Desingularization.LogRegularModels.nonUnits z)) (θ f) := by
      refine hKeep.kspan θ hLS.keeps ?_
      intro m hm
      obtain ⟨u, hu, -, hθm⟩ := hLS.scales m hm.1
      rw [hθm, mul_comm]
      refine hSer.coefIn_mul hu ?_
      intro d
      rw [coeff_C]
      split_ifs
      · exact subset_spanIn hm
      · exact zero_mem_spanIn
    have hMIP : MI z ⊆ Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z ∩ Desingularization.LogRegularModels.nonUnits z) := by
      rw [hMI]
      refine spanIn_subset_spanIn_of_subset ?_
      rintro g ⟨f, hf, d, rfl⟩
      exact hθP f (hIP hf) d
    have hPN : Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z ∩ Desingularization.LogRegularModels.nonUnits z) ⊆ Desingularization.LogRegularModels.nonUnits z := by
      have hsub : Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z ∩ Desingularization.LogRegularModels.nonUnits z) ⊆ Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.nonUnits z) :=
        spanIn_subset_spanIn_of_subset (fun x hx => subset_spanIn hx.2)
      rw [hBase.nonU_add hzloc] at hsub
      exact hsub
    exact (hPN (hMIP h1)).2 (isUnitIn_one z)

end Desingularization.SemistableReduction.BallFamilies
