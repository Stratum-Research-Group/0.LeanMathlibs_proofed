import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionUnderBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionWords
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.UnitBallSpans
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.IdealSpans
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem unitMemOfCodimZero_of_ballProperties (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hGO : GlobalPresentations.GoodLocusIsOpen k) (hCR : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RankCodimOfCodimLE k)
    (hR0 : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MaximalIdealMonomialOfCodimZero k) (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hGam : BallFamilies.GaussPointProperties k) (hChF : BallFamilies.ChainProperties k)
    (hSer : BallFamilies.PowerSeriesMapProperties k) (hKeep : BallFamilies.PreservationProperties k) (hBall : BallFamilies.BallTranslationProperties k) (hBase : BirationalSubalgebras.SubalgebraSpecProperties k)
    (hIdealSheaf : BirationalSubalgebras.IdealSheafProperties k) (hModel : BirationalSubalgebras.ModelProperties k) (hVar : BirationalSubalgebras.VarietyProperties k) (hCodimZeroOfUnitRadius : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CodimZeroOfUnitRadius k) (hIcl : BirationalSubalgebras.IntegralClosureProperties k) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitMemOfCodimZero k := by
  intro K _ _ j F W V c hW hV hIV w hw z hz hwz hgood hcod I MI hst hM h1
  classical
  obtain ⟨⟨η, hη, -⟩, hη2⟩ := hGaussPointExistsUnique K j F W V c hW hV hIV w hw
  obtain ⟨hηt, -, -⟩ := hη2 η hη
  obtain ⟨-, -, ξ, hξV, hηξ⟩ := hηt
  obtain ⟨hξz, -, -, -, -, -, hunit⟩ := hGam.gaussPointOfNormalizedBlowup c hW hV hIV w hw η hη z hz ξ hξV hwz hηξ
  have hzξ : z ≤ ξ := ((hBase.spec_iff).1 hξz).2.1
  have hVW : V ⊆ W := hV.1
  obtain ⟨hWvar, -, -, hQW, -, -⟩ := hModel.var hW
  have hVvar : IsNormalSeparatedVariety V := hVar.openVar K V W hWvar hV ⟨z, hz⟩
  have hVV : IsOpenIn V V := ⟨subset_rfl, fun R hR => hV.2 R hR⟩
  have hWW : IsOpenIn W W := ⟨subset_rfl, fun R hR => hVar.pt hWvar hR⟩
  have hzpt : IsPoint z := by
    obtain ⟨A, hA, hzA, -⟩ := hV.2 z hz
    exact ⟨A, hA, hzA⟩
  have hzloc : IsLocalSubalgebra z := (hBase.pt hzpt).1
  have hgξ : IsLogRegular (pullback F.X F.π) ξ := by
    obtain ⟨A, -, hzA, hAg⟩ := (hGO K j F W hW).1.2 z ⟨hVW hz, hgood⟩
    exact (hAg (hBase.trans hzA hξz)).2
  obtain ⟨hπz, -, T, -, ⟨f₀, hf₀T, hf₀⟩, hT⟩ := hIdealSheaf.at_pt hWW hQW.1 (hVW hz)
  have hnz : ∃ f ∈ pullback F.X F.π z, f ≠ 0 := ⟨f₀, by rw [hT]; exact subset_spanIn hf₀T, hf₀⟩
  have hπξ : pullback F.X F.π ξ = spanIn ξ (pullback F.X F.π z) :=
    hIdealSheaf.gen hWvar hQW.1 (hVW hz) (hVW hξV) hzξ
  have hca : RankCodimAt c z 0 := hCR K j F W V c V hW hV hIV (Or.inl rfl) w hw z hz hwz 0 hcod
  have hNU := fun hnu => hR0 K j F W V c hW hV hIV w hw η hη z hz ξ hξV hwz hηξ hgξ hnu hca
  obtain ⟨l, hl⟩ := hChF.word_ex c hVvar hz
  have : Finite (wordExpansion l).σ := (wordExpansion l).fin
  obtain ⟨τ, hτ, hτm⟩ := hSer.word_hom l
  have hτeq : (⇑τ : K → MvPowerSeries (wordExpansion l).σ K) = (wordExpansion l).τ := funext hτ
  have hgen : IsGenericTranslate (⇑τ) z ξ := by
    rw [hτeq]; exact (hGam.gen0 c hW hV hIV w hw η hη z hz ξ hξV hwz hηξ l hl).2
  have hmem := (hChF.word_ok c hz hl).1
  have hkp : ∀ p ∈ l, Preserves p.τ (z : Set K) := fun p hp => (hChF.mapsCoeffsInto_of_isMember c hVvar hIV hz (hmem p hp)).1
  have hkτ : Preserves (⇑τ) (z : Set K) := by
    rw [hτeq]; exact hSer.word_keeps l (zero_mem z) hkp
  have hrad : ∀ f ∈ pullback F.X F.π z, HasCoeffsIn (radicalIn z (pullback F.X F.π z)) (τ f) := by
    have hkr : ∀ p ∈ l, Preserves p.τ (radicalIn z (pullback F.X F.π z)) := fun p hp =>
      hKeep.krad p.τ (hkp p hp) hπz (((hChF.pi c hW hV hIV).2 z hz p (hmem p hp)).1)
    have h0 : (0 : K) ∈ radicalIn z (pullback F.X F.π z) := ⟨zero_mem z, 1, by rw [pow_one]; exact zero_mem_spanIn⟩
    have hw' := hSer.word_keeps l h0 hkr
    intro f hf
    rw [hτ]
    exact hw' f ⟨hπz hf, 1, by rw [pow_one]; exact subset_spanIn hf⟩
  have hP := (hGD τ z ξ (pullback F.X F.π) hτm hzpt hkτ hgen hπz hnz hπξ hrad).2.2.1
  obtain ⟨C0, θ, hθ0, hθT, hMI⟩ := hM
  have hLS := ((hBall.pt (pullback F.X F.π) z C0 hzpt hπz hnz).2 θ hθ0).1 hθT
  have hIz : I z ⊆ z := (hIdealSheaf.at_pt hVV hst.1.1 hz).1
  by_contra hne
  have hIP : I z ⊆ spanIn z (monomials (pullback F.X F.π) z ∩ nonUnitsIn z) := by
    by_cases hun : c.HasUnitRadiusAt z
    · have hmono : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (I z) = spanIn z (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (I z) ∩ monomials (pullback F.X F.π) z) :=
        (hCodimZeroOfUnitRadius K j F W V c hW hV hIV w hw z hz hwz hun).2 I hst
      have hspan : spanIn z (I z) = I z := (hIdealSheaf.at_pt hVV hst.1.1 hz).2.1
      intro f hf
      have hf' : f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (I z) := hIcl.span.2.2.1 (subset_spanIn hf)
      rw [hmono] at hf'
      refine spanIn_subset_of_subset_spanIn ?_ hf'
      intro x hx
      refine subset_spanIn (Set.mem_inter hx.2 ?_)
      obtain ⟨hxz, n, hn⟩ := hIcl.sub (hBase.pt hzpt).2.1 hIz hx.1
      refine ⟨hxz, fun hu => hne ?_⟩
      have h := mul_mem_spanIn (pow_mem hu.2.2 n) hn
      rwa [← mul_pow, inv_mul_cancel₀ hu.2.1, one_pow, hspan] at h
    · have hex : ¬ ∃ f ∈ I z, IsUnitIn ξ f := by
        rintro ⟨f, hfI, hfU⟩
        have hIξ : I ξ = spanIn ξ (I z) := hIdealSheaf.gen hVvar hst.1.1 hz hξV hzξ
        have hone : (1 : K) ∈ I ξ := by
          rw [hIξ]
          have h := mul_mem_spanIn hfU.2.2 (subset_spanIn (R := ξ) hfI)
          rwa [inv_mul_cancel₀ hfU.2.1] at h
        exact hne (hunit I ⟨hst.1.1, hst.1.2.1, hst.2⟩ hone)
      intro f hf
      have hfξ : f ∈ nonUnitsIn ξ := ⟨hzξ (hIz hf), fun hu => hex ⟨f, hf, hu⟩⟩
      rw [← hP]
      refine ⟨?_, hIz hf⟩
      rw [← hNU hun]; exact hfξ
  focus
    have hθP : ∀ f ∈ spanIn z (monomials (pullback F.X F.π) z ∩ nonUnitsIn z),
        HasCoeffsIn (spanIn z (monomials (pullback F.X F.π) z ∩ nonUnitsIn z)) (θ f) := by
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
    have hMIP : MI z ⊆ spanIn z (monomials (pullback F.X F.π) z ∩ nonUnitsIn z) := by
      rw [hMI]
      refine spanIn_subset_of_subset_spanIn ?_
      rintro g ⟨f, hf, d, rfl⟩
      exact hθP f (hIP hf) d
    have hPN : spanIn z (monomials (pullback F.X F.π) z ∩ nonUnitsIn z) ⊆ nonUnitsIn z := by
      have hsub : spanIn z (monomials (pullback F.X F.π) z ∩ nonUnitsIn z) ⊆ spanIn z (nonUnitsIn z) :=
        spanIn_subset_of_subset_spanIn (fun x hx => subset_spanIn hx.2)
      rw [hBase.nonU_add hzloc] at hsub
      exact hsub
    exact (hPN (hMIP h1)).2 (isUnitIn_one z)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
