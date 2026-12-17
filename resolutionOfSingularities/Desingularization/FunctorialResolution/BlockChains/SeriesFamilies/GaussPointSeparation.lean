import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparation
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.GaussCenter
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.IdealNormMaximality
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.idealNorm_eq_of_isStable_of_isGaussPoint (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hP : SeminormPointProperties k) (hId : CoherentIdealProperties k)
    (hIc : IntegralClosureProperties k) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hI : F.G.IsCoveredByInvariantCharts V) {J : Desingularization.LogRegularModels.IdealSheaf k K}
    (hst : c.IsStable V J) {w η : Desingularization.LogRegularModels.SeminormPoint k K} (hg : c.IsGaussPoint w η) : Desingularization.LogRegularModels.idealNorm V J w = Desingularization.LogRegularModels.idealNorm V J η := by
  have hinv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V J := ⟨hst.1.1, hst.1.2.1, hst.2⟩
  have hE := (hC.eqv_of_inv_blowup c hVv hI hinv).1
  have hsi := (hS.icl_rad c hVv hI hE hinv).1
  obtain ⟨R, hRV, hwR, l, hl, hK, ξ, hξV, hηξ, hRξ, hf⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.exists_center_le_center_of_isGaussPoint hA hG hC hP hV c hVv hI hg
  obtain ⟨⟨g0, hg0, ht1⟩, hle1⟩ := idealNorm_isGreatest_of_hasCenter_of_le hV hId hP hVv hst.1.1 hRV hξV hRξ hηξ
  obtain ⟨⟨g1, hg1, ht2⟩, hle2⟩ := idealNorm_isGreatest_of_hasCenter hV hId hP hVv hst.1.1 hRV hwR
  obtain ⟨-, -, -, -, -, hJR, -⟩ := exists_finite_span_eq hV hId hVv hst.1.1 hRV
  obtain ⟨hSubsetRing, hIspan, -⟩ := hId.at_pt (isOpenIn_self hV hVv) hsi.1 hRV
  have hν := hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hwR
  have hKI : PreservesCoeffs (composeList l).τ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J R) := hA.word_keeps l (by rw [← hIspan]; exact Submodule.zero_mem _)
    (fun p hp => hsi.2 R hRV p (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isMember_of_isPresentationWordAt hl p hp))
  have hJI : J R ⊆ Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J R := fun x hx => (hIc.span (R := R) (I := J R)).2.2.1 (subset_span _ _ hx)
  have h2 : 0 ≤ Desingularization.LogRegularModels.idealNorm V J w := by rw [ht2]; exact w.nonneg _
  apply le_antisymm
  · rw [ht2]
    calc w.v g1 ≤ gaussNorm w.v ((composeList l).τ g1) := le_gaussNorm_composeList hA hG hν hK (hJR hg1)
      _ = η.v g1 := (hf g1 (hJR hg1)).symm
      _ ≤ Desingularization.LogRegularModels.idealNorm V J η := hle1 g1 hg1
  · rw [ht1, hf g0 (hJR hg0)]
    refine (hG.gaussNorm_le_iff_coeffSpan_le (composeList l).τ hν hK hJR h2).mpr (fun g hg => ?_) g0 hg0
    have hgI : g ∈ Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J R := by
      have hc : coeffSet (composeList l).τ (J R) ⊆ Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J R := by
        rintro x ⟨f, hf', d, rfl⟩
        exact hKI f (hJI hf') d
      have := span_mono (R := R) hc (show g ∈ Desingularization.LogRegularModels.spanIn R (coeffSet (composeList l).τ (J R)) from hg)
      rwa [hIspan] at this
    exact hIc.norm hwR (fun x hx => hwR.1 (hJR hx)) (hwR.1 (hSubsetRing hgI)) hgI h2 hle2
end

variable (k : Type u) [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.stableIdealClosureProperties_of_theories (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hP : SeminormPointProperties k)
    (hM : NormalizedBlowupModelProperties k) (hId : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) (hIntegralClosureEqOfNormEq : BallPresentations.IntegralClosureEqOfNormEq k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k := by
  intro K _ _ j F W V c hW ho hI
  have hMv := hM.var hW
  by_cases hne : V.Nonempty
  · obtain ⟨R0, hR0⟩ := hne
    have hVv : Desingularization.LogRegularModels.IsNormalVariety V := isNormalVariety_of_isOpenSubspace hV hMv.1 ho hR0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro J hst
      have hinv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V J := ⟨hst.1.1, hst.1.2.1, hst.2⟩
      have hE := (hC.eqv_of_inv_blowup c hVv hI hinv).1
      have hsi := (hS.icl_rad c hVv hI hE hinv).1
      have h2 := (hS.sinv c hVv hI).mp hsi
      exact ⟨⟨(hM.qops hW ho hst.1 hst.1).2.2.2.1, h2.1.2.2⟩, h2.2⟩
    · intro V' J hoV' hne' hI' hQ hstr
      obtain ⟨R1, hR1⟩ := hne'
      have hV'v : Desingularization.LogRegularModels.IsNormalVariety V' := hV.openVar K V' V hVv hoV' ⟨R1, hR1⟩
      have hsi' : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c V' J := (hS.sinv c hV'v hI').mpr ⟨⟨hQ.1, hQ.2.1, fun m hm R hR p hp f hf d =>
        (hIc.span (R := R) (I := J R)).2.2.1 (subset_span _ _ (hstr m hm R hR p hp f hf d))⟩, hstr⟩
      exact ((hS.sinv c hVv hI).mp (hS.close c hVv hI hV'v hsi')).2
    · intro J hJ hcos
      obtain ⟨Jst, -, h⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.exists_isStrictlyStable_idealNorm_eq hV hA hG hC hP hId hS c hVv hI hJ hcos
      exact ⟨Jst, h⟩
    · intro J hQ
      constructor
      · intro hst w _ η hg
        exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.idealNorm_eq_of_isStable_of_isGaussPoint hV hA hG hC hP hId hIc hS c hVv hI hst hg
      · intro H
        obtain ⟨Jst, hsi, -, hsub, hn⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.exists_isStrictlyStable_idealNorm_eq hV hA hG hC hP hId hS c hVv hI hQ.1 hQ.2.2
        have hnorm : ∀ w ∈ F.tube V, Desingularization.LogRegularModels.idealNorm V Jst w = Desingularization.LogRegularModels.idealNorm V J w := fun w hw => by
          obtain ⟨η, hη, -⟩ := (hGaussPointUnique K j F W V c hW ho hI w hw).1
          rw [hn w hw η hη, H w hw η hη]
        have hicl := (hIntegralClosureEqOfNormEq K j F W V Jst J hW ho hsi.1 hQ.1 hnorm).1
        refine ⟨hQ, fun m hm R hR p hp f hf d => ?_⟩
        have hmem : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p := Or.inr ⟨m, hm, hp⟩
        have h1 := hsi.2 R hR p hmem f (hsub R hR hf) d
        rw [← hicl R hR]
        exact (hIc.span (R := R) (I := Jst R)).2.2.1 (subset_span _ _ h1)
  · have hV0 : ∀ R, R ∉ V := fun R hR => hne ⟨R, hR⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro J hst
      exact ⟨⟨(hM.qops hW ho hst.1 hst.1).2.2.2.1, fun m _ R hR => absurd hR (hV0 R)⟩,
        fun m _ R hR => absurd hR (hV0 R)⟩
    · intro V' J hoV' hne'
      obtain ⟨R1, hR1⟩ := hne'
      exact absurd (hoV'.1 hR1) (hV0 R1)
    · intro J hJ hcos
      refine ⟨J, ⟨⟨hJ, fun A hA _ hsp => absurd (hsp (hB.top hA.2.1)) (hV0 _), hcos⟩,
        fun m _ R hR => absurd hR (hV0 R)⟩, fun R hR => absurd hR (hV0 R), ?_⟩
      rintro w ⟨-, -, R, hR, -⟩
      exact absurd hR (hV0 R)
    · intro J hQ
      refine ⟨fun _ w hw => ?_, fun _ => ⟨hQ, fun m _ R hR => absurd hR (hV0 R)⟩⟩
      obtain ⟨-, -, R, hR, -⟩ := hw
      exact absurd hR (hV0 R)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.gaussPointSeparation_of_tubePointsSeparatedByIdealNorms (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hP : SeminormPointProperties k)
    (hM : NormalizedBlowupModelProperties k) (hId : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hKp : CoeffPreservationProperties k) (hKr : KrullProperty k) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k)
    (hGD : GoodDescendsFromGenericTranslate k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) (hIntegralClosureEqOfNormEq : BallPresentations.IntegralClosureEqOfNormEq k) (hSep : TubePointsSeparatedByIdealNorms k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointSeparation k := by
  intro K _ _ j F W V c hW ho hI w hw η hg
  have hStableIdealClosure := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.stableIdealClosureProperties_of_theories k hB hV hA hG hC hP hM hId hIc hS hGaussPointUnique hIntegralClosureEqOfNormEq K j F W V c hW ho hI
  refine ⟨fun w' hw' => ⟨fun hg' J hJ => ?_, fun H => ?_⟩, fun z hz ξ hξ hwz hηξ => ?_⟩
  · rw [(hStableIdealClosure.2.2.2 J hJ.1).mp hJ w' hw'.2 η hg', (hStableIdealClosure.2.2.2 J hJ.1).mp hJ w hw.2 η hg]
  · obtain ⟨⟨η', hη', -⟩, -⟩ := hGaussPointUnique K j F W V c hW ho hI w' hw'.2
    have hηt := (hGaussPointUnique K j F W V c hW ho hI w hw.2).2 η hg
    have hη't := (hGaussPointUnique K j F W V c hW ho hI w' hw'.2).2 η' hη'
    have hlt : Desingularization.LogRegularModels.idealNorm F.X F.π η < 1 := by
      rw [hηt.2.1, hw.1.2]; have h := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
      simpa using h
    have e : η = η' := hSep hW ho hηt.1 hη't.1 hlt (fun J hJ hcos => by
      obtain ⟨Jst, hst, -, hn⟩ := hStableIdealClosure.2.2.1 J hJ hcos
      calc Desingularization.LogRegularModels.idealNorm V J η = Desingularization.LogRegularModels.idealNorm V Jst w := (hn w hw.2 η hg).symm
        _ = Desingularization.LogRegularModels.idealNorm V Jst w' := (H Jst hst).symm
        _ = Desingularization.LogRegularModels.idealNorm V J η' := hn w' hw'.2 η' hη')
    rw [e]
    exact hη'
  · have hVv : Desingularization.LogRegularModels.IsNormalVariety V := isNormalVariety_of_isOpenSubspace hV (hM.var hW).1 ho hz
    obtain ⟨h1, h2, h3, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.gaussCenter_mem_spec_and_descends hB hV hA hG hC hP hM hId hIc hKp hKr hS hGD c hW ho hI hg hz hξ hwz hηξ
    exact ⟨((hV.gen hVv hz).1 h1).2, h2, h3⟩

end Desingularization.SemistableReduction.BallFamilies.GaussCenters
