import Desingularization.SemistableReduction.SeriesFamilies.GaussPointEquivariance
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.GaussFormulaNormalizedBlowup
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GaussCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isPresentationWordAt_of_samePresentations {F' : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V' : Desingularization.LogRegularModels.Model k K} (hT : HasTorusPresentations k) {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V} {c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' V'}
    (hG' : F'.G = F.G) (hs : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.SamePresentations c c') {S : Subalgebra k K} (hS : S ∈ V') {l : List (LocalPresentation k K)}
    (hl : c'.IsPresentationWordAt S l) : c.IsPresentationWordAt S l := by
  have htor : c'.tor = c.tor := by
    have h1 := c'.isTor
    rw [hG'] at h1
    exact hT.congr h1 c.isTor
  obtain ⟨l', rfl, h2⟩ := hl
  refine ⟨l', by rw [htor], ?_⟩
  exact forall₂_trans (fun m m' p (hmm' : ∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) (hp : p ∈ m'.presentationsAt S) => by
    rw [hmm' S hS] at hp; exact hp) hs h2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isGaussPoint_iff_of_samePresentations_of_isEquivariant (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hP : SeminormPointProperties k)
    (hM : NormalizedBlowupModelProperties k) (hId : CoherentIdealProperties k) (hT : HasTorusPresentations k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) {W : Desingularization.LogRegularModels.Model k K} {F' : Desingularization.LogRegularModels.TorusInvariantPair k K j}
    {V' : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' V') (hW : F.IsNormalizedBlowupModel W) (ho : Desingularization.LogRegularModels.IsOpenSubspace V W)
    (hI : F.G.IsCoveredByInvariantCharts V) (hV' : Desingularization.LogRegularModels.IsNormalVariety V') (hov : LiesOver V' V) (hE : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant c V') (hG' : F'.G = F.G)
    (hs : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.SamePresentations c c') (hu : ∀ R ∈ V', (1 : K) ∈ Desingularization.LogRegularModels.pullback F.X F.π R → R ∈ V) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hwt : w ∈ F.tube V')
    (η : Desingularization.LogRegularModels.SeminormPoint k K) : c'.IsGaussPoint w η ↔ c.IsGaussPoint w η := by
  have hMv := hM.var hW
  obtain ⟨hwX, hw1, R, hRV', hwR⟩ := hwt
  obtain ⟨R₀, hR₀V, hdom⟩ := hov R hRV'
  have hw0 : w.HasCenter R₀ := hasCenter_of_dominates_of_hasCenter hwR hdom
  have hVv : Desingularization.LogRegularModels.IsNormalVariety V := isNormalVariety_of_isOpenSubspace hV hMv.1 ho hR₀V
  have hRloc : IsLocalSubalgebra R := (hB.pt (isPoint_of_mem hV hV' hRV')).1
  have hwtV : w ∈ F.tube V := ⟨hwX, hw1, R₀, hR₀V, hw0⟩
  obtain ⟨⟨η₀, hη₀, huniq⟩, hL2⟩ := hGaussPointUnique K j F W V c hW ho hI w hwtV
  obtain ⟨hη₀X, hη₀1, -⟩ := (hL2 η₀ hη₀).1
  have hR0 : ∀ {l : List (LocalPresentation k K)}, c'.IsPresentationWordAt R l → c.IsPresentationWordAt R l ∧ c.IsPresentationWordAt R₀ l ∧ PreservesCoeffs (composeList l).τ R :=
    fun {l} hl => by
      have hlc := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isPresentationWordAt_of_samePresentations hT hG' hs hRV' hl
      refine ⟨hlc, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isPresentationWordAt_of_presentationsAt_eq (fun m => hC.at_dom m hVv hR₀V hRloc hdom) hlc, ?_⟩
      exact preservesCoeffs_composeList hA fun p hp => hE R hRV' p (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isMember_of_isPresentationWordAt hlc p hp)
  obtain ⟨l, hl⟩ := hC.word_ex c' hV' hRV'
  obtain ⟨-, hl0, hK⟩ := hR0 hl
  obtain ⟨hle0, hη₀V, hf0⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.le_and_gaussFormula_of_isGaussPoint hA hG hC hP c hVv hI hη₀ hR₀V hw0 hl0
  have hwW : w.R ∈ W := ((hMv.2.2.2.2.2 w.R).2 ⟨hwX, hw1⟩).1
  have hwspec : w.R ∈ Desingularization.LogRegularModels.spec R₀ := (hV.gen hMv.1 (ho.1 hR₀V)).2 ⟨hwW, hw0.1⟩
  have hloc : IsLocalizationOf R₀ w.R := (hB.spec_iff.mp hwspec).2
  have hνR := isNonarchimedeanMulSeminorm_gaussNorm_composeList hA hG (isNoetherianRing_of_mem hB hV hV' hRV') (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hwR) hK
  obtain ⟨hle, hf⟩ := gaussFormula_extend (ν := fun f => gaussNorm w.v ((composeList l).τ f)) hwR.1 hloc hdom.1 hle0 hνR
    (fun b hb => le_gaussNorm_composeList hA hG (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hwR) hK (hdom.1 hb)) hf0
  have hη₀V' : η₀.R ∈ V' := by
    obtain ⟨O, hOval, hOdom⟩ := hB.val_ex (hP.loc η₀)
    have hOloc : IsLocalSubalgebra O := (hB.val hOval).1
    obtain ⟨R', ⟨hR'spec, hOR'⟩, -⟩ := hB.centre hOloc (le_trans hle hOdom.1)
    have hR'V' : R' ∈ V' := ((hV.gen hV' hRV').1 hR'spec).1
    have hR'loc : IsLocalSubalgebra R' := (hB.spec_iff.mp hR'spec).1
    obtain ⟨R₁, hR₁V, hR'R₁⟩ := hov R' hR'V'
    obtain rfl := hV.dom_eq hVv hR₁V hη₀V hOloc (dominates_trans hOR' hR'R₁) hOdom
    have h1 : (1 : K) ∈ Desingularization.LogRegularModels.pullback F.X F.π R' := by
      rw [hId.pull_at F.var hη₀X hR'loc hR'R₁]
      exact subset_span _ _ hη₀1
    have hR'V := hu R' hR'V' h1
    obtain rfl := hV.dom_eq hVv hR'V hη₀V hOloc hOR' hOdom
    exact hR'V'
  have hA' : c'.IsGaussPoint w η₀ := ⟨R, hRV', hwR, hle, hη₀V', l, hl, hf⟩
  constructor
  · rintro ⟨R2, hR2V', hwR2, hR2le, hηV', l2, hl2, hf2⟩
    obtain rfl := hP.cen_uniq hV' hRV' hR2V' hwR hwR2
    obtain ⟨-, hl20, hK2⟩ := hR0 hl2
    have hkp : ∀ {l : List (LocalPresentation k K)}, c'.IsPresentationWordAt R l → ∀ p ∈ l, PreservesCoeffs p.τ R := fun {l} hl p hp =>
      hE R hRV' p (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isMember_of_isPresentationWordAt (hR0 hl).1 p hp)
    have hagree : ∀ f ∈ R, η.v f = η₀.v f := by
      intro f hfR
      rw [hf2 f hfR, hf f hfR]
      exact gaussNorm_eq_of_coeffSpan_eq hG (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hwR) hK2 hK hfR
        (hC.wordAt_eq c hVv hR₀V hdom.1 (hkp hl2) (hkp hl) hl20 hl0 {f})
    have e : η = η₀ := hG.pt_ext ((hV.gen hV' hRV').2 ⟨hηV', hR2le⟩) ((hV.gen hV' hRV').2 ⟨hη₀V', hle⟩) hagree
    rw [e]
    exact hη₀
  · intro h
    rw [huniq η h]
    exact hA'

end Desingularization.SemistableReduction.BallFamilies.GaussCenters
