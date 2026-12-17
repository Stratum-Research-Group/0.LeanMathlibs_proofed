import Desingularization.SemistableReduction.SeriesFamilies.CodimAtPointOfGaussNorm
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.PresentationWordMembership
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.PairScaling
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codAtOfCodimLE_of_gaussNormProperties (hG : BallFamilies.GaussNormProperties k) (hGam : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodAtOfCodimLE k := by
  intro K _ _ j F W V c W' hW hVW hInv hW' w hw z hz hwz m hcod
  obtain ⟨R, hR, hwR, l, hl, η, hη, ξ, hξ, hηξ, ρ, n, d, a, b, htr, hcond, hind⟩ := hcod
  obtain ⟨hWvar, -, hMod, -, -, -⟩ := hM.var hW
  obtain ⟨R₀', hR₀'V, -⟩ := hw.2.2
  have hVvar : Desingularization.LogRegularModels.IsNormalVariety V := hV.openVar K V W hWvar hVW ⟨R₀', hR₀'V⟩
  have H : Desingularization.LogRegularModels.IsNormalVariety W' ∧ (∀ R' ∈ W', ∀ p, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R' p → PreservesCoeffs p.τ R') ∧
      (∀ R' ∈ W', ∃ R₁ ∈ V, Desingularization.LogRegularModels.Dominates R' R₁) ∧
      (∀ z ∈ W', ∀ ξ ∈ W', w.HasCenter z → η.HasCenter ξ → ∀ l, c.IsPresentationWordAt z l →
        (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm w ((composeList l).τ f)) ∧ IsGenericTranslate (composeList l).τ z ξ) := by
    rcases hW' with rfl | ⟨J, hJ, hJcos, rfl⟩
    · exact ⟨hVvar, fun R' hR' p hp => (hCh.mapsCoeffsInto_of_isMember c hVvar hInv hR' hp).1,
        fun R' hR' => ⟨R', hR', le_rfl, fun _ h => h⟩,
        fun z hz ξ hξ hwz hηξ l hl => hGam.gen0 c hW hVW hInv w hw η hη z hz ξ hξ hwz hηξ l hl⟩
    · refine ⟨(hNb.var hVvar hJ.1).1, (hCh.eqv_of_inv_blowup c hVvar hInv hJ).2, fun R' hR' => ?_,
        fun z hz ξ hξ hwz hηξ l hl => hGam.gen c hW hVW hInv w hw η hη J hJ hJcos z hz ξ hξ hwz hηξ l hl⟩
      obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR'
      exact ⟨R₁, hR₁, hd⟩
  obtain ⟨hW'var, hEqv, hdom, hgam⟩ := H
  obtain rfl : R = z := hP.cen_uniq hW'var hR hz hwR hwz
  obtain ⟨A, hA, hzA, -⟩ := hV.pt hW'var hR
  have hzpt : IsPoint R := ⟨A, hA, hzA⟩
  obtain ⟨hzloc, -, -, hzN, -⟩ := hB.pt hzpt
  obtain ⟨τ, hτeq, hτmove⟩ := hSA.word_hom l
  have := (composeList l).fin
  have hτfun : (composeList l).τ = ⇑τ := funext fun f => (hτeq f).symm
  have hmem := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PairScaling.isMember_of_isPresentationWordAt c hl
  have hkeepP : ∀ p ∈ l, PreservesCoeffs p.τ R := fun p hp => hEqv R hR p (hmem p hp)
  have hkeep : PreservesCoeffs τ R := by
    have := hSA.word_keeps l (S := (R : Set K)) R.zero_mem hkeepP
    rwa [hτfun] at this
  have hME := fun p (hp : p ∈ l) =>
    hCh.mono_eqv c hW hVW hInv R hzpt (hdom R hR) p (hmem p hp) (hkeepP p hp)
  have hsc : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R, MapsToUnitMultiple R τ m := fun m hm => by
    have := hSA.word_scales l (R := R) hkeepP (fun p hp => (hME p hp).2 m hm)
    rwa [hτfun] at this
  obtain ⟨hηv, hGen⟩ := hgam R hR ξ hξ hwR hηξ l hl
  rw [hτfun] at hηv hGen hind
  have hzξ : IsLocalizationOf R ξ := (hB.spec_iff.1 hGen.1).2
  obtain ⟨R₁, hR₁, hd₁⟩ := hdom R hR
  obtain ⟨R₀, hR₀, hd₀⟩ := hMod.1 R₁ (hVW.1 hR₁)
  have hdz := dominates_trans hd₁ hd₀
  have hXopen : Desingularization.LogRegularModels.IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hV.pt F.var hR⟩
  obtain ⟨hπsub, -, T, -, ⟨f₀, hf₀T, hf₀⟩, hπT⟩ := hI.at_pt hXopen F.idl hR₀
  have hξloc := hP.cen_loc hηξ
  have hπz : Desingularization.LogRegularModels.pullback F.X F.π R = Desingularization.LogRegularModels.spanIn R (F.π R₀) := hI.pull_at F.var hR₀ hzloc hdz
  obtain ⟨R'', ⟨hR''s, hdξ⟩, -⟩ := hB.centre hξloc (hdz.1.trans hzξ.1)
  obtain ⟨hR''X, hR₀R''⟩ := (hV.gen F.var hR₀).1 hR''s
  have hπξ : Desingularization.LogRegularModels.pullback F.X F.π ξ = Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.pullback F.X F.π R) := by
    rw [hI.pull_at F.var hR''X hξloc hdξ, hI.gen F.var F.idl hR₀ hR''X hR₀R'', spanIn_spanIn_of_le hdξ.1, hπz,
      spanIn_spanIn_of_le hzξ.1]
  have hπR : Desingularization.LogRegularModels.pullback F.X F.π R ⊆ R := by rw [hπz]; exact spanIn_subset (hπsub.trans hdz.1)
  have hne : ∃ f ∈ Desingularization.LogRegularModels.pullback F.X F.π R, f ≠ 0 := ⟨f₀, by
    rw [hπz]; apply Submodule.subset_span; rw [hπT]; exact Submodule.subset_span hf₀T, hf₀⟩
  have hrad0 : (0 : K) ∈ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback F.X F.π R) :=
    ⟨R.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hradK : PreservesCoeffs τ (Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback F.X F.π R)) := by
    have := hSA.word_keeps l hrad0 fun p hp => hKp.krad p.τ (hkeepP p hp) hπR (hME p hp).1
    rwa [hτfun] at this
  have hradC : ∀ f ∈ Desingularization.LogRegularModels.pullback F.X F.π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback F.X F.π R)) (τ f) := fun f hf =>
    hradK f ⟨hπR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hmono : ∀ n ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) ξ, ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R, Desingularization.LogRegularModels.IsUnitIn ξ (n / m) := fun n hn => by
    obtain ⟨m, hm, hu, -⟩ := (hGD τ R ξ (Desingularization.LogRegularModels.pullback F.X F.π) hτmove hzpt hkeep hGen hπR hne hπξ hradC).1 n hn
    exact ⟨m, hm, hu⟩
  obtain ⟨N, U, N', U', hc, hr⟩ := exists_ratiosAlgIndependentAt_of_leadingCoeffsAlgIndep hG hzN hwR hηξ hzξ τ hkeep hηv hmono hsc n d a b hcond hind
  refine ⟨l, hl, ρ, N, U, N', U', htr, ?_, ?_⟩ <;> rw [hτfun]
  · exact hc
  · exact hr
