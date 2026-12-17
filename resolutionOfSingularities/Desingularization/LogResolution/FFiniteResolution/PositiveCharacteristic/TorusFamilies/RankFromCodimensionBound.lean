import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PresentationWordMembership
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledCoefficients
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem rankCodimOfCodimLE_of_gaussNormProperties (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RankCodimOfCodimLE k := by
  intro K _ _ j F W V c W' hW hVW hInv hW' w hw z hz hwz m hcod
  obtain ⟨hWvar, -, hMod, -, -, -⟩ := hM.var hW
  obtain ⟨R₀', hR₀'V, -⟩ := hw.2.2
  have hVvar : IsNormalSeparatedVariety V := hV.openVar K V W hWvar hVW ⟨R₀', hR₀'V⟩
  rcases hcod with ⟨R, hR, hwR, hun⟩ | ⟨R, hR, hwR, l, hl, η, hη, ξ, hξ, hηξ, ρ, n, d, a, b, htr, hcond, hind⟩
  · have hv : IsNormalSeparatedVariety W' := by
      rcases hW' with rfl | ⟨J, hJ, -, rfl⟩
      exacts [hVvar, (hNb.var hVvar hJ.1).1]
    obtain rfl : R = z := hP.cen_uniq hv hR hz hwR hwz
    exact Or.inl hun
  have H : IsNormalSeparatedVariety W' ∧ (∀ R' ∈ W', ∀ p, IsMember c R' p → Preserves p.τ R') ∧
      (∀ R' ∈ W', ∃ R₁ ∈ V, Dominates R' R₁) ∧
      (∀ z ∈ W', ∀ ξ ∈ W', w.HasCenterOn z → η.HasCenterOn ξ → ∀ l, c.IsPresentationWordAt z l →
        (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) ∧ IsGenericTranslate (wordExpansion l).τ z ξ) := by
    rcases hW' with rfl | ⟨J, hJ, hJcos, rfl⟩
    · exact ⟨hVvar, fun R' hR' p hp => (hCh.mapsCoeffsInto_of_isMember c hVvar hInv hR' hp).1,
        fun R' hR' => ⟨R', hR', le_rfl, fun _ h => h⟩,
        fun z hz ξ hξ hwz hηξ l hl => hGam.gen0 c hW hVW hInv w hw η hη z hz ξ hξ hwz hηξ l hl⟩
    · refine ⟨(hNb.var hVvar hJ.1).1, (hCh.isEquivariant_and_blowup_of_isStable c hVvar hInv hJ).2, fun R' hR' => ?_,
        fun z hz ξ hξ hwz hηξ l hl => hGam.gen c hW hVW hInv w hw η hη J hJ hJcos z hz ξ hξ hwz hηξ l hl⟩
      obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hR'
      exact ⟨R₁, hR₁, hd⟩
  obtain ⟨hW'var, hEqv, hdom, hgam⟩ := H
  obtain rfl : R = z := hP.cen_uniq hW'var hR hz hwR hwz
  obtain ⟨A, hA, hzA, -⟩ := hV.pt hW'var hR
  have hzpt : IsPoint R := ⟨A, hA, hzA⟩
  obtain ⟨hzloc, -, -, hzN, -⟩ := hB.pt hzpt
  obtain ⟨τ, hτeq, hτmove⟩ := hSA.word_hom l
  have := (wordExpansion l).fin
  have hτfun : (wordExpansion l).τ = ⇑τ := funext fun f => (hτeq f).symm
  have hmem := isMember_of_isPresentationWordAt c hl
  have hkeepP : ∀ p ∈ l, Preserves p.τ R := fun p hp => hEqv R hR p (hmem p hp)
  have hkeep : Preserves τ R := by
    have := hSA.word_keeps l (S := (R : Set K)) R.zero_mem hkeepP
    rwa [hτfun] at this
  have hME := fun p (hp : p ∈ l) =>
    hCh.mono_eqv c hW hVW hInv R hzpt (hdom R hR) p (hmem p hp) (hkeepP p hp)
  have hsc : ∀ m ∈ monomials (pullback F.X F.π) R, IsUnitMultiple R τ m := fun m hm => by
    have := hSA.word_scales l (R := R) hkeepP (fun p hp => (hME p hp).2 m hm)
    rwa [hτfun] at this
  obtain ⟨hηv, hGen⟩ := hgam R hR ξ hξ hwR hηξ l hl
  rw [hτfun] at hηv hGen hind
  have hzξ : IsLocalizationOf R ξ := (hB.spec_iff.1 hGen.1).2
  obtain ⟨R₁, hR₁, hd₁⟩ := hdom R hR
  obtain ⟨R₀, hR₀, hd₀⟩ := hMod.1 R₁ (hVW.1 hR₁)
  have hdz := dominates_trans hd₁ hd₀
  have hXopen : IsOpenIn F.X F.X := ⟨subset_rfl, fun R hR => hV.pt F.var hR⟩
  obtain ⟨hπsub, -, T, -, ⟨f₀, hf₀T, hf₀⟩, hπT⟩ := hI.at_pt hXopen F.idl hR₀
  have hξloc := hP.cen_loc hηξ
  have hπz : pullback F.X F.π R = spanIn R (F.π R₀) := hI.pull_at F.var hR₀ hzloc hdz
  obtain ⟨R'', ⟨hR''s, hdξ⟩, -⟩ := hB.centre hξloc (hdz.1.trans hzξ.1)
  obtain ⟨hR''X, hR₀R''⟩ := (hV.gen F.var hR₀).1 hR''s
  have hπξ : pullback F.X F.π ξ = spanIn ξ (pullback F.X F.π R) := by
    rw [hI.pull_at F.var hR''X hξloc hdξ, hI.gen F.var F.idl hR₀ hR''X hR₀R'', spanIn_spanIn_of_le hdξ.1, hπz,
      spanIn_spanIn_of_le hzξ.1]
  have hπR : pullback F.X F.π R ⊆ R := by rw [hπz]; exact spanIn_subset (hπsub.trans hdz.1)
  have hne : ∃ f ∈ pullback F.X F.π R, f ≠ 0 := ⟨f₀, by
    rw [hπz]; apply Submodule.subset_span; rw [hπT]; exact Submodule.subset_span hf₀T, hf₀⟩
  have hrad0 : (0 : K) ∈ radicalIn R (pullback F.X F.π R) :=
    ⟨R.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hradK : Preserves τ (radicalIn R (pullback F.X F.π R)) := by
    have := hSA.word_keeps l hrad0 fun p hp => hKp.krad p.τ (hkeepP p hp) hπR (hME p hp).1
    rwa [hτfun] at this
  have hradC : ∀ f ∈ pullback F.X F.π R, HasCoeffsIn (radicalIn R (pullback F.X F.π R)) (τ f) := fun f hf =>
    hradK f ⟨hπR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hmono : ∀ n ∈ monomials (pullback F.X F.π) ξ, ∃ m ∈ monomials (pullback F.X F.π) R, IsUnitIn ξ (n / m) := fun n hn => by
    obtain ⟨m, hm, hu, -⟩ := (hGD τ R ξ (pullback F.X F.π) hτmove hzpt hkeep hGen hπR hne hπξ hradC).1 n hn
    exact ⟨m, hm, hu⟩
  obtain ⟨N, U, N', U', hc, hr⟩ := exists_ratiosAlgIndependent_of_leadingCoeffs hG hzN hwR hηξ hzξ τ hkeep hηv hmono hsc n d a b hcond hind
  refine Or.inr ⟨l, hl, ρ, N, U, N', U', htr, ?_, ?_⟩ <;> rw [hτfun]
  · exact hc
  · exact hr
