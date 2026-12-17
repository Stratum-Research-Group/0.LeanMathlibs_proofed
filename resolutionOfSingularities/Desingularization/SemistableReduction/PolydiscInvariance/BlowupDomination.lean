import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.PrincipalIntegralClosure
import Desingularization.SemistableReduction.PolydiscInvariance.GaussPointHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem eq_of_gen (hB : SubalgebraSpectrumProperties k) {σ : Type} {τ : K → MvPowerSeries σ K} {z ξ ξ' : Subalgebra k K}
    (h : IsGenericTranslate τ z ξ) (h' : IsGenericTranslate τ z ξ') : ξ = ξ' := by
  have hz : z ≤ ξ := (hB.spec_iff.1 h.1).2.1
  have hz' : z ≤ ξ' := (hB.spec_iff.1 h'.1).2.1
  obtain ⟨p, _, hp, e, -⟩ := hB.atPrime hz h.1
  obtain ⟨p', _, hp', e', -⟩ := hB.atPrime hz' h'.1
  have hpp : p = p' := by
    ext a
    rw [hp a, hp' a, h.2 a a.2, h'.2 a a.2]
  rw [e, e', hpp]

theorem hasCenter_of_dominates {w : Desingularization.LogRegularModels.SeminormPoint k K} {x y : Subalgebra k K} (hw : w.HasCenter x) (hd : Desingularization.LogRegularModels.Dominates x y) : w.HasCenter y := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  constructor
  · intro hlt hU
    have hUx : Desingularization.LogRegularModels.IsUnitIn x f := ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
    exact ((hw.2 f (hd.1 hf)).2.1 hlt) hUx
  · intro hn
    exact (hw.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hn⟩).2

theorem spanIn_mono {R R' : Subalgebra k K} (hR : R ≤ R') {S S' : Set K} (hS : S ⊆ S') :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R' S' := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hS hy)
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a b _ hb =>
    have e : a • b = (⟨a, hR a.2⟩ : R') • b := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hb

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates a b) (h2 : Desingularization.LogRegularModels.Dominates b c) : Desingularization.LogRegularModels.Dominates a c :=
  ⟨h2.1.trans h1.1, fun _ hf => h1.2 (h2.2 hf)⟩

theorem pull_subset_of_dominates {X : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {x y : Subalgebra k K} (hd : Desingularization.LogRegularModels.Dominates x y) :
    Desingularization.LogRegularModels.pullback X J y ⊆ Desingularization.LogRegularModels.pullback X J x :=
  spanIn_mono hd.1 (fun _ ⟨R, hR, hyR, hf⟩ => ⟨R, hR, dominates_trans hd hyR, hf⟩)

end

variable [Desingularization.PerfectBaseField k]

theorem space_and_blowup_properties (hL : Cubes.LocalAlgebraInputs k) (A : LocalizedFrame k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) :
    Desingularization.LogRegularModels.IsNormalVariety A.space ∧ A.F.IsNormalizedBlowupModel A.space ∧ Desingularization.LogRegularModels.IsOpenSubspace A.space A.space ∧ A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space s) ∧ Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space s) ∧
    A.F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup A.space s) ∧ IsProperBirational (Desingularization.LogRegularModels.normalizedBlowup A.space s) A.space ∧ A.F.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space s) A.uniformizerIdeal ∧
    A.F.tube (Desingularization.LogRegularModels.normalizedBlowup A.space s) = A.F.tube A.space ∧ Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.normalizedBlowup A.space s) ∧
    ∀ R, (R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s ∧ (1 : A.K) ∈ A.uniformizerIdeal R) ↔ (R ∈ A.space ∧ (1 : A.K) ∈ A.F.π R) := by
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hMX : A.F.IsNormalizedBlowupModel A.space := (hL.model.self A.F).1
  have hMs : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space s) := hL.model.isModel_blowup hMX hs.1
  obtain ⟨hVs, hIs, hMod, hQπ, htube, hone⟩ := hL.model.var hMs
  exact ⟨hX, hMX, isOpenSubspace_self hL.var hX, hMs, hVs, hIs, hMod, hQπ, htube, isOpenSubspace_self hL.var hVs, hone⟩

theorem exists_chain_on_blowup_sameAt (hL : Cubes.LocalAlgebraInputs k) (hF : Cubes.FamilyResults k) (A : LocalizedFrame k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) :
    ∃ c' : PresentationChain A.F (Desingularization.LogRegularModels.normalizedBlowup A.space s), c'.tor = A.c.tor ∧ SamePresentations A.c c' ∧ IsEquivariant A.c (Desingularization.LogRegularModels.normalizedBlowup A.space s) ∧
      IsEquivariant c' (Desingularization.LogRegularModels.normalizedBlowup A.space s) := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, -, -, -, hos, -⟩ := space_and_blowup_properties hL A hs
  obtain ⟨-, c', htor, hsame⟩ := hF.chainLifts A.c hMX hoX A.F.inv s (Desingularization.LogRegularModels.normalizedBlowup A.space s) hs hos
  have hInv : IsStable A.c A.space s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  exact ⟨c', htor, hsame, (hF.chainProperties.eqv_of_inv_blowup A.c hX A.F.inv hInv).2,
    (hF.chainProperties.eqv_of_inv_blowup c' hVs hIs (hF.chainProperties.pi c' hMs hos hIs).1).1⟩

theorem exists_wordAt (hL : Cubes.LocalAlgebraInputs k) (hF : Cubes.FamilyResults k) (A : LocalizedFrame k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s)
    {R : Subalgebra k A.K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) :
    ∃ l, A.c.IsPresentationWordAt R l ∧ (∀ p ∈ l, PreservesCoeffs p.τ R) ∧ PreservesCoeffs (composeList l).τ R ∧
      (∀ p ∈ l, ∀ f ∈ A.uniformizerIdeal R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (A.uniformizerIdeal R)) (p.τ f)) ∧ (∀ p ∈ l, ∀ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R, MapsToUnitMultiple R p.τ m) ∧
      (∀ J, A.IsStable J → ∀ p ∈ l, PreservesCoeffs p.τ (Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.pullback A.space J R))) := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, hMod, -, -, hos, -⟩ := space_and_blowup_properties hL A hs
  obtain ⟨c', htor, hsame, hEqc, hEqc'⟩ := exists_chain_on_blowup_sameAt hL hF A hs
  obtain ⟨l, hl⟩ := hF.chainProperties.word_ex c' hVs hR
  have hok := hF.chainProperties.word_ok c' hR hl
  have hkp : ∀ p ∈ l, PreservesCoeffs p.τ R := fun p hp => (hF.chainProperties.mapsCoeffsInto_of_isMember c' hVs hIs hR (hok.1 p hp)).1
  have hπc := (hF.chainProperties.pi c' hMs hos hIs).2 R hR
  refine ⟨l, wordAt_of_sameAt hsame htor hR hl, hkp, hF.seriesExpansion_exists.word_keeps l R.zero_mem hkp,
    fun p hp => (hπc p (hok.1 p hp)).1, fun p hp => (hπc p (hok.1 p hp)).2, fun J hJ p hp => ?_⟩
  have hInvJ : IsStable A.c A.space J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hInvP : IsStable A.c (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.pullback A.space J) := (hF.stability.pullI A.c hX A.F.inv hVs hIs hMod.1 hEqc).1 hInvJ
  have hSI : IsStrictlyStable c' (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.LogRegularModels.pullback A.space J)) :=
    (hF.stability.icl_rad c' hVs hIs hEqc' (inv_of_sameAt hsame hInvP)).1
  exact hSI.2 R hR p (hok.1 p hp)

theorem descend_of_isGauss (hL : Cubes.LocalAlgebraInputs k) (hF : Cubes.FamilyResults k) (A : LocalizedFrame k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) {z ζ : A.Point}
    (hz : z ∈ A.F.tube A.space) (hg : A.c.IsGaussPoint z ζ) {z₀ ξ : Subalgebra k A.K} (hz₀ : IsCenterOnNormalizedBlowup A.F s z z₀)
    (hξ : IsCenterOnNormalizedBlowup A.F s ζ ξ) :
    (Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal ξ → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal z₀) ∧ (∀ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal ξ, ∃ m' ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal z₀, Desingularization.LogRegularModels.IsUnitIn ξ (m / m')) ∧
    (∀ J, A.IsStable J → IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) ξ → IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) z₀) ∧ ξ ∈ Desingularization.LogRegularModels.spec z₀ := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, hMod, -, htube, hos, hone⟩ := space_and_blowup_properties hL A hs
  obtain ⟨c', htor, hsame, hEqc, hEqc'⟩ := exists_chain_on_blowup_sameAt hL hF A hs
  have hz' : z ∈ A.F.tube (Desingularization.LogRegularModels.normalizedBlowup A.space s) := by rw [htube]; exact hz
  have hg' : c'.IsGaussPoint z ζ := (hF.gaussPointProperties.same A.c c' hMX hoX A.F.inv hVs hMod.1 hEqc rfl hsame
    (fun R hR h1 => ((hone R).1 ⟨hR, h1⟩).1) z hz' ζ).2 hg
  have hGaussPoint := hF.gaussPointProperties.gaussPointOfNormalizedBlowup c' hMs hos hIs z hz' ζ hg' z₀ hz₀.1 ξ hξ.1 hz₀.2 hξ.2
  refine ⟨hGaussPoint.2.1, hGaussPoint.2.2.2.1, fun J hJ hP => ?_, hGaussPoint.1⟩
  have hInvJ : IsStable A.c A.space J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hInvP : IsStable A.c (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.pullback A.space J) := (hF.stability.pullI A.c hX A.F.inv hVs hIs hMod.1 hEqc).1 hInvJ
  have hSI : IsStrictlyStable c' (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.LogRegularModels.pullback A.space J)) :=
    (hF.stability.icl_rad c' hVs hIs hEqc' (inv_of_sameAt hsame hInvP)).1
  obtain ⟨g, hgξ⟩ := hP
  have hNξ : IsNormal ξ := (hL.base.pt (isPoint_of_mem hL.var hVs hξ.1)).2.1
  have hPξ : IsPrincipalAt (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.LogRegularModels.pullback A.space J)) ξ := ⟨g, integralClosure_spanIn_singleton_eq hL.icl hNξ hgξ⟩
  obtain ⟨g', hg'⟩ := hGaussPoint.2.2.2.2.2.1 _ hSI hPξ
  have hNz : IsNormal z₀ := (hL.base.pt (isPoint_of_mem hL.var hVs hz₀.1)).2.1
  obtain ⟨hIdealSubset, hIs', -⟩ := hL.idls.at_pt hos hInvP.1 hz₀.1
  exact ⟨g', eq_spanIn_singleton_of_integralClosure_eq hL.icl hNz hIdealSubset hIs' hg'⟩

end Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
