import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointBoundsIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBoundAndGaussPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem eq_of_isGenericTranslate (hB : SpecLocalizationProperties vk) {σ : Type} {τ : K → MvPowerSeries σ K} {z ξ ξ' : Subalgebra vk.integer K}
    (h : IsGenericTranslate τ z ξ) (h' : IsGenericTranslate τ z ξ') : ξ = ξ' := by
  have hz : z ≤ ξ := (hB.spec_iff.1 h.1).2.1
  have hz' : z ≤ ξ' := (hB.spec_iff.1 h'.1).2.1
  obtain ⟨p, _, hp, e, -⟩ := hB.atPrime hz h.1
  obtain ⟨p', _, hp', e', -⟩ := hB.atPrime hz' h'.1
  have hpp : p = p' := by
    ext a
    rw [hp a, hp' a, h.2 a a.2, h'.2 a a.2]
  rw [e, e', hpp]

theorem hasCenter_of_dominates {w : SeminormPoint vk K} {x y : Subalgebra vk.integer K} (hw : w.HasCenter x) (hd : Dominates x y) : w.HasCenter y := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  constructor
  · intro hlt hU
    have hUx : IsUnitIn x f := ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
    exact ((hw.2 f (hd.1 hf)).2.1 hlt) hUx
  · intro hn
    exact (hw.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hn⟩).2

theorem span_mono {R R' : Subalgebra vk.integer K} (hR : R ≤ R') {S S' : Set K} (hS : S ⊆ S') :
    span R S ⊆ span R' S' := by
  intro x hx
  unfold span at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hS hy)
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a b _ hb =>
    have hab : a • b = (⟨a, hR a.2⟩ : R') • b := rfl
    rw [hab]
    exact Submodule.smul_mem _ _ hb

theorem dominates_trans {a b c : Subalgebra vk.integer K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, fun _ hf => h1.2 (h2.2 hf)⟩

theorem pullback_subset_of_dominates {X : ModelSpace vk K} {J : IdealSheaf vk K} {x y : Subalgebra vk.integer K} (hd : Dominates x y) :
    pullback X J y ⊆ pullback X J x :=
  span_mono hd.1 (fun _ ⟨R, hR, hyR, hf⟩ => ⟨R, hR, dominates_trans hd hyR, hf⟩)

end

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem normalizedBlowup_isAdmissibleBlowup_and_tube_eq (hL : CubeTowers.AlgebraicLemmas vk) (A : LocalizedFrame vk) {s : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) :
    IsSeparatedVariety A.variety ∧ A.F.IsAdmissibleBlowup A.variety ∧ IsOpenSubspace A.variety A.variety ∧ A.F.IsAdmissibleBlowup (normalizedBlowup A.variety s) ∧ IsSeparatedVariety (normalizedBlowup A.variety s) ∧
    A.F.G.IsCoveredByHomogeneousCharts (normalizedBlowup A.variety s) ∧ IsModification (normalizedBlowup A.variety s) A.variety ∧ A.F.IsAdmissibleIdeal (normalizedBlowup A.variety s) A.boundaryIdeal ∧
    A.F.tube (normalizedBlowup A.variety s) = A.F.tube A.variety ∧ IsOpenSubspace (normalizedBlowup A.variety s) (normalizedBlowup A.variety s) ∧
    ∀ R, (R ∈ normalizedBlowup A.variety s ∧ (1 : A.K) ∈ A.boundaryIdeal R) ↔ (R ∈ A.variety ∧ (1 : A.K) ∈ A.F.π R) := by
  have hX : IsSeparatedVariety A.variety := A.F.var
  have hMX : A.F.IsAdmissibleBlowup A.variety := (hL.model.self A.F).1
  have hMs : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety s) := hL.model.isModel_normalizedBlowup hMX hs.1
  obtain ⟨hVs, hIs, hMod, hQπ, htube, hone⟩ := hL.model.var hMs
  exact ⟨hX, hMX, isOpenIn_self hL.var hX, hMs, hVs, hIs, hMod, hQπ, htube, isOpenIn_self hL.var hVs, hone⟩

theorem exists_presentationChain_normalizedBlowup (hL : CubeTowers.AlgebraicLemmas vk) (hF : CubeTowers.FamilyLemmas vk) (A : LocalizedFrame vk) {s : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) :
    ∃ c' : PresentationChain A.F (normalizedBlowup A.variety s), c'.tor = A.c.tor ∧ SamePresentations A.c c' ∧ IsEquivariant A.c (normalizedBlowup A.variety s) ∧
      IsEquivariant c' (normalizedBlowup A.variety s) := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, -, -, -, hos, -⟩ := normalizedBlowup_isAdmissibleBlowup_and_tube_eq hL A hs
  obtain ⟨-, c', htor, hsame⟩ := hF.chainLifts A.c hMX hoX A.F.inv s (normalizedBlowup A.variety s) hs hos
  have hInv : IsStable A.c A.variety s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  exact ⟨c', htor, hsame, (hF.chainProperties.isEquivariant_and_isEquivariant_blowup A.c hX A.F.inv hInv).2,
    (hF.chainProperties.isEquivariant_and_isEquivariant_blowup c' hVs hIs (hF.chainProperties.pi c' hMs hos hIs).1).1⟩

theorem exists_isPresentationWordAt_normalizedBlowup (hL : CubeTowers.AlgebraicLemmas vk) (hF : CubeTowers.FamilyLemmas vk) (A : LocalizedFrame vk) {s : IdealSheaf vk A.K} (hs : A.IsStableIdeal s)
    {R : Subalgebra vk.integer A.K} (hR : R ∈ normalizedBlowup A.variety s) :
    ∃ l, A.c.IsPresentationWordAt R l ∧ (∀ p ∈ l, MapsCoeffsInto p.τ R) ∧ MapsCoeffsInto (expansionOfList l).τ R ∧
      (∀ p ∈ l, ∀ f ∈ A.boundaryIdeal R, HasCoeffsIn (radical R (A.boundaryIdeal R)) (p.τ f)) ∧ (∀ p ∈ l, ∀ m ∈ monomials A.boundaryIdeal R, ScalesByUnit R p.τ m) ∧
      (∀ J, A.IsStableIdeal J → ∀ p ∈ l, MapsCoeffsInto p.τ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (pullback A.variety J R))) := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, hMod, -, -, hos, -⟩ := normalizedBlowup_isAdmissibleBlowup_and_tube_eq hL A hs
  obtain ⟨c', htor, hsame, hEqc, hEqc'⟩ := exists_presentationChain_normalizedBlowup hL hF A hs
  obtain ⟨l, hl⟩ := hF.chainProperties.word_ex c' hVs hR
  have hok := hF.chainProperties.word_ok c' hR hl
  have hkp : ∀ p ∈ l, MapsCoeffsInto p.τ R := fun p hp => (hF.chainProperties.mapsCoeffsInto_of_isMember c' hVs hIs hR (hok.1 p hp)).1
  have hπc := (hF.chainProperties.pi c' hMs hos hIs).2 R hR
  refine ⟨l, wordAt_of_sameAt hsame htor hR hl, hkp, hF.seriesExpansion_exists.word_keeps l R.zero_mem hkp,
    fun p hp => (hπc p (hok.1 p hp)).1, fun p hp => (hπc p (hok.1 p hp)).2, fun J hJ p hp => ?_⟩
  have hInvJ : IsStable A.c A.variety J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hInvP : IsStable A.c (normalizedBlowup A.variety s) (pullback A.variety J) := (hF.stability.pullI A.c hX A.F.inv hVs hIs hMod.1 hEqc).1 hInvJ
  have hSI : IsStrictlyStable c' (normalizedBlowup A.variety s) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (pullback A.variety J)) :=
    (hF.stability.icl_rad c' hVs hIs hEqc' (isStable_of_samePresentations hsame hInvP)).1
  exact hSI.2 R hR p (hok.1 p hp)

theorem hasLogCoordinates_descend_of_isGaussPoint (hL : CubeTowers.AlgebraicLemmas vk) (hF : CubeTowers.FamilyLemmas vk) (A : LocalizedFrame vk) {s : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) {z ζ : A.Point}
    (hz : z ∈ A.F.tube A.variety) (hg : A.c.IsGaussPoint z ζ) {z₀ ξ : Subalgebra vk.integer A.K} (hz₀ : IsCenterOnModel A.F s z z₀)
    (hξ : IsCenterOnModel A.F s ζ ξ) :
    (HasLogCoordinates A.boundaryIdeal ξ → HasLogCoordinates A.boundaryIdeal z₀) ∧ (∀ m ∈ monomials A.boundaryIdeal ξ, ∃ m' ∈ monomials A.boundaryIdeal z₀, IsUnitIn ξ (m / m')) ∧
    (∀ J, A.IsStableIdeal J → IsPrincipalAt (pullback A.variety J) ξ → IsPrincipalAt (pullback A.variety J) z₀) ∧ ξ ∈ spec z₀ := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, hMod, -, htube, hos, hone⟩ := normalizedBlowup_isAdmissibleBlowup_and_tube_eq hL A hs
  obtain ⟨c', htor, hsame, hEqc, hEqc'⟩ := exists_presentationChain_normalizedBlowup hL hF A hs
  have hz' : z ∈ A.F.tube (normalizedBlowup A.variety s) := by rw [htube]; exact hz
  have hg' : c'.IsGaussPoint z ζ := (hF.gaussPointProperties.same A.c c' hMX hoX A.F.inv hVs hMod.1 hEqc rfl hsame
    (fun R hR h1 => ((hone R).1 ⟨hR, h1⟩).1) z hz' ζ).2 hg
  have hGaussPoint := hF.gaussPointProperties.gaussPointOfAdmissibleBlowup c' hMs hos hIs z hz' ζ hg' z₀ hz₀.1 ξ hξ.1 hz₀.2 hξ.2
  refine ⟨hGaussPoint.2.1, hGaussPoint.2.2.2.1, fun J hJ hP => ?_, hGaussPoint.1⟩
  have hInvJ : IsStable A.c A.variety J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hInvP : IsStable A.c (normalizedBlowup A.variety s) (pullback A.variety J) := (hF.stability.pullI A.c hX A.F.inv hVs hIs hMod.1 hEqc).1 hInvJ
  have hSI : IsStrictlyStable c' (normalizedBlowup A.variety s) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (pullback A.variety J)) :=
    (hF.stability.icl_rad c' hVs hIs hEqc' (isStable_of_samePresentations hsame hInvP)).1
  obtain ⟨g, hgξ⟩ := hP
  have hNξ : IsNormal ξ := (hL.base.pt (isPoint_of_mem_variety hL.var hVs hξ.1)).2.1
  have hPξ : IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (pullback A.variety J)) ξ := ⟨g, integralClosureIdeal_span_singleton_of_isNormal hL.icl hNξ hgξ⟩
  obtain ⟨g', hg'⟩ := hGaussPoint.2.2.2.2.2.1 _ hSI hPξ
  have hNz : IsNormal z₀ := (hL.base.pt (isPoint_of_mem_variety hL.var hVs hz₀.1)).2.1
  obtain ⟨hIdealSubset, hIs', -⟩ := hL.idls.at_pt hos hInvP.1 hz₀.1
  exact ⟨g', eq_span_singleton_of_integralClosureIdeal_eq hL.icl hNz hIdealSubset hIs' hg'⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
