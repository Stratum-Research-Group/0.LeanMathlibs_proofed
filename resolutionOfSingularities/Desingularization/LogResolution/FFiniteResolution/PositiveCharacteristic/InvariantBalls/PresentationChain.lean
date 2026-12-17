import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussPointDomination
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UnitRadiusHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem isGenericTranslate_unique (hB : SubalgebraSpecProperties k) {σ : Type} {τ : K → MvPowerSeries σ K} {z ξ ξ' : Subalgebra k K}
    (h : IsGenericTranslate τ z ξ) (h' : IsGenericTranslate τ z ξ') : ξ = ξ' := by
  have hz : z ≤ ξ := (hB.spec_iff.1 h.1).2.1
  have hz' : z ≤ ξ' := (hB.spec_iff.1 h'.1).2.1
  obtain ⟨p, _, hp, e, -⟩ := hB.atPrime hz h.1
  obtain ⟨p', _, hp', e', -⟩ := hB.atPrime hz' h'.1
  have hpp : p = p' := by
    ext a
    rw [hp a, hp' a, h.2 a a.2, h'.2 a a.2]
  rw [e, e', hpp]

theorem hasCenter_of_dominates {w : SeminormPoint k K} {x y : Subalgebra k K} (hw : w.HasCenterOn x) (hd : Dominates x y) : w.HasCenterOn y := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  constructor
  · intro hlt hU
    have hUx : IsUnitIn x f := ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
    exact ((hw.2 f (hd.1 hf)).2.1 hlt) hUx
  · intro hn
    exact (hw.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hn⟩).2

theorem spanIn_mono {R R' : Subalgebra k K} (hR : R ≤ R') {S S' : Set K} (hS : S ⊆ S') :
    spanIn R S ⊆ spanIn R' S' := by
  intro x hx
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hS hy)
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a b _ hb =>
    have hab : a • b = (⟨a, hR a.2⟩ : R') • b := rfl
    rw [hab]
    exact Submodule.smul_mem _ _ hb

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, fun _ hf => h1.2 (h2.2 hf)⟩

theorem pullback_subset_of_dominates {X : BirationalSpace k K} {J : IdealSheaf k K} {x y : Subalgebra k K} (hd : Dominates x y) :
    pullback X J y ⊆ pullback X J x :=
  spanIn_mono hd.1 (fun _ ⟨R, hR, hyR, hf⟩ => ⟨R, hR, dominates_trans hd hyR, hf⟩)

end

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem normalizedBlowup_isNormalSeparatedVariety_isModification (hL : BallAppending.CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.IsStable s) :
    IsNormalSeparatedVariety A.space ∧ A.F.IsNormalizedBlowup A.space ∧ IsOpenIn A.space A.space ∧ A.F.IsNormalizedBlowup (normalizedBlowup A.space s) ∧ IsNormalSeparatedVariety (normalizedBlowup A.space s) ∧
    A.F.G.IsCoveredByGradedCharts (normalizedBlowup A.space s) ∧ IsModification (normalizedBlowup A.space s) A.space ∧ A.F.IsAdmissibleIdeal (normalizedBlowup A.space s) A.boundaryIdeal ∧
    A.F.tube (normalizedBlowup A.space s) = A.F.tube A.space ∧ IsOpenIn (normalizedBlowup A.space s) (normalizedBlowup A.space s) ∧
    ∀ R, (R ∈ normalizedBlowup A.space s ∧ (1 : A.K) ∈ A.boundaryIdeal R) ↔ (R ∈ A.space ∧ (1 : A.K) ∈ A.F.π R) := by
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  have hMX : A.F.IsNormalizedBlowup A.space := (hL.model.self A.F).1
  have hMs : A.F.IsNormalizedBlowup (normalizedBlowup A.space s) := hL.model.isModel_normalizedBlowup hMX hs.1
  obtain ⟨hVs, hIs, hMod, hQπ, htube, hone⟩ := hL.model.var hMs
  exact ⟨hX, hMX, isOpenIn_self hL.var hX, hMs, hVs, hIs, hMod, hQπ, htube, isOpenIn_self hL.var hVs, hone⟩

theorem exists_presentationChain_normalizedBlowup (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyHypotheses k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.IsStable s) :
    ∃ c' : PresentationChain A.F (normalizedBlowup A.space s), c'.tor = A.c.tor ∧ SameFamiliesAt A.c c' ∧ IsEquivariant A.c (normalizedBlowup A.space s) ∧
      IsEquivariant c' (normalizedBlowup A.space s) := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, -, -, -, hos, -⟩ := normalizedBlowup_isNormalSeparatedVariety_isModification hL A hs
  obtain ⟨-, c', htor, hsame⟩ := hF.chainLifts A.c hMX hoX A.F.inv s (normalizedBlowup A.space s) hs hos
  have hInv : IsStable A.c A.space s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  exact ⟨c', htor, hsame, (hF.chainProperties.isEquivariant_and_blowup_of_isStable A.c hX A.F.inv hInv).2,
    (hF.chainProperties.isEquivariant_and_blowup_of_isStable c' hVs hIs (hF.chainProperties.pi c' hMs hos hIs).1).1⟩

theorem exists_isPresentationWordAt_preserves (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyHypotheses k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.IsStable s)
    {R : Subalgebra k A.K} (hR : R ∈ normalizedBlowup A.space s) :
    ∃ l, A.c.IsPresentationWordAt R l ∧ (∀ p ∈ l, Preserves p.τ R) ∧ Preserves (wordExpansion l).τ R ∧
      (∀ p ∈ l, ∀ f ∈ A.boundaryIdeal R, HasCoeffsIn (radicalIn R (A.boundaryIdeal R)) (p.τ f)) ∧ (∀ p ∈ l, ∀ m ∈ monomials A.boundaryIdeal R, IsUnitMultiple R p.τ m) ∧
      (∀ J, A.IsStable J → ∀ p ∈ l, Preserves p.τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (pullback A.space J R))) := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, hMod, -, -, hos, -⟩ := normalizedBlowup_isNormalSeparatedVariety_isModification hL A hs
  obtain ⟨c', htor, hsame, hEqc, hEqc'⟩ := exists_presentationChain_normalizedBlowup hL hF A hs
  obtain ⟨l, hl⟩ := hF.chainProperties.word_ex c' hVs hR
  have hok := hF.chainProperties.word_ok c' hR hl
  have hkp : ∀ p ∈ l, Preserves p.τ R := fun p hp => (hF.chainProperties.mapsCoeffsInto_of_isMember c' hVs hIs hR (hok.1 p hp)).1
  have hπc := (hF.chainProperties.pi c' hMs hos hIs).2 R hR
  refine ⟨l, wordAt_of_liftedChain hsame htor hR hl, hkp, hF.seriesExpansion_exists.word_keeps l R.zero_mem hkp,
    fun p hp => (hπc p (hok.1 p hp)).1, fun p hp => (hπc p (hok.1 p hp)).2, fun J hJ p hp => ?_⟩
  have hInvJ : IsStable A.c A.space J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hInvP : IsStable A.c (normalizedBlowup A.space s) (pullback A.space J) :=
    (hF.stability.pullI A.c hX A.F.inv hVs hIs hMod.1 hEqc).1 hInvJ
  have hSI : IsStrictlyStable c' (normalizedBlowup A.space s) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (pullback A.space J)) :=
    (hF.stability.icl_rad c' hVs hIs hEqc' (isStable_of_sameFamiliesAt hsame hInvP)).1
  exact hSI.2 R hR p (hok.1 p hp)

theorem isLogRegular_monomials_isPrincipalAt_descend (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyHypotheses k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.IsStable s) {z ζ : A.Point}
    (hz : z ∈ A.F.tube A.space) (hg : A.c.IsGaussPoint z ζ) {z₀ ξ : Subalgebra k A.K} (hz₀ : IsCenterOnBlowup A.F s z z₀)
    (hξ : IsCenterOnBlowup A.F s ζ ξ) :
    (IsLogRegular A.boundaryIdeal ξ → IsLogRegular A.boundaryIdeal z₀) ∧ (∀ m ∈ monomials A.boundaryIdeal ξ, ∃ m' ∈ monomials A.boundaryIdeal z₀, IsUnitIn ξ (m / m')) ∧
    (∀ J, A.IsStable J → IsPrincipalAt (pullback A.space J) ξ → IsPrincipalAt (pullback A.space J) z₀) ∧ ξ ∈ spec z₀ := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, hMod, -, htube, hos, hone⟩ := normalizedBlowup_isNormalSeparatedVariety_isModification hL A hs
  obtain ⟨c', htor, hsame, hEqc, hEqc'⟩ := exists_presentationChain_normalizedBlowup hL hF A hs
  have hz' : z ∈ A.F.tube (normalizedBlowup A.space s) := by rw [htube]; exact hz
  have hg' : c'.IsGaussPoint z ζ := (hF.gaussPointProperties.same A.c c' hMX hoX A.F.inv hVs hMod.1 hEqc rfl hsame
    (fun R hR h1 => ((hone R).1 ⟨hR, h1⟩).1) z hz' ζ).2 hg
  have hGaussPoint := hF.gaussPointProperties.gaussPointOfNormalizedBlowup c' hMs hos hIs z hz' ζ hg' z₀ hz₀.1 ξ hξ.1 hz₀.2 hξ.2
  refine ⟨hGaussPoint.2.1, hGaussPoint.2.2.2.1, fun J hJ hP => ?_, hGaussPoint.1⟩
  have hInvJ : IsStable A.c A.space J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hInvP : IsStable A.c (normalizedBlowup A.space s) (pullback A.space J) :=
    (hF.stability.pullI A.c hX A.F.inv hVs hIs hMod.1 hEqc).1 hInvJ
  have hSI : IsStrictlyStable c' (normalizedBlowup A.space s) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (pullback A.space J)) :=
    (hF.stability.icl_rad c' hVs hIs hEqc' (isStable_of_sameFamiliesAt hsame hInvP)).1
  obtain ⟨g, hgξ⟩ := hP
  have hNξ : IsNormal ξ := (hL.base.pt (isPoint_of_mem hL.var hVs hξ.1)).2.1
  have hPξ : IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (pullback A.space J)) ξ := ⟨g, integralClosureIdeal_spanIn_singleton_of_isNormal hL.icl hNξ hgξ⟩
  obtain ⟨g', hg'⟩ := hGaussPoint.2.2.2.2.2.1 _ hSI hPξ
  have hNz : IsNormal z₀ := (hL.base.pt (isPoint_of_mem hL.var hVs hz₀.1)).2.1
  obtain ⟨hIdealSubsetRing, hIs', -⟩ := hL.idls.at_pt hos hInvP.1 hz₀.1
  exact ⟨g', eq_spanIn_singleton_of_integralClosureIdeal_eq hL.icl hNz hIdealSubsetRing hIs' hg'⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
