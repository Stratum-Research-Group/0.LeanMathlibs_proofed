import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullFrameHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.ModelControlsUnitIdeal
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates

namespace NormalizedBlowupPullback

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

private theorem seminormPoint_ext {K : Type u} [Field K] [Algebra k K] {w w' : SeminormPoint k K} (hR : w.R = w'.R)
    (hv : ∀ f, w.v f = w'.v f) : w = w' := by
  cases w; cases w'
  cases hR
  have := funext hv
  subst this
  rfl

private theorem eq_of_isRestriction {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : SeminormPoint k K'} {w w' : SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' :=
  seminormPoint_ext (h.1.trans h'.1.symm) fun f => (h.2 f).trans (h'.2 f).symm

private theorem normalizedBlowup_subset {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J J' : IdealSheaf k K}
    (h : ∀ R ∈ W, J R = J' R) : normalizedBlowup W J ⊆ normalizedBlowup W J' := by
  rintro R' ⟨R, hR, j, hj, hj0, A, hA, h1, h2⟩
  rw [h R hR] at hj hA
  exact ⟨R, hR, j, hj, hj0, A, hA, h1, h2⟩

private theorem normalizedBlowup_congr {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J J' : IdealSheaf k K}
    (h : ∀ R ∈ W, J R = J' R) : normalizedBlowup W J = normalizedBlowup W J' :=
  Set.Subset.antisymm (normalizedBlowup_subset h) (normalizedBlowup_subset fun R hR => (h R hR).symm)

private theorem spanIn_singleton_one {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k K) :
    spanIn R {(1 : K)} = (R : Set K) := by
  ext x
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Algebra.smul_def, mul_one]
    exact a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by rw [Algebra.smul_def, mul_one]; rfl⟩

private theorem pullbackIdeal_oneIdeal_of_isCubeOneVariable {A C : LocalizedFrame k} {i : A.K →ₐ[k] C.K} {lam : C.K} {N₁ : ℕ} (hcube : IsCubeOneVariable A C i lam N₁) :
    ∀ R' ∈ C.F.X, pullbackIdeal i A.space A.oneIdeal R' = LocalizedFrame.oneIdeal C R' := by
  intro R' hR'
  have hR'' := hR'
  rw [hcube.X_eq] at hR''
  obtain ⟨R₀, hR₀, hd, -⟩ := hR''
  show spanIn R' _ = (R' : Set C.K)
  apply Set.Subset.antisymm
  · rw [← spanIn_singleton_one R']
    apply Submodule.span_le.2
    rintro g ⟨R, -, hdR, f, hf, rfl⟩
    have hg : i f ∈ R' := hdR.1 ⟨f, hf, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨⟨i f, hg⟩, by rw [Algebra.smul_def, mul_one]; rfl⟩
  · rw [← spanIn_singleton_one R']
    apply Submodule.span_mono
    exact Set.singleton_subset_iff.2 ⟨R₀, hR₀, hd, 1, R₀.one_mem, (map_one i).symm⟩

private theorem modelControlsIdealAt_pullback_of_isDominatedAt (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) {A C : LocalizedFrame k} {i : A.K →ₐ[k] C.K} {lam : C.K}
    {N₁ : ℕ} (hcube : IsCubeOneVariable A C i lam N₁) {sl : IdealSheaf k C.K} {F' : TorusVarietyWithBoundary k C.K C.j} {c' : PresentationChain F' F'.X}
    (hsl : C.IsStable sl) (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLocalization C.F F' C.c c' sl) (hlb : IsLogRefinement C.F (LocalizedFrame.oneIdeal C) sl)
    {X : IdealSheaf k A.K} (hX : A.IsStable X) {u : SeminormPoint k C.K} (hu : u ∈ F'.normalizedTube) {w : SeminormPoint k A.K} (hr : IsRestriction i u w)
    (hw : w ∈ A.F.tube A.space) (hS : A.IsDominatedAt A.oneIdeal X w) :
    ModelControlsIdealAt F' (fun R => (R : Set C.K)) (pullback C.space (pullbackIdeal i A.space X)) u := by
  have hlf := Fm.localizationProperties C sl F' c' hloc
  have huT : u ∈ F'.tube F'.X := hu.1
  have huC : u ∈ C.F.tube C.space := hlf.2.1 huT
  have hoA : A.F.IsAdmissibleIdeal A.space A.oneIdeal := (Cc.see.st A).1.1
  have hoC : C.F.IsAdmissibleIdeal C.space (LocalizedFrame.oneIdeal C) := (Cc.see.st C).1.1
  have hXq : A.F.IsAdmissibleIdeal A.space X := hX.1
  have hcf := Fm.cubeProperties A C i Unit (fun _ => lam) (fun _ => N₁) hcube
  have hYst : C.IsStable (pullbackIdeal i A.space X) := hcf.2.2.2.1 X hX
  have hgd : IsLogRegularAtCenter A.F A.oneIdeal w := (Cc.see.ops A A.oneIdeal X X hoA hXq hXq w hw).2.2.2.2.1 hS
  have hup : C.IsDominatedAt (pullbackIdeal i A.space A.oneIdeal) (pullbackIdeal i A.space X) u :=
    (Cc.see.up A C i Unit (fun _ => lam) (fun _ => N₁) hcube A.oneIdeal X hoA hXq u huC w hr hgd).2 hS
  have hgdC := (Fm.cubeGood A C i Unit (fun _ => lam) (fun _ => N₁) hcube A.oneIdeal hoA u huC w hr hgd).1
  have hnbl : normalizedBlowup C.F.X (pullbackIdeal i A.space A.oneIdeal) = normalizedBlowup C.F.X (LocalizedFrame.oneIdeal C) := normalizedBlowup_congr (pullbackIdeal_oneIdeal_of_isCubeOneVariable hcube)
  obtain ⟨R, ⟨hR1, hRc⟩, hRg⟩ := hgdC
  have hRn : IsCenterOnBlowup C.F (LocalizedFrame.oneIdeal C) u R := ⟨hnbl ▸ hR1, hRc⟩
  have hsee1 : C.IsDominatedAt (LocalizedFrame.oneIdeal C) (pullbackIdeal i A.space X) u := by
    obtain ⟨R0, h0, h1, h2⟩ := hup
    exact ⟨R0, hnbl ▸ h0, h1, h2⟩
  obtain ⟨S, hS', -⟩ := Cc.cn.ex hsl.1 huC
  have hL := hlb u huC R S hRn hS'
  have hgood := Cc.lb.good C.pp hoC hsl.1 huC hRn hS' hRg (hL.2 hRg)
  have hsee2 : C.IsDominatedAt sl (pullbackIdeal i A.space X) u :=
    Cc.see.trans C sl (LocalizedFrame.oneIdeal C) (pullbackIdeal i A.space X) hsl (Cc.see.st C).1 hYst u huC hgood.2.1.2 hsee1
  obtain ⟨S', hS'n, c, h3⟩ := hsee2
  obtain ⟨-, -, ⟨R₁, hR₁, c₁⟩⟩ := huT
  have hvar : IsNormalSeparatedVariety (normalizedBlowup C.F.X sl) := (L.model.var (L.model.isModel_normalizedBlowup (L.model.self C.F).1 hsl.1)).1
  have hR₁n : R₁ ∈ normalizedBlowup C.F.X sl := hloc.op.1 hR₁
  have hRR : R₁ = S' := L.valuation_point.cen_uniq hvar hR₁n hS'n c₁ c
  subst hRR
  obtain ⟨e1, e2⟩ := hlf.2.2.2.1 R₁ (L.valuation_point.cen_loc c) ⟨R₁, hR₁, le_rfl, subset_rfl⟩
  have hn : idealNorm F'.X (pullback C.space (pullbackIdeal i A.space X)) u = C.idealNorm (pullbackIdeal i A.space X) u :=
    ((hlf.2.2.2.2.2.1 _ hYst.1).2.2 u hu.1).1
  refine ⟨R₁, (IdealControl.isCenterOnModel_one_of_hasCenter L hR₁ c).1, c, ?_⟩
  unfold HasTaylorFamily
  rw [e1, e2, hn]
  exact h3

end NormalizedBlowupPullback

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NormalizedBlowupPullback in
theorem unitIdealDominatesOnNullFrame (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) : UnitIdealDominatesOnNullFrame k := by
  intro e s δ D A M M₀ N₁ C i lam sl F' c' c'' hpp hNP X hX u hu w hr hN
  obtain ⟨hNE, hsl, hloc, -, hlb⟩ := hNP
  have hcube := hNE.cube
  have hlf := Fm.localizationProperties C sl F' c' hloc
  have hcf := Fm.cubeProperties A C i Unit (fun _ => lam) (fun _ => N₁) hcube
  obtain ⟨N, hNo, hwN, hNP⟩ := hN
  letI tA : TopologicalSpace (SeminormPoint k A.K) := A.F.normTopology
  letI tF : TopologicalSpace (SeminormPoint k C.K) := F'.normTopology
  have hLC : ∀ u' ∈ F'.normalizedTube, u' ∈ C.F.normalizedTube := fun u' h => by rw [hlf.2.2.1] at h; exact h.1
  have hex : ∀ u' : F'.normalizedTube, ∃ w' : SeminormPoint k A.K, w' ∈ A.F.normalizedTube ∧ IsRestriction i u'.1 w' := by
    intro u'
    have h := hLC u'.1 u'.2
    obtain ⟨w', hw', hr', hπ, -⟩ := hcf.2.2.2.2.2.2.1 u'.1 h.1
    exact ⟨w', ⟨hw', hπ.symm.trans h.2⟩, hr'⟩
  choose ρ hρL hρr using hex
  have hover : ∀ R' ∈ F'.X, ∃ R ∈ C.F.X, Dominates R' R := by
    intro R' hR'
    obtain ⟨R, hR, -, -, -, -, -, -, h2⟩ := hloc.op.1 hR'
    exact ⟨R, hR, h2⟩
  have hopen : IsOpenIn F'.X F'.X := ⟨subset_rfl, fun R hR => by
    obtain ⟨B, hB, -, hRB, hs⟩ := F'.inv R hR
    exact ⟨B, hB, hRB, hs⟩⟩
  have hcont : Continuous ρ := by
    apply continuous_iInf_rng.2
    intro J
    apply continuous_induced_rng.2
    have hJC := hcf.2.2.2.2.1 J.1 J.2.1 J.2.2
    have hJF : IsCoherentIdeal F'.X (pullback C.F.X (pullbackIdeal i A.space J.1)) := (L.idls.pull_idl C.F.var hopen hover hJC.1).1
    have hc := (L.tubeTopology.cont (L.model.self F').1 hJF).domRestrict
    convert hc using 1
    funext u'
    have h := hLC u'.1 u'.2
    obtain ⟨w', -, hr', -, hn', -⟩ := hcf.2.2.2.2.2.2.1 u'.1 h.1
    have e1 : w' = ρ u' := eq_of_isRestriction hr' (hρr u')
    subst e1
    rw [Function.comp_apply, Set.domRestrict_apply]
    exact (hn' J.1 J.2.1).symm.trans (L.valuation_point.norm_pull C.F.var F'.var hover hJC.1 u'.2.1.2.2).symm
  have hpre : IsOpen (ρ ⁻¹' N) := hNo.preimage hcont
  obtain ⟨N', hN'o, hN'e⟩ := isOpen_induced_iff.1 hpre
  have hw0 : ρ ⟨u, hu⟩ = w := eq_of_isRestriction (hρr ⟨u, hu⟩) hr
  refine ⟨N', hN'o, ?_, ?_⟩
  · have : (⟨u, hu⟩ : F'.normalizedTube) ∈ Subtype.val ⁻¹' N' := by
      rw [hN'e]
      show ρ ⟨u, hu⟩ ∈ N
      rw [hw0]
      exact hwN
    exact this
  · rintro u' ⟨hu'N, hu'L⟩
    have hm : (⟨u', hu'L⟩ : F'.normalizedTube) ∈ ρ ⁻¹' N := by
      rw [← hN'e]
      exact hu'N
    have hS := hNP (ρ ⟨u', hu'L⟩) ⟨hm, hρL _⟩
    exact modelControlsIdealAt_pullback_of_isDominatedAt L Fm Cc hcube hsl hloc hlb hX hu'L (hρr ⟨u', hu'L⟩) (hρL _).1 hS

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
