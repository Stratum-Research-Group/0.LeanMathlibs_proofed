import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocallyGeneratedIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SimpleNormalCrossingsCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k]

theorem hasCenter_of_dominates {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint k K} {R R₁ : Subalgebra k K}
    (hc : w.HasCenterOn R) (hd : Dominates R R₁) : w.HasCenterOn R₁ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ?_⟩
  have hfR := hd.1 hf
  refine ⟨(hc.2 f hfR).1, ?_⟩
  rw [(hc.2 f hfR).2]
  constructor
  · intro hn hu
    exact hn ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hn
    exact (hd.2 ⟨hf, hn⟩).2

theorem isSimpleNormalCrossingsAt_of_eq {K : Type u} [Field K] [Algebra k K] {π π' : IdealSheaf k K} {R : Subalgebra k K}
    (h : π R = π' R) (hs : IsSimpleNormalCrossingsAt π R) : IsSimpleNormalCrossingsAt π' R := by
  unfold IsSimpleNormalCrossingsAt at *
  rw [← h]
  exact hs

theorem isLogRegular_of_isSimpleNormalCrossingsAt {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {R : Subalgebra k K}
    (hs : IsSimpleNormalCrossingsAt π R) : IsLogRegular π R := ⟨hs.choose⟩

theorem isOpenIn_self (hV : BirationalSubalgebras.VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    (h : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨le_rfl, fun _ hR => hV.pt h hR⟩

theorem isNormalSeparatedVariety_normalizedBlowup (hN : NormalizedBlowupProperties k) (A : LocalizedFrame k) {I : IdealSheaf k A.K} (hI : A.IsStable I) : IsNormalSeparatedVariety (normalizedBlowup A.space I) :=
  (hN.var A.F.var hI.1.1).1

theorem isPrincipalAt_of_dominates (hI : IdealSheafProperties k) (hP : ValuativePointProperties k) (A : LocalizedFrame k) {I₁ Ψ : IdealSheaf k A.K} (hI₁ : IsNormalSeparatedVariety (normalizedBlowup A.space I₁))
    (hN : NormalizedBlowupProperties k) (hIΨ : A.IsStable I₁) {w : A.Point} {R R₁ : Subalgebra k A.K} (hR₁ : R₁ ∈ normalizedBlowup A.space I₁)
    (hc : w.HasCenterOn R) (hd : Dominates R R₁) (hpr : IsPrincipalAt (pullback A.space Ψ) R₁) :
    IsPrincipalAt (pullback A.space Ψ) R := by
  have hloc : BirationalSubalgebras.IsLocalSubalgebra R := hP.cen_loc hc
  have hov : BirationalSubalgebras.LiesOver (normalizedBlowup A.space I₁) A.space := (hN.var A.F.var hIΨ.1.1).2.1.1
  have e1 := hI.pull_pull (J := Ψ) A.F.var hI₁ hov hloc ⟨R₁, hR₁, hd⟩
  have e2 := hI.pull_at (J := pullback A.space Ψ) hI₁ hR₁ hloc hd
  obtain ⟨g, hg⟩ := hpr
  refine ⟨g, ?_⟩
  rw [← e1, e2, hg, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals.spanIn_spanIn hd.1]

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem isEquivalentAt_and_exists_isCenterOnModel_isPrincipalAt (hMonomializationCalculus : MonomializationCalculus k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) (A : LocalizedFrame k)
    {Z Ψ I₁ I₂ : IdealSheaf k A.K} (hZ : A.IsStable Z) (hΨ : A.IsStable Ψ) (h1 : A.IsStable I₁) (h2 : A.IsStable I₂)
    (h1e : ∀ w ∈ A.F.normalizedTube, (A.IsDominatedAt Z A.oneIdeal w → A.IsEquivalentAt I₁ Z w) ∧ (A.IsDominatedAt Z Ψ w → IsPrincipalAtCenter A.F I₁ Ψ w))
    (h2o : BirationalSubalgebras.LiesOver (normalizedBlowup A.space I₂) (normalizedBlowup A.space I₁))
    (h2s : ∀ R' ∈ normalizedBlowup A.space I₂, ∀ R ∈ normalizedBlowup A.space I₁, Dominates R' R → IsLogRegular A.boundaryIdeal R → IsSimpleNormalCrossingsAt A.boundaryIdeal R')
    (h2e : ∀ w ∈ A.F.normalizedTube, A.IsDominatedAt I₁ A.oneIdeal w → A.IsEquivalentAt I₂ I₁ w)
    {w : A.Point} (hw : w ∈ A.F.normalizedTube) (hs : A.IsDominatedAt Z Ψ w) :
    A.IsEquivalentAt I₂ Z w ∧ ∃ R, IsCenterOnBlowup A.F I₂ w R ∧ IsSimpleNormalCrossingsAt A.boundaryIdeal R ∧ IsPrincipalAt (pullback A.space Ψ) R := by
  have c := hMonomializationCalculus A w hw
  have hv1 := isNormalSeparatedVariety_normalizedBlowup hN A h1
  have hZ1 : A.IsDominatedAt Z A.oneIdeal w := (c Z Z Ψ hZ hZ hΨ).2.1 hs
  have e1 : A.IsEquivalentAt I₁ Z w := (h1e w hw).1 hZ1
  obtain ⟨R₁, ⟨hR₁, hc₁⟩, hpr⟩ := (h1e w hw).2 hs
  have hI1one : A.IsDominatedAt I₁ A.oneIdeal w := (c I₁ I₁ Z h1 h1 hZ).2.1 e1.1
  obtain ⟨R₁', ⟨hR₁', hc₁'⟩, hg₁⟩ := (c I₁ I₁ Z h1 h1 hZ).2.2.1 e1.1
  have hE₁ : R₁' = R₁ := hP.cen_uniq hv1 hR₁' hR₁ hc₁' hc₁
  subst hE₁
  have e2 : A.IsEquivalentAt I₂ I₁ w := h2e w hw hI1one
  obtain ⟨R, ⟨hR, hcR⟩, _⟩ := (c I₂ I₂ I₁ h2 h2 h1).2.2.1 e2.1
  obtain ⟨R₁'', hR₁'', hd⟩ := h2o R hR
  have hE₂ : R₁'' = R₁' := hP.cen_uniq hv1 hR₁'' hR₁' (hasCenter_of_dominates hcR hd) hc₁'
  subst hE₂
  refine ⟨⟨(c I₂ I₁ Z h2 h1 hZ).1 e2.1 e1.1, (c Z I₁ I₂ hZ h1 h2).1 e1.2 e2.2⟩, R, ⟨hR, hcR⟩,
    h2s R hR R₁'' hR₁'' hd hg₁, isPrincipalAt_of_dominates hI hP A hv1 hN h1 hR₁'' hcR hd hpr⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SimpleNormalCrossingsCharts
