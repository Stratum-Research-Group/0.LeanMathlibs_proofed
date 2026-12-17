import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.StablePrincipalDomination
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_normalizedBlowup_liesOver_isLogRegularAtCenter (H : LocalResolutionHypotheses k) (hS : MonomializationCalculus k) (hLS : BlowupMonomializesOnLogRegularLocus k) (hLR : LogResolutionOfLogRegularLocus k) (A : LocalizedFrame k) (J I : IdealSheaf k A.K)
    (hJ : A.IsStable J) (hI : A.IsStable I) (hsee : ∀ w ∈ A.F.normalizedTube, A.IsDominatedAt I J w) :
    ∃ I₁ a, A.IsStable I₁ ∧ A.IsStable a ∧ BirationalSubalgebras.LiesOver (normalizedBlowup A.space a) (normalizedBlowup A.space I₁) ∧
      (∀ R' ∈ normalizedBlowup A.space a, ∀ R ∈ normalizedBlowup A.space I₁, Dominates R' R → IsLogRegular A.boundaryIdeal R → IsSimpleNormalCrossingsAt A.boundaryIdeal R') ∧
      ∀ w ∈ A.F.normalizedTube, A.IsDominatedAt I₁ A.oneIdeal w ∧ IsLogRegularAtCenter A.F I₁ w ∧ IsPrincipalAtCenter A.F I₁ J w ∧ A.IsEquivalentAt a I₁ w ∧ A.IsEquivalentAt I₁ I w := by
  have hone := isStable_oneIdeal H A
  obtain ⟨I₁, hI₁, -, hls⟩ := hLS A I J hI hJ
  obtain ⟨a, ha, hov, hsnc, -, hlr⟩ := hLR A I₁ hI₁
  refine ⟨I₁, a, hI₁, ha, hov, hsnc, fun w hw => ?_⟩
  have S := fun I' I'' J' (x : A.IsStable I') (y : A.IsStable I'') (z : A.IsStable J') => hS A w hw I' I'' J' x y z
  have see1 : A.IsDominatedAt I A.oneIdeal w := (S I I J hI hI hJ).2.1 (hsee w hw)
  have eqv : A.IsEquivalentAt I₁ I w := (hls w hw).1 see1
  have see2 : A.IsDominatedAt I₁ A.oneIdeal w := (S I₁ I A.oneIdeal hI₁ hI hone).1 eqv.1 see1
  have good : IsLogRegularAtCenter A.F I₁ w := (S I₁ I₁ A.oneIdeal hI₁ hI₁ hone).2.2.1 see2
  exact ⟨see2, good, (hls w hw).2 (hsee w hw), hlr w hw see2, eqv⟩

theorem eq_spanIn_one_of_one_mem_boundaryIdeal (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) {R} (hR : R ∈ A.space) (h1 : (1 : A.K) ∈ A.boundaryIdeal R) :
    J R = spanIn R {1} := by
  obtain ⟨n, hn⟩ := (hJ.2.2 R hR h1).2
  rw [one_pow, spanIn_eq_self A.F.inv hJ.1 hR] at hn
  rw [spanIn_one]
  apply Set.Subset.antisymm (ideal_subset A.F.inv hJ.1 hR)
  intro x hx
  rw [← spanIn_eq_self A.F.inv hJ.1 hR]
  have hmem : (⟨x, hx⟩ : R) • (1 : A.K) ∈ span R (J R) := smul_mem _ _ (subset_span hn)
  simpa [Subalgebra.smul_def, spanIn] using hmem

theorem isSimpleNormalCrossingsAt_and_isPrincipalAt_of_liesOver (H : LocalResolutionHypotheses k) (hI : IdealSheafProperties k) (hPt : ValuativePointProperties k) (hM : ModelProperties k) (hMonomialIdealProperties : MonomialIdealProperties k) (A : LocalizedFrame k) (J I₁ a : IdealSheaf k A.K)
    (hJ : A.IsStable J) (hI₁ : A.IsStable I₁) (ha : A.IsStable a) (hov : BirationalSubalgebras.LiesOver (normalizedBlowup A.space a) (normalizedBlowup A.space I₁))
    (hsnc : ∀ R' ∈ normalizedBlowup A.space a, ∀ R ∈ normalizedBlowup A.space I₁, Dominates R' R → IsLogRegular A.boundaryIdeal R → IsSimpleNormalCrossingsAt A.boundaryIdeal R')
    (hw : ∀ w ∈ A.F.normalizedTube, IsLogRegularAtCenter A.F I₁ w ∧ IsPrincipalAtCenter A.F I₁ J w) :
    ∀ R ∈ normalizedBlowup A.space a, IsSimpleNormalCrossingsAt A.boundaryIdeal R ∧ IsPrincipalAt (pullback A.space J) R := by
  intro R hR
  have hmod : A.F.IsNormalizedBlowup (normalizedBlowup A.space a) := hM.isModel_normalizedBlowup (hM.self A.F).1 ha.1
  by_cases h1 : (1 : A.K) ∈ A.boundaryIdeal R
  · obtain ⟨hRX, hπ⟩ := ((hM.var hmod).2.2.2.2.2 R).1 ⟨hR, h1⟩
    refine ⟨(isSimpleNormalCrossingsAt_congr (pullback_self hI A A.F.idl hRX)).2 ((hMonomialIdealProperties A).2.2.2.2.2 R hRX hπ), ?_⟩
    rw [IsPrincipalAt, pullback_self hI A hJ.1.1 hRX]
    exact ⟨1, eq_spanIn_one_of_one_mem_boundaryIdeal A hJ.1 hRX h1⟩
  · obtain ⟨w, hwL, -, c⟩ := ((hM.surj hmod hR).2 h1)
    obtain ⟨R₁, hR₁, dom⟩ := hov R hR
    have c₁ := hasCenter_of_dominates c dom
    have hv : IsNormalSeparatedVariety (normalizedBlowup A.space I₁) := (hM.var (hM.isModel_normalizedBlowup (hM.self A.F).1 hI₁.1)).1
    obtain ⟨⟨R₂, ⟨h₂, c₂⟩, g⟩, ⟨R₃, ⟨h₃, c₃⟩, p⟩⟩ := hw w hwL
    obtain rfl := hPt.cen_uniq hv hR₁ h₂ c₁ c₂
    obtain rfl := hPt.cen_uniq hv hR₁ h₃ c₁ c₃
    refine ⟨hsnc R hR R₁ hR₁ dom g, ?_⟩
    obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hwL.1
    obtain ⟨g', e⟩ := p
    have e1 : span R₁ (J R₀) = span R₁ {g'} :=
      SetLike.coe_injective (by rw [← C.pullback_eq_span c₁ (C.le_of_isCenterInBlowup ⟨hR₁, c₁⟩), e]; rfl)
    refine ⟨g', ?_⟩
    rw [C.pullback_eq_span c (C.le_of_isCenterInBlowup ⟨hR, c⟩), spanIn, ← span_span_of_le dom.1 (J R₀), e1, span_span_of_le dom.1]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
