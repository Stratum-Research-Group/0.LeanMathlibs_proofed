import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.IntegralClosureStability
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

lemma mem_presentationsAt_of_dominates (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} (m : PresentationFamily V)
    (hVv : IsNormalSeparatedVariety V) {R R' : Subalgebra k K} {p : LocalPresentation k K} (hR : R ∈ V) (hR' : IsLocalSubalgebra R')
    (hdom : Dominates R' R) (hp : p ∈ m.presentationsAt R') : p ∈ m.presentationsAt R := by
  obtain ⟨i, hpi, R₀, hR₀, hdom0⟩ := hp
  have hR0V : R₀ ∈ V := (m.chart i).2.1 hR₀
  have he : R = R₀ := hV.dom_eq hVv hR hR0V hR' hdom hdom0
  subst he
  exact ⟨i, hpi, R, hR₀, le_rfl, subset_rfl⟩

lemma isMember_of_dominates (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}
    (c : PresentationChain F V) (hVv : IsNormalSeparatedVariety V) {R R' : Subalgebra k K} {p : LocalPresentation k K} (hR : R ∈ V) (hR' : IsLocalSubalgebra R')
    (hdom : Dominates R' R) (hp : IsMember c R' p) : IsMember c R p := by
  rcases hp with h | ⟨m, hm, hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨m, hm, mem_presentationsAt_of_dominates hV m hVv hR hR' hdom hp⟩

theorem isStable_pullback (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hK : PreservationProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → LiesOver W V →
    IsEquivariant c W → (IsStable c V J → IsStable c W (pullback V J)) ∧ (IsStrictlyStable c V J → IsStrictlyStable c W (pullback V J)) := by
  intro K _ _ j F V c W J hVv hGV hWv hGW hov he
  have hloc : ∀ R' ∈ W, IsLocalSubalgebra R' := fun R' hR' => isLocalSubalgebra_of_mem hB hV hWv hR'
  constructor
  · rintro ⟨hJ1, hJ2, hJ3⟩
    obtain ⟨h1, -, h3⟩ := hId.pull_idl hVv (isOpenIn_self hV hWv) hov hJ1
    refine ⟨h1, h3 F.G hGV hGW hJ2, fun m hm R' hR' p hp f hf => ?_⟩
    obtain ⟨R, hR, hdom⟩ := hov R' hR'
    have hpR : p ∈ m.presentationsAt R := mem_presentationsAt_of_dominates hV m hVv hR (hloc R' hR') hdom hp
    have hpull : pullback V J R' = spanIn R' (J R) := hId.pull_at hVv hR (hloc R' hR') hdom
    rw [hpull] at hf ⊢
    have hs : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R) ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (spanIn R' (J R)) := by
      rw [hI.span.2.1]
      exact hI.mono hdom.1 (subset_integralClosureIdeal hI)
    have h := hK.kspan p.τ (he R' hR' p (Or.inr ⟨m, hm, hp⟩)) (S := J R) (T := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (spanIn R' (J R)))
      (fun g hg d => by rw [hI.span.1]; exact hs (hJ3 m hm R hR p hpR g hg d)) f hf
    intro d
    have := h d
    rwa [hI.span.1] at this
  · rintro ⟨hJ1, hJk⟩
    obtain ⟨h1, -, -⟩ := hId.pull_idl hVv (isOpenIn_self hV hWv) hov hJ1
    refine ⟨h1, fun R' hR' p hp => ?_⟩
    obtain ⟨R, hR, hdom⟩ := hov R' hR'
    have hpull : pullback V J R' = spanIn R' (J R) := hId.pull_at hVv hR (hloc R' hR') hdom
    have hpR : IsMember c R p := isMember_of_dominates hV c hVv hR (hloc R' hR') hdom hp
    intro f hf
    rw [hpull] at hf ⊢
    exact hK.kspan p.τ (he R' hR' p hp) (S := J R) (T := J R)
      (fun g hg d => subset_spanIn (hJk R hR p hpR g hg d)) f hf

theorem isStrictlyStable_extendFromOpen_of_isStrictlyStable (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hCh : ChainProperties k) (hCG : ClosureExtensionOfIdeal k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {V' J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsNormalSeparatedVariety V' → IsStrictlyStable c V' J → IsStrictlyStable c V (extendFromOpen V' J) := by
  intro K _ _ j F V c V' J hVv hGV hV'v hs
  obtain ⟨hJ1, hJk⟩ := hs
  refine ⟨(hCG hVv hV'v hJ1).1, fun R hR p hp f hf d => ⟨(hCh.mapsCoeffsInto_of_isMember c hVv hGV hR hp).1 f hf.1 d, fun R' hR' hle => ?_⟩⟩
  have hp' := isMember_of_le_of_isLocalSubalgebra hB c hVv hR (isLocalSubalgebra_of_mem hB hV hV'v hR') hle hp
  exact hJk R' hR' p hp' f (hf.2 R' hR' hle) d

theorem isStrictlyStable_of_isCoherentIdeal_of_isMonomialIdeal (hV : VarietyProperties k) (hK : PreservationProperties k) (hM : ModelProperties k) (hCh : ChainProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ V₁ J, IsOpenIn V₁ V → IsCoherentIdeal V₁ J → (∀ R ∈ V₁, IsMonomialIdeal (pullback F.X F.π) J R) → IsStrictlyStable c V₁ J := by
  intro K _ _ j F V W c hW hVW hGV V₁ J hV1 hJ hmono
  refine ⟨hJ, fun R hR p hp => ?_⟩
  have hRV : R ∈ V := hV1.1 hR
  have hVv : IsNormalSeparatedVariety V := hV.openVar K V W (hM.var hW).1 hVW ⟨R, hRV⟩
  have hkR : Preserves p.τ R := (hCh.mapsCoeffsInto_of_isMember c hVv hGV hRV hp).1
  have hsc := ((hCh.pi c hW hVW hGV).2 R hRV p hp).2
  have hJR : J R = spanIn R (J R ∩ monomials (pullback F.X F.π) R) := hmono R hR
  intro f hf
  rw [hJR] at hf ⊢
  refine hK.kspan p.τ hkR (S := J R ∩ monomials (pullback F.X F.π) R) (T := J R ∩ monomials (pullback F.X F.π) R) ?_ f hf
  rintro g ⟨hgJ, hgM⟩ d
  obtain ⟨u, hu, -, hτ⟩ := hsc g hgM
  rw [hτ, coeff_C_mul]
  have hmem : g ∈ Submodule.span R (J R ∩ monomials (pullback F.X F.π) R) := Submodule.subset_span ⟨hgJ, hgM⟩
  have := Submodule.smul_mem (Submodule.span R (J R ∩ monomials (pullback F.X F.π) R)) (⟨coeff d u, hu d⟩ : R) hmem
  show _ ∈ Submodule.span R _
  convert this using 1
  rw [mul_comm]
  rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability
