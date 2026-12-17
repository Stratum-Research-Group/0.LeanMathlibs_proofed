import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.StableIdealOperations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

lemma mem_presentationsAt_of_dominates (hV : VarietyProperties vk) {K : Type u} [Field K] [Algebra k K] {V : ModelSpace vk K} (m : PresentationFamily V)
    (hVv : IsSeparatedVariety V) {R R' : Subalgebra vk.integer K} {p : LocalPresentation vk K} (hR : R ∈ V) (hR' : IsLocalSubalgebra R')
    (hdom : Dominates R' R) (hp : p ∈ m.presentationsAt R') : p ∈ m.presentationsAt R := by
  obtain ⟨i, hpi, R₀, hR₀, hdom0⟩ := hp
  have hR0V : R₀ ∈ V := (m.chart i).2.1 hR₀
  have he : R = R₀ := hV.dom_eq hVv hR hR0V hR' hdom hdom0
  subst he
  exact ⟨i, hpi, R, hR₀, le_rfl, subset_rfl⟩

lemma isMember_of_dominates (hV : VarietyProperties vk) {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K}
    (c : PresentationChain F V) (hVv : IsSeparatedVariety V) {R R' : Subalgebra vk.integer K} {p : LocalPresentation vk K} (hR : R ∈ V) (hR' : IsLocalSubalgebra R')
    (hdom : Dominates R' R) (hp : IsMember c R' p) : IsMember c R p := by
  rcases hp with h | ⟨m, hm, hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨m, hm, mem_presentationsAt_of_dominates hV m hVv hR hR' hdom hp⟩

theorem isStable_and_isStrictlyStable_pullback (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hK : CoeffPreservationProperties vk) (hId : IdealSheafProperties vk) (hI : IntegralClosureOfIdealProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {W J}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsSeparatedVariety W → F.G.IsCoveredByHomogeneousCharts W → IsOver W V →
    IsEquivariant c W → (IsStable c V J → IsStable c W (pullback V J)) ∧ (IsStrictlyStable c V J → IsStrictlyStable c W (pullback V J)) := by
  intro K _ _ j F V c W J hVv hGV hWv hGW hov he
  have hloc : ∀ R' ∈ W, IsLocalSubalgebra R' := fun R' hR' => isLocalSubalgebra_of_isSeparatedVariety hB hV hWv hR'
  constructor
  · rintro ⟨hJ1, hJ2, hJ3⟩
    obtain ⟨h1, -, h3⟩ := hId.pull_idl hVv (isOpenSubspace_self hV hWv) hov hJ1
    refine ⟨h1, h3 F.G hGV hGW hJ2, fun m hm R' hR' p hp f hf => ?_⟩
    obtain ⟨R, hR, hdom⟩ := hov R' hR'
    have hpR : p ∈ m.presentationsAt R := mem_presentationsAt_of_dominates hV m hVv hR (hloc R' hR') hdom hp
    have hpull : pullback V J R' = span R' (J R) := hId.pull_at hVv hR (hloc R' hR') hdom
    rw [hpull] at hf ⊢
    have hs : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R' (span R' (J R)) := by
      rw [hI.span.2.1]
      exact hI.mono hdom.1 (subset_integralClosureIdeal hI)
    have h := hK.kspan p.τ (he R' hR' p (Or.inr ⟨m, hm, hp⟩)) (S := J R) (T := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R' (span R' (J R)))
      (fun g hg d => by rw [hI.span.1]; exact hs (hJ3 m hm R hR p hpR g hg d)) f hf
    intro d
    have := h d
    rwa [hI.span.1] at this
  · rintro ⟨hJ1, hJk⟩
    obtain ⟨h1, -, -⟩ := hId.pull_idl hVv (isOpenSubspace_self hV hWv) hov hJ1
    refine ⟨h1, fun R' hR' p hp => ?_⟩
    obtain ⟨R, hR, hdom⟩ := hov R' hR'
    have hpull : pullback V J R' = span R' (J R) := hId.pull_at hVv hR (hloc R' hR') hdom
    have hpR : IsMember c R p := isMember_of_dominates hV c hVv hR (hloc R' hR') hdom hp
    intro f hf
    rw [hpull] at hf ⊢
    exact hK.kspan p.τ (he R' hR' p hp) (S := J R) (T := J R)
      (fun g hg d => subset_span (hJk R hR p hpR g hg d)) f hf

theorem isStrictlyStable_extendFrom_of_isSeparatedVariety (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hCh : ChainProperties vk) (hCG : ExtendByClosureProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {V' J}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsSeparatedVariety V' → IsStrictlyStable c V' J → IsStrictlyStable c V (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V' J) := by
  intro K _ _ j F V c V' J hVv hGV hV'v hs
  obtain ⟨hJ1, hJk⟩ := hs
  refine ⟨(hCG hVv hV'v hJ1).1, fun R hR p hp f hf d => ⟨(hCh.mapsCoeffsInto_of_isMember c hVv hGV hR hp).1 f hf.1 d, fun R' hR' hle => ?_⟩⟩
  have hp' := isMember_of_le_of_isLocalSubalgebra hB c hVv hR (isLocalSubalgebra_of_isSeparatedVariety hB hV hV'v hR') hle hp
  exact hJk R' hR' p hp' f (hf.2 R' hR' hle) d

theorem isStrictlyStable_of_forall_isMonomialIdeal_pullback (hV : VarietyProperties vk) (hK : CoeffPreservationProperties vk) (hM : ModelProperties vk) (hCh : ChainProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} {W : ModelSpace vk K} (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ V₁ J, IsOpenSubspace V₁ V → IsCoherentIdealSheaf V₁ J → (∀ R ∈ V₁, IsMonomialIdeal (pullback F.X F.π) J R) → IsStrictlyStable c V₁ J := by
  intro K _ _ j F V W c hW hVW hGV V₁ J hV1 hJ hmono
  refine ⟨hJ, fun R hR p hp => ?_⟩
  have hRV : R ∈ V := hV1.1 hR
  have hVv : IsSeparatedVariety V := hV.openVar K V W (hM.var hW).1 hVW ⟨R, hRV⟩
  have hkR : MapsCoeffsInto p.τ R := (hCh.mapsCoeffsInto_of_isMember c hVv hGV hRV hp).1
  have hsc := ((hCh.pi c hW hVW hGV).2 R hRV p hp).2
  have hJR : J R = span R (J R ∩ monomials (pullback F.X F.π) R) := hmono R hR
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

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdeals
