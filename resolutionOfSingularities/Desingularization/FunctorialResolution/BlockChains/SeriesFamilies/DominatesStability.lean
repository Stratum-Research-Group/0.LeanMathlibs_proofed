import Desingularization.SemistableReduction.SeriesFamilies.DominatesStability
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.IntegralClosureStability
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.StrictStability
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.isMember_of_dominates (hV : NormalVarietyProperties k) {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}
    (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (hVv : Desingularization.LogRegularModels.IsNormalVariety V) {R R' : Subalgebra k K} {p : LocalPresentation k K} (hR : R ∈ V) (hR' : IsLocalSubalgebra R')
    (hdom : Desingularization.LogRegularModels.Dominates R' R) (hp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R' p) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p := by
  rcases hp with h | ⟨m, hm, hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨m, hm, mem_presentationsAt_of_dominates hV m hVv hR hR' hdom hp⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.pull_preserves_stability_of_liesOver (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hId : CoherentIdealProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {W J}, Desingularization.LogRegularModels.IsNormalVariety V → F.G.IsCoveredByInvariantCharts V → Desingularization.LogRegularModels.IsNormalVariety W → F.G.IsCoveredByInvariantCharts W → LiesOver W V →
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant c W → (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c V J → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable c W (Desingularization.LogRegularModels.pullback V J)) ∧ (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c V J → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c W (Desingularization.LogRegularModels.pullback V J)) := by
  intro K _ _ j F V c W J hVv hGV hWv hGW hov he
  have hloc : ∀ R' ∈ W, IsLocalSubalgebra R' := fun R' hR' => isLocalSubalgebra_of_mem_variety hB hV hWv hR'
  constructor
  · rintro ⟨hJ1, hJ2, hJ3⟩
    obtain ⟨h1, -, h3⟩ := hId.pull_idl hVv (isOpenIn_self hV hWv) hov hJ1
    refine ⟨h1, h3 F.G hGV hGW hJ2, fun m hm R' hR' p hp f hf => ?_⟩
    obtain ⟨R, hR, hdom⟩ := hov R' hR'
    have hpR : p ∈ m.presentationsAt R := mem_presentationsAt_of_dominates hV m hVv hR (hloc R' hR') hdom hp
    have hpull : Desingularization.LogRegularModels.pullback V J R' = Desingularization.LogRegularModels.spanIn R' (J R) := hId.pull_at hVv hR (hloc R' hR') hdom
    rw [hpull] at hf ⊢
    have hs : Desingularization.LogRegularModels.integralClosureIdeal R (J R) ⊆ Desingularization.LogRegularModels.integralClosureIdeal R' (Desingularization.LogRegularModels.spanIn R' (J R)) := by
      rw [hI.span.2.1]
      exact hI.mono hdom.1 (subset_integralClosure hI)
    have h := hK.kspan p.τ (he R' hR' p (Or.inr ⟨m, hm, hp⟩)) (S := J R) (T := Desingularization.LogRegularModels.integralClosureIdeal R' (Desingularization.LogRegularModels.spanIn R' (J R)))
      (fun g hg d => by rw [hI.span.1]; exact hs (hJ3 m hm R hR p hpR g hg d)) f hf
    intro d
    have := h d
    rwa [hI.span.1] at this
  · rintro ⟨hJ1, hJk⟩
    obtain ⟨h1, -, -⟩ := hId.pull_idl hVv (isOpenIn_self hV hWv) hov hJ1
    refine ⟨h1, fun R' hR' p hp => ?_⟩
    obtain ⟨R, hR, hdom⟩ := hov R' hR'
    have hpull : Desingularization.LogRegularModels.pullback V J R' = Desingularization.LogRegularModels.spanIn R' (J R) := hId.pull_at hVv hR (hloc R' hR') hdom
    have hpR : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.isMember_of_dominates hV c hVv hR (hloc R' hR') hdom hp
    intro f hf
    rw [hpull] at hf ⊢
    exact hK.kspan p.τ (he R' hR' p hp) (S := J R) (T := J R)
      (fun g hg d => subset_spanIn (hJk R hR p hpR g hg d)) f hf

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.isStrictlyStable_closeUp_of_isStrictlyStable (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hCG : ClosureExtensionProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) {V' J}, Desingularization.LogRegularModels.IsNormalVariety V → F.G.IsCoveredByInvariantCharts V → Desingularization.LogRegularModels.IsNormalVariety V' → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c V' J → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c V (Desingularization.LogRegularModels.extendByClosure V' J) := by
  intro K _ _ j F V c V' J hVv hGV hV'v hs
  obtain ⟨hJ1, hJk⟩ := hs
  refine ⟨(hCG hVv hV'v hJ1).1, fun R hR p hp f hf d => ⟨(hCh.mapsCoeffsInto_of_isMember c hVv hGV hR hp).1 f hf.1 d, fun R' hR' hle => ?_⟩⟩
  have hp' := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.isMember_mono_of_isLocalSubalgebra hB c hVv hR (isLocalSubalgebra_of_mem_variety hB hV hV'v hR') hle hp
  exact hJk R' hR' p hp' f (hf.2 R' hR' hle) d

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StrictStability.isStrictlyStable_of_monomial_on_model (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hM : NormalizedBlowupModelProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} {W : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ V₁ J, Desingularization.LogRegularModels.IsOpenSubspace V₁ V → Desingularization.LogRegularModels.IsCoherentIdeal V₁ J → (∀ R ∈ V₁, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) J R) → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c V₁ J := by
  intro K _ _ j F V W c hW hVW hGV V₁ J hV1 hJ hmono
  refine ⟨hJ, fun R hR p hp => ?_⟩
  have hRV : R ∈ V := hV1.1 hR
  have hVv : Desingularization.LogRegularModels.IsNormalVariety V := hV.openVar K V W (hM.var hW).1 hVW ⟨R, hRV⟩
  have hkR : PreservesCoeffs p.τ R := (hCh.mapsCoeffsInto_of_isMember c hVv hGV hRV hp).1
  have hsc := ((hCh.pi c hW hVW hGV).2 R hRV p hp).2
  have hJR : J R = Desingularization.LogRegularModels.spanIn R (J R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) := hmono R hR
  intro f hf
  rw [hJR] at hf ⊢
  refine hK.kspan p.τ hkR (S := J R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) (T := J R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) ?_ f hf
  rintro g ⟨hgJ, hgM⟩ d
  obtain ⟨u, hu, -, hτ⟩ := hsc g hgM
  rw [hτ, coeff_C_mul]
  have hmem : g ∈ Submodule.span R (J R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R) := Submodule.subset_span ⟨hgJ, hgM⟩
  have := Submodule.smul_mem (Submodule.span R (J R ∩ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R)) (⟨coeff d u, hu d⟩ : R) hmem
  show _ ∈ Submodule.span R _
  convert this using 1
  rw [mul_comm]
  rfl

end Desingularization.SemistableReduction.BallFamilies.StrictStability
