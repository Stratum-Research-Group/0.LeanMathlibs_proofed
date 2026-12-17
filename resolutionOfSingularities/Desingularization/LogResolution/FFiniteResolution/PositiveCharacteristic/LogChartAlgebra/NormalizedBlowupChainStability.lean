import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralClosureCoeffsMul
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem stabilizesIdeal_of_normalizedBlowup_chain (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k)
    (hS : PowerSeriesMapProperties k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} (c : PresentationChain F F.X) {J J' J'' : IdealSheaf k K} (c' : PresentationChain F (normalizedBlowup F.X J))
    (d : ℕ) (hJ : IsCoherentIdeal F.X J) (hcs : ∀ m ∈ c.M, m.StabilizesIdeal F.X J)
    (hF2 : List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily (normalizedBlowup F.X J)) =>
      ∀ R ∈ normalizedBlowup F.X J, m'.presentationsAt R ⊆ m.presentationsAt R) c.M c'.M)
    (hc's : ∀ m ∈ c'.M, m.StabilizesIdeal (normalizedBlowup F.X J) J')
    (hpull : ∀ R ∈ normalizedBlowup F.X J, pullback F.X J'' R = mulIdeal (powIdeal (pullback F.X J) (d + 1)) J' R) :
    ∀ m ∈ c.M, m.StabilizesIdeal F.X J'' := by
  intro m hm R hR p hp f hf e
  have hX := F.var
  have hvar := hN.var hX hJ
  have hW := hvar.1
  have hloc : ∀ R' ∈ normalizedBlowup F.X J, IsLocalSubalgebra R' := fun R' hR' => by
    obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR'
    exact (hB.pt ⟨A, hA, hRA⟩).1
  refine (hN2.icl_test hX hvar.2.1 hloc hR).2 ?_
  intro R' hR' hdom
  obtain ⟨m', hm', hrel⟩ := exists_mem_rel_of_forall₂ hF2 m hm
  obtain ⟨i, hi⟩ := m'.cover R' hR'
  have hp'm : m'.p i ∈ m.presentationsAt R' := hrel R' hR' ⟨i, rfl, R', hi, le_rfl, subset_rfl⟩
  obtain ⟨i', hi', R₁, hR₁, hdom1⟩ := hp'm
  obtain ⟨l, rfl, R₀, hR₀, hdom0⟩ := hp
  have hR₀X : R₀ ∈ F.X := (m.chart l).2.1 hR₀
  have hR₁X : R₁ ∈ F.X := (m.chart i').2.1 hR₁
  have hdom0' : Dominates R' R₀ := ⟨hdom0.1.trans hdom.1, hdom0.2.trans hdom.2⟩
  have h10 : R₁ = R₀ := hV.dom_eq hX hR₁X hR₀X (hloc R' hR') hdom1 hdom0'
  obtain ⟨-, cc, hcc, hτ⟩ := m.compat i' l R₀ ⟨h10 ▸ hR₁, hR₀⟩
  rw [hτ f]
  have hk : Preserves (m'.p i).τ R' :=
    preserves_of_isLocalizationOf hS (m'.p i).τ (m'.p i).id0 (preserves_expansion_and_radius_mem_of_isAdaptedToChart (m'.chart i).2.2.1).1 (isLocalizationOf_of_mem_spec hi)
  have hpa : pullback F.X J R' = spanIn R' (J R) := hId.pull_at hX hR (hloc R' hR') hdom
  have hpR : m'.p i ∈ m.presentationsAt R := ⟨i', hi', R₀, h10 ▸ hR₁, hdom0⟩
  have g1 : HasCoeffsInIntegralClosure (m'.p i).τ R' (Submodule.span R' (pullback F.X J R')) := by
    apply hasCoeffsInIntegralClosure_span hIc _ hk
    intro x hx
    have e1 : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (pullback F.X J R') = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (J R) := by rw [hpa]; exact (hIc.span (R := R')).2.1
    rw [e1, ← (hIc.span (R := R')).1]
    rw [hpa] at hx
    refine hasCoeffsIn_spanIn_of_mem_spanIn _ hk (fun g hg => ?_) x hx
    rw [(hIc.span (R := R')).1]
    intro e'
    have := hcs m hm R hR _ hpR g hg e'
    exact hIc.mono hdom.1 (fun y hy => (hIc.span (R := R')).2.2.1 (Submodule.subset_span hy)) this
  have g2 : HasCoeffsInIntegralClosure (m'.p i).τ R' (Submodule.span R' (J' R')) :=
    hasCoeffsInIntegralClosure_span hIc _ hk (fun x hx => hc's m' hm' R' hR' _ ⟨i, rfl, R', hi, le_rfl, subset_rfl⟩ x hx)
  have g3 := hasCoeffsInIntegralClosure_mul hIc _ hk (hasCoeffsInIntegralClosure_pow_succ hIc _ hk g1 d) g2
  have hfI : f ∈ mulIdeal (powIdeal (pullback F.X J) (d + 1)) J' R' := by
    rw [← hpull R' hR', hId.pull_at hX hR (hloc R' hR') hdom]
    exact Submodule.subset_span hf
  rw [mulIdeal_powIdeal_eq_span_pow_mul] at hfI
  have key := g3 f hfI
  have hI : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (J'' R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' ((Submodule.span R' (pullback F.X J R') ^ (d + 1) *
      Submodule.span R' (J' R') : Submodule R' K) : Set K) := by
    rw [← mulIdeal_powIdeal_eq_span_pow_mul, ← hpull R' hR', hId.pull_at hX hR (hloc R' hR') hdom]
    exact (hIc.span (R := R')).2.1.symm
  rw [hI, ← (hIc.span (R := R')).1]
  refine hS.coefIn_subst (fun t => ⟨fun e' => hdom0'.1 ((hcc.1 t).1 e'), (hcc.1 t).2⟩) ?_ e
  rw [(hIc.span (R := R')).1]
  rw [hi'] at key
  exact key

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients
