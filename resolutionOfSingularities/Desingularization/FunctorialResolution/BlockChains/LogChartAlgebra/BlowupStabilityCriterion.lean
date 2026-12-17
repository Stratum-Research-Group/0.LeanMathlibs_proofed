import Desingularization.SemistableReduction.LogChartAlgebra.BlowupStabilityCriterion
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupCenter
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.BlowupOfBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BirationalAlgebra.BlowupOfBlowup.isStable_of_pull_eq_mulIdeal_powIdeal (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hId : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k)
    (hS : CoeffSpanProperties k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) {J J' J'' : Desingularization.LogRegularModels.IdealSheaf k K} (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F (Desingularization.LogRegularModels.normalizedBlowup F.X J))
    (d : ℕ) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal F.X J) (hcs : ∀ m ∈ c.M, m.IsStable F.X J)
    (hF2 : List.Forall₂ (fun (m : PresentationFamily F.X) (m' : PresentationFamily (Desingularization.LogRegularModels.normalizedBlowup F.X J)) =>
      ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X J, m'.presentationsAt R ⊆ m.presentationsAt R) c.M c'.M)
    (hc's : ∀ m ∈ c'.M, m.IsStable (Desingularization.LogRegularModels.normalizedBlowup F.X J) J')
    (hpull : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X J, Desingularization.LogRegularModels.pullback F.X J'' R = mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback F.X J) (d + 1)) J' R) :
    ∀ m ∈ c.M, m.IsStable F.X J'' := by
  intro m hm R hR p hp f hf e
  have hX := F.var
  have hvar := hN.var hX hJ
  have hW := hvar.1
  have hloc : ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup F.X J, IsLocalSubalgebra R' := fun R' hR' => by
    obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR'
    exact (hB.pt ⟨A, hA, hRA⟩).1
  refine (hN2.icl_test hX hvar.2.1 hloc hR).2 ?_
  intro R' hR' hdom
  obtain ⟨m', hm', hrel⟩ := exists_mem_of_forall₂_of_mem hF2 m hm
  obtain ⟨i, hi⟩ := m'.cover R' hR'
  have hp'm : m'.p i ∈ m.presentationsAt R' := hrel R' hR' ⟨i, rfl, R', hi, le_rfl, subset_rfl⟩
  obtain ⟨i', hi', R₁, hR₁, hdom1⟩ := hp'm
  obtain ⟨l, rfl, R₀, hR₀, hdom0⟩ := hp
  have hR₀X : R₀ ∈ F.X := (m.chart l).2.1 hR₀
  have hR₁X : R₁ ∈ F.X := (m.chart i').2.1 hR₁
  have hdom0' : Desingularization.LogRegularModels.Dominates R' R₀ := ⟨hdom0.1.trans hdom.1, hdom0.2.trans hdom.2⟩
  have h10 : R₁ = R₀ := hV.dom_eq hX hR₁X hR₀X (hloc R' hR') hdom1 hdom0'
  obtain ⟨-, cc, hcc, hτ⟩ := m.compat i' l R₀ ⟨h10 ▸ hR₁, hR₀⟩
  rw [hτ f]
  have hk : PreservesCoeffs (m'.p i).τ R' :=
    preservesCoeffs_of_isLocalizationOf hS (m'.p i).τ (m'.p i).id0 (preservesCoeffs_and_radius_mem_of_isAlgebraicOn (m'.chart i).2.2.1).1 (isLocalizationOf_of_mem_spec hi)
  have hpa : Desingularization.LogRegularModels.pullback F.X J R' = Desingularization.LogRegularModels.spanIn R' (J R) := hId.pull_at hX hR (hloc R' hR') hdom
  have hpR : m'.p i ∈ m.presentationsAt R := ⟨i', hi', R₀, h10 ▸ hR₁, hdom0⟩
  have g1 : MapsToIntegralClosureCoeffs (m'.p i).τ R' (Submodule.span R' (Desingularization.LogRegularModels.pullback F.X J R')) := by
    apply mapsToIntegralClosureCoeffs_span hIc _ hk
    intro x hx
    have e1 : Desingularization.LogRegularModels.integralClosureIdeal R' (Desingularization.LogRegularModels.pullback F.X J R') = Desingularization.LogRegularModels.integralClosureIdeal R' (J R) := by rw [hpa]; exact (hIc.span (R := R')).2.1
    rw [e1, ← (hIc.span (R := R')).1]
    rw [hpa] at hx
    refine hasCoeffsIn_spanIn_of_mem_spanIn _ hk (fun g hg => ?_) x hx
    rw [(hIc.span (R := R')).1]
    intro e'
    have := hcs m hm R hR _ hpR g hg e'
    exact hIc.mono hdom.1 (fun y hy => (hIc.span (R := R')).2.2.1 (Submodule.subset_span hy)) this
  have g2 : MapsToIntegralClosureCoeffs (m'.p i).τ R' (Submodule.span R' (J' R')) :=
    mapsToIntegralClosureCoeffs_span hIc _ hk (fun x hx => hc's m' hm' R' hR' _ ⟨i, rfl, R', hi, le_rfl, subset_rfl⟩ x hx)
  have g3 := mapsToIntegralClosureCoeffs_mul hIc _ hk (mapsToIntegralClosureCoeffs_pow_succ hIc _ hk g1 d) g2
  have hfI : f ∈ mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback F.X J) (d + 1)) J' R' := by
    rw [← hpull R' hR', hId.pull_at hX hR (hloc R' hR') hdom]
    exact Submodule.subset_span hf
  rw [mulIdeal_powIdeal_eq_span_pow_mul] at hfI
  have key := g3 f hfI
  have hI : Desingularization.LogRegularModels.integralClosureIdeal R' (J'' R) = Desingularization.LogRegularModels.integralClosureIdeal R' ((Submodule.span R' (Desingularization.LogRegularModels.pullback F.X J R') ^ (d + 1) *
      Submodule.span R' (J' R') : Submodule R' K) : Set K) := by
    rw [← mulIdeal_powIdeal_eq_span_pow_mul, ← hpull R' hR', hId.pull_at hX hR (hloc R' hR') hdom]
    exact (hIc.span (R := R')).2.1.symm
  rw [hI, ← (hIc.span (R := R')).1]
  refine hS.coefIn_subst (fun t => ⟨fun e' => hdom0'.1 ((hcc.1 t).1 e'), (hcc.1 t).2⟩) ?_ e
  rw [(hIc.span (R := R')).1]
  rw [hi'] at key
  exact key

end Desingularization.SemistableReduction.BirationalAlgebra.BlowupOfBlowup
