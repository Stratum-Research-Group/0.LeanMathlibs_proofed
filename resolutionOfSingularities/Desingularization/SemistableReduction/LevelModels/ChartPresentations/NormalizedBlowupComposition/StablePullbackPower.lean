import Desingularization.SemistableReduction.LogChartAlgebra.BlowupStabilityCriterion
import Desingularization.SemistableReduction.LogChartAlgebra.MulPowIdealSpan
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.CenterOnNormalizedBlowup
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.NormalizedBlowupComposition.StablePullback
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BirationalAlgebra.BlowupOfBlowup
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra hiding BlowupOfBlowup.isStable_of_pull_eq_mulIdeal_powIdeal
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable IsNormalizedBlowupCenterChart IsUniqueCenterInTube IsUniqueCenterInTube.isLogRegular_of_modelBoundsTaylorNorm IsUniqueCenterInTube.le_of_isCenterInBlowup IsUniqueCenterInTube.le_of_isPrincipalSubmodule IsUniqueCenterInTube.isMonomialSubmodule_span_of_le IsUniqueCenterInTube.isMonomialSubmodule_of_isPrincipalSubmodule IsUniqueCenterInTube.exists_eq_idealNorm_and_pos_and_le IsUniqueCenterInTube.isPrincipalSubmodule_of_isCenterInBlowup IsUniqueCenterInTube.pullback_eq_span IsUniqueCenterInTube.isLogRegular_of_le_of_isMonomialSubmodule IsUniqueCenterInTube.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe IsUniqueCenterInTube.modelBoundsTaylorNorm_of_isMonomialSubmodule ExistsIdealSeeingOnRegion Hypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_of_mem_spanIn_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) {x : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) : x ∈ R := by
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add _ _ _ _ ha hb => exact R.add_mem ha hb
  | smul a _ _ hb => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hb

theorem isStable_of_pullback_eq_mul_pow (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hId : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k)
    (hS : CoeffSpanProperties k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} (c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F F.X) {J J' J'' : Desingularization.LogRegularModels.IdealSheaf k K} (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F (Desingularization.LogRegularModels.normalizedBlowup F.X J))
    (d : ℕ) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal F.X J) (hcs : ∀ m ∈ c.M, m.IsStable F.X J)
    (hF2 : List.Forall₂ (fun (m : ChartFamily F.X) (m' : ChartFamily (Desingularization.LogRegularModels.normalizedBlowup F.X J)) =>
      ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X J, m'.presAt R ⊆ m.presAt R) c.M c'.M)
    (hc's : ∀ m ∈ c'.M, m.IsStable (Desingularization.LogRegularModels.normalizedBlowup F.X J) J')
    (hpull : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X J, Desingularization.LogRegularModels.pullback F.X J'' R = mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback F.X J) (d + 1)) J' R)
    (hJ'' : Desingularization.LogRegularModels.IsCoherentIdeal F.X J'') (hJc : Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.LogRegularModels.normalizedBlowup F.X J) (Desingularization.LogRegularModels.pullback F.X J) (Desingularization.LogRegularModels.pullback F.X F.π))
    (hJ'c : Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.LogRegularModels.normalizedBlowup F.X J) J' (Desingularization.LogRegularModels.pullback F.X F.π)) :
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
  have hp'm : m'.p i ∈ m.presAt R' := hrel R' hR' ⟨i, rfl, R', hi, le_rfl, subset_rfl⟩
  obtain ⟨i', hi', R₁, hR₁, hdom1⟩ := hp'm
  obtain ⟨l, rfl, R₀, hR₀, hdom0⟩ := hp
  have hR₀X : R₀ ∈ F.X := (m.chart l).2.1 hR₀
  have hR₁X : R₁ ∈ F.X := (m.chart i').2.1 hR₁
  have hdom0' : Desingularization.LogRegularModels.Dominates R' R₀ := ⟨hdom0.1.trans hdom.1, hdom0.2.trans hdom.2⟩
  have h10 : R₁ = R₀ := hV.dom_eq hX hR₁X hR₀X (hloc R' hR') hdom1 hdom0'
  have hRloc : IsLocalSubalgebra R := by
    obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hR
    exact (hB.pt ⟨A, hA, hRA⟩).1
  have hR0 : R = R₀ := hV.dom_eq hX hR hR₀X hRloc ⟨le_rfl, subset_rfl⟩ hdom0
  have hI : Desingularization.LogRegularModels.integralClosureIdeal R' (J'' R) = Desingularization.LogRegularModels.integralClosureIdeal R' ((Submodule.span R' (Desingularization.LogRegularModels.pullback F.X J R') ^ (d + 1) *
      Submodule.span R' (J' R') : Submodule R' K) : Set K) := by
    rw [← mulIdeal_powIdeal_eq_span_pow_mul, ← hpull R' hR', hId.pull_at hX hR (hloc R' hR') hdom]
    exact (hIc.span (R := R')).2.1.symm
  by_cases hv : (1 : K) ∈ Desingularization.LogRegularModels.pullback F.X F.π R
  · have hvR : (1 : K) ∈ F.π R := by rw [← hId.pull_self hX F.idl hR]; exact hv
    have hπR' : (1 : K) ∈ Desingularization.LogRegularModels.pullback F.X F.π R' := by
      rw [hId.pull_at hX hR (hloc R' hR') hdom]; exact Submodule.subset_span hvR
    have h1J : (1 : K) ∈ Submodule.span R' (Desingularization.LogRegularModels.pullback F.X J R') := by
      obtain ⟨-, n, hn⟩ := hJc R' hR' hπR'; rw [one_pow] at hn; exact hn
    have h1J' : (1 : K) ∈ Submodule.span R' (J' R') := by
      obtain ⟨-, n, hn⟩ := hJ'c R' hR' hπR'; rw [one_pow] at hn; exact hn
    have h1 : (1 : K) ∈ (Submodule.span R' (Desingularization.LogRegularModels.pullback F.X J R') ^ (d + 1) * Submodule.span R' (J' R') :
        Submodule R' K) := by
      simpa using Submodule.mul_mem_mul (Submodule.pow_mem_pow _ h1J (d + 1)) h1J'
    have hRl : R ∈ Desingularization.LogRegularModels.spec (m.A l) := by rw [hR0]; exact hR₀
    have hkR : PreservesCoeffs (m.p l).τ R :=
      preservesCoeffs_of_isLocalizationOf hS (m.p l).τ (m.p l).id0 (preservesCoeffs_and_radius_mem_of_isAlgebraicOn (m.chart l).2.2.1).1 (isLocalizationOf_of_mem_spec hRl)
    have hfR : f ∈ R := by
      obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
      obtain ⟨S, -, hSA, -, hS''⟩ := hJ'' A hA hAX
      rw [hS'' R hRA] at hf
      exact mem_of_mem_spanIn_of_subset (fun x hx => (hB.spec_iff.mp hRA).2.1 (hSA hx)) hf
    have hx : coeff e ((m.p l).τ f) ∈ R' := hdom.1 (hkR f hfR e)
    rw [hI]
    apply (hIc.span (R := R')).2.2.1
    apply Submodule.subset_span
    have := Submodule.smul_mem _ (⟨_, hx⟩ : R') h1
    simpa [Subalgebra.smul_def] using this
  have hvt : R₀ ∈ m.vt := by rw [← hR0]; exact c.vt m hm R hR hv
  obtain ⟨-, hrep⟩ := m.compat i' l R₀ ⟨h10 ▸ hR₁, hR₀⟩
  obtain ⟨cc, hcc, hτ⟩ := hrep hvt
  rw [hτ f]
  have hk : PreservesCoeffs (m'.p i).τ R' :=
    preservesCoeffs_of_isLocalizationOf hS (m'.p i).τ (m'.p i).id0 (preservesCoeffs_and_radius_mem_of_isAlgebraicOn (m'.chart i).2.2.1).1 (isLocalizationOf_of_mem_spec hi)
  have hpa : Desingularization.LogRegularModels.pullback F.X J R' = Desingularization.LogRegularModels.spanIn R' (J R) := hId.pull_at hX hR (hloc R' hR') hdom
  have hpR : m'.p i ∈ m.presAt R := ⟨i', hi', R₀, h10 ▸ hR₁, hdom0⟩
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
  rw [hI, ← (hIc.span (R := R')).1]
  refine hS.coefIn_subst (fun t => ⟨fun e' => hdom0'.1 ((hcc.1 t).1 e'), (hcc.1 t).2⟩) ?_ e
  rw [(hIc.span (R := R')).1]
  rw [hi'] at key
  exact key

end Desingularization.SemistableReduction.BlowupFamilies.NormalizedBlowupComposition.StablePullback
