import Desingularization.SemistableReduction.SncBlowups.MonomialBlowupLiesOver
import Desingularization.SemistableReduction.GlobalPresentations.StableRefinement
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsLogResolutionGoodLocus
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Submodule
universe u
variable {k : Type u} [Field k]

theorem isPoint_of_mem_normalizedBlowup (H : Hypotheses k) (A : LocalizedFrame k) {I : Desingularization.LogRegularModels.IdealSheaf k A.K} (hI : A.IsStable I) {R} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I) : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := by
  obtain ⟨⟨s, -, -, sch, seq⟩, -⟩ := (H.nv A.K A.j A.F A.F.X I A.F.var A.F.inv hI.1.1 hI.1.2.1).1
  rw [seq] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨B, hB, hRB⟩ := hR
  exact ⟨B, sch B hB, hRB⟩

theorem isStrictlyStable_of_isMonomialIdeal (H : Hypotheses k) (hC : PresentationChainWordProperties k) (hK : CoeffPreservationProperties k) (A : LocalizedFrame k) {I : Desingularization.LogRegularModels.IdealSheaf k A.K} (hI : A.IsStable I)
    {V : Desingularization.LogRegularModels.Model k A.K} (hVW : V ⊆ Desingularization.LogRegularModels.normalizedBlowup A.space I) {m : Desingularization.LogRegularModels.IdealSheaf k A.K} (hm : Desingularization.LogRegularModels.IsCoherentIdeal V m) (hM : ∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal A.uniformizerIdeal m R) :
    Desingularization.SemistableReduction.BallFamilies.IsStrictlyStable A.c V m := by
  refine ⟨hm, fun R hR p hp => ?_⟩
  have hRW := hVW hR
  have kR : PreservesCoeffs p.τ R := (hC.eqv_of_inv_blowup A.c A.F.var A.F.inv ⟨hI.1.1, hI.1.2.1, hI.2⟩).2 R hRW p hp
  have dom : ∃ R₀ ∈ A.F.X, Desingularization.LogRegularModels.Dominates R R₀ := by
    obtain ⟨R₁, h1, -, -, -, -, -, -, dm⟩ := hRW
    exact ⟨R₁, h1, dm⟩
  have sc := (hC.mono_eqv A.c (H.sm A.K A.j A.F) (isOpenSubspace_of_subset A.F.inv subset_rfl) A.F.inv R
    (isPoint_of_mem_normalizedBlowup H A hI hRW) dom p hp kR).2
  intro f hf
  rw [hM R hR] at hf ⊢
  refine hK.kspan p.τ kR (fun g hg => ?_) f hf
  obtain ⟨u, hu, -, e⟩ := sc g hg.2
  intro d
  rw [e, MvPowerSeries.coeff_C_mul, mul_comm]
  exact Submodule.smul_mem _ (⟨MvPowerSeries.coeff d u, hu d⟩ : R) (subset_span hg)

theorem isCosupportedIn_of_isMonomialIdeal {K : Type u} [Field K] [Algebra k K] {π : Desingularization.LogRegularModels.IdealSheaf k K} {V W : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsOpenSubspace V W)
    {m : Desingularization.LogRegularModels.IdealSheaf k K} (hm : Desingularization.LogRegularModels.IsCoherentIdeal V m) (hM : ∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal π m R) : Desingularization.LogRegularModels.IsCosupportedIn V m π := by
  intro R hR
  obtain ⟨B, chB, hRB, sub⟩ := hV.2 R hR
  obtain ⟨S, -, -, ⟨f, hfS, f0⟩, e⟩ := hm B chB sub
  have hf : f ∈ m R := by rw [e R hRB]; exact subset_span hfS
  obtain ⟨m₀, hm₀⟩ : (m R ∩ Desingularization.LogRegularModels.monomials π R).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hM R hR, hne] at hf
    simp [Desingularization.LogRegularModels.spanIn] at hf
    exact f0 hf
  intro x hx
  obtain ⟨xR, n, hn⟩ := hm₀.2.2.2 hx
  exact ⟨xR, n, span_mono (Set.singleton_subset_iff.2 hm₀.1) hn⟩
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsLogResolutionGoodLocus
