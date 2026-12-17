import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MonomialBlowupsOverPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LogResolutionOfLogRegularLocus
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Submodule
universe u
variable {k : Type u} [Field k]

theorem isPoint_of_mem_normalizedBlowup (H : LocalResolutionHypotheses k) (A : LocalizedFrame k) {I : IdealSheaf k A.K} (hI : A.IsStable I) {R} (hR : R ∈ normalizedBlowup A.space I) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsPoint R := by
  obtain ⟨⟨s, -, -, sch, seq⟩, -⟩ := (H.nv A.K A.j A.F A.F.X I A.F.var A.F.inv hI.1.1 hI.1.2.1).1
  rw [seq] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨B, hB, hRB⟩ := hR
  exact ⟨B, sch B hB, hRB⟩

theorem isStrictlyStable_of_isMonomialIdeal (H : LocalResolutionHypotheses k) (hC : ChainProperties k) (hK : PreservationProperties k) (A : LocalizedFrame k) {I : IdealSheaf k A.K} (hI : A.IsStable I)
    {V : BirationalSpace k A.K} (hVW : V ⊆ normalizedBlowup A.space I) {m : IdealSheaf k A.K} (hm : IsCoherentIdeal V m) (hM : ∀ R ∈ V, IsMonomialIdeal A.boundaryIdeal m R) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.IsStrictlyStable A.c V m := by
  refine ⟨hm, fun R hR p hp => ?_⟩
  have hRW := hVW hR
  have kR : Preserves p.τ R := (hC.isEquivariant_and_blowup_of_isStable A.c A.F.var A.F.inv ⟨hI.1.1, hI.1.2.1, hI.2⟩).2 R hRW p hp
  have dom : ∃ R₀ ∈ A.F.X, Dominates R R₀ := by
    obtain ⟨R₁, h1, -, -, -, -, -, -, dm⟩ := hRW
    exact ⟨R₁, h1, dm⟩
  have sc := (hC.mono_eqv A.c (H.sm A.K A.j A.F) (isOpenIn_of_subset A.F.inv subset_rfl) A.F.inv R
    (isPoint_of_mem_normalizedBlowup H A hI hRW) dom p hp kR).2
  intro f hf
  rw [hM R hR] at hf ⊢
  refine hK.kspan p.τ kR (fun g hg => ?_) f hf
  obtain ⟨u, hu, -, e⟩ := sc g hg.2
  intro d
  rw [e, MvPowerSeries.coeff_C_mul, mul_comm]
  exact Submodule.smul_mem _ (⟨MvPowerSeries.coeff d u, hu d⟩ : R) (subset_span hg)

theorem isCosupportedIn_of_isMonomialIdeal {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {V W : BirationalSpace k K} (hV : IsOpenIn V W)
    {m : IdealSheaf k K} (hm : IsCoherentIdeal V m) (hM : ∀ R ∈ V, IsMonomialIdeal π m R) : IsCosupportedIn V m π := by
  intro R hR
  obtain ⟨B, chB, hRB, sub⟩ := hV.2 R hR
  obtain ⟨S, -, -, ⟨f, hfS, f0⟩, e⟩ := hm B chB sub
  have hf : f ∈ m R := by rw [e R hRB]; exact subset_span hfS
  obtain ⟨m₀, hm₀⟩ : (m R ∩ monomials π R).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hM R hR, hne] at hf
    simp [spanIn] at hf
    exact f0 hf
  intro x hx
  obtain ⟨xR, n, hn⟩ := hm₀.2.2.2 hx
  exact ⟨xR, n, span_mono (Set.singleton_subset_iff.2 hm₀.1) hn⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LogResolutionOfLogRegularLocus
