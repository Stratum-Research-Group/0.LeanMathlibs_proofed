import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.DescendedIdealNormPow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace LiftedIdealNormBounds

theorem localSeminorm_pow {k K : Type u} [CommRing k] [Field K] [Algebra k K] (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) :
    ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by rw [pow_zero, pow_zero, w.one]
  | n + 1 => by rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, localSeminorm_pow w hx n, pow_succ]

theorem le_of_mem_spec {k K : Type u} [CommRing k] [Field K] [Algebra k K] {Ach R : Subalgebra k K} (h : R ∈ spec Ach) :
    Ach ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem liftedIdealNormBoundedByUniformizerPow (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] : LiftedIdealNormBoundedByUniformizerPow p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy J hJ
  obtain ⟨hI, -, hJC, -⟩ := hJ
  obtain ⟨hB, hVar, hIΛ, hPΛ⟩ := chartAxioms_and_properties_of_hasWittBaseOver hstd.1
  have hIX : IsCoherentIdeal yy.tiltData.T.F.X (liftIdeal yy J) := isCoherentIdeal_liftIdeal hB hVar hIΛ yy J hI
  have hCX := isCosupportedIn_liftIdeal hIΛ yy J hJC
  have hCy : UntiltFieldIsValued Vp := hstd.2.2.1.1
  have hXv : IsNormalVariety yy.tiltData.T.F.X := yy.tiltData.T.F.var
  have hps : ∀ R ∈ yy.tiltData.T.F.X, pullback yy.tiltData.T.F.X yy.tiltData.T.F.π R = yy.tiltData.T.F.π R :=
    fun R hR => hIΛ.pull_self hXv yy.tiltData.T.F.idl hR
  have hπX : IsCoherentIdeal yy.tiltData.T.F.X (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) := by
    intro A hA hAX
    obtain ⟨S, h1, h2, h3, h4⟩ := yy.tiltData.T.F.idl A hA hAX
    exact ⟨S, h1, h2, h3, fun R hR => by rw [hps R (hAX hR)]; exact h4 R hR⟩
  obtain ⟨M₀, hM₀⟩ := hIΛ.pow_le hXv hIX hπX hCX
  refine ⟨M₀, fun P r hPi => ?_⟩
  obtain ⟨D, hD, jP, hL, rfl⟩ := hPi
  obtain ⟨w, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.untiltPointHasSeminorm_of_commRing Λ t yy.tiltData.Kh p O Vp hCy P
  rw [untiltIdealNorm_eq_idealNorm_of_liesOver hw]
  have hL' := hL
  obtain ⟨hsub, -⟩ := hL'
  have hle : D.R ≤ w.R := fun x hx => by rw [hw.1]; exact hsub ⟨x, hx⟩
  have h1 : ∀ f ∈ D.R, w.v f ≤ 1 := fun f hf => by
    rw [hw.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift Vp D P jP hL ⟨f, hf⟩
  obtain ⟨R, hR, hc⟩ := hPΛ.cen_ex hle h1
  obtain ⟨hAch, hAX, hgen⟩ := yy.tiltData.T.chR D hD
  have hno := hPΛ.norm_ops hXv hIX hIX ⟨R, hAX hR, hc⟩
  refine ⟨?_, hno.2.2.2.2.2.1⟩
  have hpiv : w.v ((D.πR : D.R) : yy.tiltData.Kh) =
      (untiltNorm Vp (jP (D.C.definingEquation p)) (jP (∏ i, D.C.coord i ^ D.C.α i)) : ℝ) := by
    rw [hw.2]; exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift Vp D P jP hL).1
  obtain ⟨S, hSf, hSA, ⟨f0, hf0, -⟩, hSgen⟩ := hIX D.R hAch hAX
  have hπmem : ((D.πR : D.R) : yy.tiltData.Kh) ∈ Submodule.span R (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π R) := by
    refine Submodule.subset_span ?_
    rw [hgen R hR]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hmem : ((D.πR : D.R) : yy.tiltData.Kh) ^ M₀ ∈ liftIdeal yy J R :=
    hM₀ M₀ le_rfl R (hAX hR) (Submodule.pow_mem_pow _ hπmem M₀)
  have hSR : S ⊆ (R : Set yy.tiltData.Kh) := fun f hf => le_of_mem_spec hR (hSA hf)
  have hb := (hPΛ.norm hXv (hAX hR) hc hSf ⟨f0, hf0⟩ hSR (hSgen R hR)).2 _ hmem
  rw [localSeminorm_pow w (hle (D.πR).2) M₀, hpiv] at hb
  exact hb

end LiftedIdealNormBounds
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
