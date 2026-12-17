import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeFrame
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FrameOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeFrameOverBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase
universe u

theorem cubeIsFrameOverBase_of_toricExtensionDominatesUnique (k : Type u) [CommRing k] {mt : ℕ} (t : Fin mt → k) (hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsCubeFrame k t) (hO : ToricExtensionDominatesUnique k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    (hP : PullToExtensionTrans k) (hIP : IdealNormPullToExtension k) (hPow : IdealNormPow k) (hL : FramePointsLieOverBase k) (hTr : CubeComapBaseMemOfBoundaryUnit k)
    (hB : CubeOpenInMonomialBlowup k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeIsFrameOverBase k t := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₀ hsc l X' c₀ μ hc hprin₀ hprin htr hadj
  haveI : FaithfulSMul k K' := faithfulSMul_of_faithfulSMul (K := K)
  haveI : FaithfulSMul k K'' := faithfulSMul_of_faithfulSMul (K := K')
  obtain ⟨F'', hX, hπ, hp, hdeg, hμdeg, htube, -, -, hq⟩ :=
    hC K' l X'.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase hBase hsc X') c₀ hc K'' μ htr hadj
  have hXopen : IsOpenSubspace X'.F.X X'.F.X := by
    refine ⟨subset_rfl, fun R hR => ?_⟩
    obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := X'.F.var
    rw [hXs] at hR
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
    refine ⟨A, hch A hA, hRA, ?_⟩
    rw [hXs]; exact Set.subset_biUnion_of_mem hA
  have key : ∀ w₁ : LocalSeminorm k K', w₁ ∈ X'.F.tube X'.F.X → ∀ w₀ : LocalSeminorm k K, w₁.RestrictsTo w₀ →
      idealNorm X'.F.X (idealPow X'.F.π c₀) w₁ = idealNorm F₀.X F₀.π w₀ ^ c₀ := by
    intro w₁ hw₁ w₀ h10
    rw [hPow K' X'.F.X X'.F.π w₁ c₀ X'.F.var X'.F.idl hc, idealNorm_congr X'.piEq]
    obtain ⟨-, -, hcen⟩ := hw₁
    rw [hIP K K' F₀.X X'.F.X F₀.π w₁ w₀ F₀.var F₀.idl (hL K K' F₀ l X') hcen h10]
  have hpiEq : ∀ R' ∈ F''.X, F''.π R' = pullToExtension F₀.X F₀.π R' := by
    intro R' hR'
    have hR2 : R' ∈ cube X'.F.X X'.F.π c₀ μ := hX ▸ hR'
    obtain ⟨hloc, R, hR, hdom, -⟩ := hO K' l X'.F c₀ hc K'' μ htr hadj R' hR2
    rw [hπ R' hR', pullToExtension_congr X'.piEq]
    exact hP K K' K'' F₀.X X'.F.X F₀.π R' F₀.var (fun R hR => (hL K K' F₀ l X' R hR).2) hloc ⟨R, hR, hdom⟩
  refine ⟨{ F := F''
            v := Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ
            indep := algebraicIndependent_snoc X'.v μ X'.indep htr
            gen := adjoin_range_snoc_eq_top X'.v μ X'.gen hadj
            deg0 := ?_
            degv := ?_
            piEq := ?_
            pEq := hp.trans X'.pEq
            cond := fun a t => X'.cond a (Fin.init t) ∧ a ^ c₀ ≤ t (Fin.last l) ∧ t (Fin.last l) ≤ 1
            tube := ?_
            vpos := ?_
            good := ?_
            exists_isOpenSubspace_normalizedBlowup := ?_ }, hX, rfl⟩
  · intro f
    have h := hdeg 0 _ (X'.deg0 f)
    rw [snoc_zero_zero, ← IsScalarTower.algebraMap_apply] at h
    exact h
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, ← snoc_zero_one]; exact hμdeg
    · rw [Fin.snoc_castSucc, ← snoc_single_zero]; exact hdeg _ _ (X'.degv j)
  · exact hpiEq
  · intro w'
    rw [htube w']
    constructor
    · rintro ⟨hR, w₁, h1, hw₁, hle, hle1⟩
      obtain ⟨-, w₀, h10, hw₀, hcond⟩ := (X'.tube w₁).1 hw₁
      refine ⟨hR, w₀, restrictsTo_trans h1 h10, hw₀, ?_, ?_, ?_⟩
      · have hinit : (Fin.init fun i => w'.v (Fin.snoc (α := fun _ => K'') (fun i => algebraMap K' K'' (X'.v i)) μ i)) =
            fun i => w₁.v (X'.v i) := by
          funext i; simp only [Fin.init, Fin.snoc_castSucc]; exact (h1.2 _).symm
        rw [hinit]; exact hcond
      · simp only [Fin.snoc_last]; rw [← key w₁ hw₁ w₀ h10]; exact hle
      · simpa using hle1
    · rintro ⟨hR, w₀, h0, hw₀, hcond, hle, hle1⟩
      have h1 := restrictsTo_restrict (K := K') w'
      have h10 : (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict w' : LocalSeminorm k K').RestrictsTo w₀ := restrictsTo_cancel_left h1 h0
      have hone : (1 : K'') ∈ pullToExtension X'.F.X X'.F.π w'.R := by
        have h1' : (1 : K'') ∈ pullToExtension F₀.X F₀.π w'.R := by
          refine Submodule.subset_span ⟨1, ⟨w₀.R, hw₀.1, ?_, hw₀.2.1⟩, map_one _⟩
          rw [h0.1]; exact ⟨le_rfl, subset_rfl⟩
        rwa [← hpiEq w'.R hR, hπ w'.R hR] at h1'
      have hw₁ : (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict w' : LocalSeminorm k K') ∈ X'.F.tube X'.F.X := by
        rw [X'.tube]
        refine ⟨hTr K' l X'.F c₀ hc K'' μ htr hadj w'.R (hX ▸ hR) hone,
          w₀, h10, hw₀, ?_⟩
        have hinit : (fun i => (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict w' : LocalSeminorm k K').v (X'.v i)) =
            Fin.init fun i => w'.v (Fin.snoc (α := fun _ => K'') (fun i => algebraMap K' K'' (X'.v i)) μ i) := by
          funext i; simp only [Fin.init, Fin.snoc_castSucc]; rfl
        rw [hinit]; exact hcond
      refine ⟨hR, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.restrict w', h1, hw₁, ?_, ?_⟩
      · rw [key _ hw₁ w₀ h10]; simpa using hle
      · simpa using hle1
  · intro a t ha hct i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact lt_of_lt_of_le (pow_pos ha c₀) hct.2.1
    · exact X'.vpos a (Fin.init t) ha hct.1 j
  · intro R'' hR''
    have hR2 : R'' ∈ cube X'.F.X X'.F.π c₀ μ := hX ▸ hR''
    obtain ⟨-, R, hR, hdom, -⟩ := hO K' l X'.F c₀ hc K'' μ htr hadj R'' hR2
    have hQ : X'.F.IsAdmissibleIdeal X'.F.X unitIdeal := by
      refine ⟨(hI.ops X'.F.idl X'.F.idl).2.2.2.2, (hI.ops_inv X'.F.idl X'.F.πinv X'.F.πinv).2.2.2.2, ?_⟩
      intro R₁ hR₁ f hf
      rw [hI.pull_self X'.F.var X'.F.idl hR₁] at hf
      have hfR : f ∈ R₁ := (hI.at_pt hXopen X'.F.idl hR₁).1 hf
      exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hfR⟩
    obtain ⟨hQ'', -, hgood⟩ := hq unitIdeal hQ
    have hRn : R ∈ normalizedBlowup X'.F.X unitIdeal := (hN.of_princ X'.F.var hQ.1 hR).2 (isPrincipalAt_unitIdeal R)
    have hR''n : R'' ∈ normalizedBlowup F''.X (pullToExtension X'.F.X unitIdeal) := by
      refine (hN.of_princ F''.var hQ''.1 hR'').2 ⟨1, ?_⟩
      refine spanIn_eq_spanIn_one_of_one_mem ⟨1, ⟨R, hR, hdom, R.one_mem⟩, map_one _⟩ ?_
      rintro _ ⟨f, ⟨R₁, -, hd₁, hf⟩, rfl⟩
      exact hd₁.1 hf
    have hg := hgood R hRn ((isLogRegular_congr (hI.pull_self X'.F.var X'.F.idl hR)).2 (X'.good R hR))
      ((isPrincipalAt_congr (hI.pull_self X'.F.var X'.F.idl hR)).2 (hprin R hR)) R'' hR''n hdom
    exact (isLogRegular_congr (hI.pull_self F''.var F''.idl hR'')).1 hg
  · obtain ⟨I, h1, h2, h3, h4⟩ := hB K K' K'' F₀ l X' c₀ μ F''.G hc htr hadj hprin₀ hprin hdeg hμdeg
    exact ⟨I, h1, h2, h3, by rw [hX]; exact h4⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeFrameOverBase
