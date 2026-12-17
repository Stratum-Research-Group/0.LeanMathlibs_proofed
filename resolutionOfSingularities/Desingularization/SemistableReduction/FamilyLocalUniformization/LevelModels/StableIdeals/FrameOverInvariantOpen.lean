import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrataInductionConditions
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelLocalizedChain
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.FrameTransport
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.ChartPresentations.VerticalResolution.StabilityAndChainProperties
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

def FrameOverInvariantOpenRelativeUnit (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (V : Desingularization.LogRegularModels.Model kk B.K)
    (F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X),
    Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting B φ E → B.IsStableIdeal I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I → Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup B.space I) → B.F.G.IsCoveredByInvariantCharts V → V.Nonempty →
    F'.X = V → Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' I → F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ → Desingularization.SemistableReduction.LevelSubrings.RelativeLogSubmersiveAtVertical c' B.ϖ

def FrameOverInvariantOpenLocusData (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (V : Desingularization.LogRegularModels.Model kk B.K)
    (F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X),
    Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting B φ E → B.IsStableIdeal I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I → Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup B.space I) → B.F.G.IsCoveredByInvariantCharts V → V.Nonempty →
    F'.X = V → Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' I → ∀ (pp : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F') (hπ : F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ) (fx : Desingularization.SemistableReduction.LevelSubrings.FixesUniformizer c' B.ϖ) (uv : Desingularization.SemistableReduction.LevelSubrings.RelativeLogSubmersiveAtVertical c' B.ϖ),
      Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F' c' pp hπ fx uv) (Desingularization.LogRegularModels.pullback B.space φ) (fun l => Desingularization.LogRegularModels.pullback B.space (E l))

def FrameOverInvariantOpenStrataEq (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (V : Desingularization.LogRegularModels.Model kk B.K)
    (F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X),
    Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting B φ E → B.IsStableIdeal I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I → Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup B.space I) → B.F.G.IsCoveredByInvariantCharts V → V.Nonempty →
    F'.X = V → Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' I → ∀ (pp : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F') (hπ : F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ) (fx : Desingularization.SemistableReduction.LevelSubrings.FixesUniformizer c' B.ϖ) (uv : Desingularization.SemistableReduction.LevelSubrings.RelativeLogSubmersiveAtVertical c' B.ϖ),
      ∀ ξ r, Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F' c' pp hπ fx uv) (Desingularization.LogRegularModels.pullback B.space φ) ξ r ↔ ξ ∈ V ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r

theorem invariantOpenIsLevelFrame_of_frameOverInvariantOpen (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p]
    (hU : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FrameOverInvariantOpenRelativeUnit kk) (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FrameOverInvariantOpenLocusData kk) (hT : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FrameOverInvariantOpenStrataEq kk) : Desingularization.SemistableReduction.LevelSubrings.InvariantOpenIsLevelFrame kk := by
  intro B φ N E I V hG hI hIso hV hinvV hne
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hVar := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hIdealSheaf := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hModel := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties kk
  have hXv : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hN := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var hXv hI.1.1
  have hNv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I) := hN.1
  have hVv : Desingularization.LogRegularModels.IsNormalVariety V := hVar.openVar B.K V (Desingularization.LogRegularModels.normalizedBlowup B.space I) hNv hV hne
  have hMod : B.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup B.space I) := ⟨I, hI.1, rfl⟩
  have hQ : B.F.IsAdmissibleIdeal V (Desingularization.LogRegularModels.pullback B.F.X B.F.π) :=
    hModel.pullbackIdealQuasiCoherent B.K B.j B.F (Desingularization.LogRegularModels.normalizedBlowup B.space I) V B.F.π hMod hV (hModel.self B.F).2
  have hval : ∀ R ∈ V, Desingularization.LogRegularModels.pullback B.F.X B.F.π R = Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ R := by
    intro R hR
    rw [B.hπ]
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hV.1 hR
    exact Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates B.F.X B.ϖ R ⟨R₀, hR₀, hd⟩
  have hreg : ∀ R ∈ V, (1 : B.K) ∈ Desingularization.LogRegularModels.pullback B.F.X B.F.π R → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback B.F.X B.F.π) R := by
    intro R hR h1
    have h2 := ((hModel.var hMod).2.2.2.2.2 R).1 ⟨hV.1 hR, h1⟩
    unfold Desingularization.LogRegularModels.IsLogRegular
    rw [hIdealSheaf.pull_self hXv B.F.idl h2.1]
    exact B.F.reg R h2.1 h2.2
  let F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j := ⟨V, B.F.G, Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ, hVv, hinvV,
    fun A hA hsub => by
      obtain ⟨S, h1, h2, h3, h4⟩ := hQ.1 A hA hsub
      exact ⟨S, h1, h2, h3, fun R hR => by rw [← hval R (hsub hR)]; exact h4 R hR⟩,
    fun A hA hi hsub => by
      obtain ⟨S, h1, h2, h4⟩ := hQ.2.1 A hA hi hsub
      exact ⟨S, h1, h2, fun R hR => by rw [← hval R (hsub hR)]; exact h4 R hR⟩,
    fun R hR h1 => by
      have h := hreg R hR (by rw [hval R hR]; exact h1)
      unfold Desingularization.LogRegularModels.IsLogRegular at h ⊢
      rw [hval R hR] at h
      exact h⟩
  obtain ⟨c'', htor, hsame⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.chainLiftsToBlowupOpen kk p 0 hE) B.c (hModel.self B.F).1
    (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hVar hXv) B.F.inv I V hI hV
  have hπ : ∀ R ∈ V, Desingularization.LogRegularModels.pullback F'.X F'.π R = Desingularization.LogRegularModels.pullback B.F.X B.F.π R := fun R hR =>
    (hIdealSheaf.pull_self hVv F'.idl hR).trans (hval R hR).symm
  let c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X := Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.transportChain c'' rfl hπ
  have hloc : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' I := ⟨hI, hV, rfl, fun R hR => (hval R hR).symm, hsame⟩
  have fx : Desingularization.SemistableReduction.LevelSubrings.FixesUniformizer c' B.ϖ := by
    refine ⟨?_, ?_⟩
    · have key : ∀ q : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk B.K, q = B.c.tor → q.τ B.ϖ = MvPowerSeries.C B.ϖ := by
        rintro q rfl
        exact B.fixes_uniformizer.1
      exact key c''.tor htor
    · intro m' hm' i
      obtain ⟨m, hm, hAt⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_of_forall₂_of_mem_right hsame hm'
      have htop : (⊤ : Subalgebra kk B.K) ∈ Desingularization.LogRegularModels.spec (m'.A i) := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk).top (m'.chart i).1.2.1
      have hmem : m'.p i ∈ m'.presAt ⊤ := ⟨i, rfl, ⊤, htop, le_rfl, subset_rfl⟩
      rw [hAt ⊤ ((m'.chart i).2.1 htop)] at hmem
      obtain ⟨i₀, hi₀, -⟩ := hmem
      have key : ∀ q : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk B.K, q = m.p i₀ → q.τ B.ϖ = MvPowerSeries.C B.ϖ := by
        rintro q rfl
        exact B.fixes_uniformizer.2 m hm i₀
      exact key _ hi₀
  have pp : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F' := fun R _ => ⟨B.ϖ, rfl⟩
  have uv : Desingularization.SemistableReduction.LevelSubrings.RelativeLogSubmersiveAtVertical c' B.ϖ := hU B φ N E I V F' c' hG hI hIso hV hinvV hne rfl hloc rfl
  have hstr := hT B φ N E I V F' c' hG hI hIso hV hinvV hne rfl hloc pp rfl fx uv
  have hLF := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.localizedFrameCompatibility kk p 0 hE B I F' c' hloc
  have hst : ∀ J, B.IsStableIdeal J → (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F' c' pp rfl fx uv).IsStableIdeal (Desingularization.LogRegularModels.pullback B.space J) := fun J hJ =>
    ((hLF.2.2.2.2.1 J hJ.1).2.1 hJ)
  exact ⟨F', c', pp, rfl, fx, uv, rfl, hloc, hS B φ N E I V F' c' hG hI hIso hV hinvV hne rfl hloc pp rfl fx uv, hstr, hst⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
