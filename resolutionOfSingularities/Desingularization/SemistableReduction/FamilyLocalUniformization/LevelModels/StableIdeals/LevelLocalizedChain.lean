import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus
import Desingularization.SemistableReduction.LevelModels.StableIdeals.SeparatingBlowup
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.FrameTransport
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.ChartPresentations.VerticalResolution.StabilityAndChainProperties
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

theorem exists_of_forall₂_of_mem_right {α β : Type*} {r : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ r l₁ l₂) {b : β}
    (hb : b ∈ l₂) : ∃ a ∈ l₁, r a b := by
  induction h with
  | nil => cases hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem existsLevelLocalizedChain_of_isAlgClosed (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelLocalizedChain kk := by
  intro B I hI
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hVar := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hIdls := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hModel := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupModelProperties kk
  have hXv : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hN := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var hXv hI.1.1
  have hNv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I) := hN.1
  have hinv : B.F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup B.space I) := hN.2.2.2 B.F.G B.F.inv hI.1.2.1
  have hop : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.LogRegularModels.normalizedBlowup B.space I) := Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hVar hNv
  have hMod : B.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup B.space I) := ⟨I, hI.1, rfl⟩
  have hQ : B.F.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.LogRegularModels.pullback B.F.X B.F.π) :=
    hModel.pullbackIdealQuasiCoherent B.K B.j B.F (Desingularization.LogRegularModels.normalizedBlowup B.space I) (Desingularization.LogRegularModels.normalizedBlowup B.space I) B.F.π hMod hop (hModel.self B.F).2
  have hval : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I, Desingularization.LogRegularModels.pullback B.F.X B.F.π R = Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ R := by
    intro R hR
    rw [B.hπ]
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
    exact Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates B.F.X B.ϖ R ⟨R₀, hR₀, hd⟩
  have hreg : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I, (1 : B.K) ∈ Desingularization.LogRegularModels.pullback B.F.X B.F.π R → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback B.F.X B.F.π) R := by
    intro R hR h1
    have h2 := ((hModel.var hMod).2.2.2.2.2 R).1 ⟨hR, h1⟩
    unfold Desingularization.LogRegularModels.IsLogRegular
    rw [hIdls.pull_self hXv B.F.idl h2.1]
    exact B.F.reg R h2.1 h2.2
  let F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j := ⟨Desingularization.LogRegularModels.normalizedBlowup B.space I, B.F.G, Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ, hNv, hinv,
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
    (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hVar hXv) B.F.inv I (Desingularization.LogRegularModels.normalizedBlowup B.space I) hI hop
  have hπ : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I, Desingularization.LogRegularModels.pullback F'.X F'.π R = Desingularization.LogRegularModels.pullback B.F.X B.F.π R := fun R hR =>
    (hIdls.pull_self hNv F'.idl hR).trans (hval R hR).symm
  refine ⟨F', Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.transportChain c'' rfl hπ, fun R _ => ⟨B.ϖ, rfl⟩, rfl, ⟨?_, ?_⟩, rfl,
    ⟨hI, hop, rfl, fun R hR => (hval R hR).symm, hsame⟩⟩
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

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
