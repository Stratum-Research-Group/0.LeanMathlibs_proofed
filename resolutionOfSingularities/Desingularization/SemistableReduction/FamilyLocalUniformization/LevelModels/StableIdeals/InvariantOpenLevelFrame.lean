import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.FrameOverInvariantOpen
import Desingularization.SemistableReduction.SeriesFamilies.TorusPresentationUniqueness
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
universe u

theorem one_mem_of_one_mem_spanIn_of_dominates {k K : Type u} [Field k] [Field K] [Algebra k K] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {ξ R₀ : Subalgebra k K}
    (hξ : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra ξ) (hd : Desingularization.LogRegularModels.Dominates ξ R₀) {S : Set K} (hSR : S ⊆ R₀) (hsp : Desingularization.LogRegularModels.spanIn R₀ S = S) (h1 : (1 : K) ∈ Desingularization.LogRegularModels.spanIn ξ S) :
    (1 : K) ∈ S := by
  by_contra hn
  have hS : S ⊆ Desingularization.LogRegularModels.nonUnits R₀ := by
    intro f hf
    refine ⟨hSR hf, fun hu => hn ?_⟩
    rw [← hsp]
    have h2 : ((⟨f⁻¹, hu.2.2⟩ : R₀) • f) ∈ Submodule.span R₀ S := Submodule.smul_mem _ _ (Submodule.subset_span hf)
    have h3 : ((⟨f⁻¹, hu.2.2⟩ : R₀) • f) = (1 : K) := by
      rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hu.2.1
    rw [h3] at h2; exact h2
  have h4 := Desingularization.SemistableReduction.SingularLocusIdeals.JacobianFailureLocusIsStable.spanIn_subset_nonUnits hB hξ (hS.trans hd.2) h1
  exact h4.2 ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩

theorem one_mem_pullback_iff (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p]
    (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) {N : ℕ} (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (V : Desingularization.LogRegularModels.Model kk B.K)
    (hG : Desingularization.SemistableReduction.LevelSubrings.SemistableUnitLocusSetting B φ E) (hI : B.IsStableIdeal I) (hIso : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I) (hV : Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup B.space I)) (ξ : Subalgebra kk B.K)
    (hξ : ξ ∈ V) : (1 : B.K) ∈ Desingularization.LogRegularModels.pullback B.space φ ξ ↔ ξ ∈ B.space ∧ (1 : B.K) ∈ φ ξ := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hVar := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hIdls := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hXv : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hNv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var hXv hI.1.1).1
  have hφ : Desingularization.LogRegularModels.IsCoherentIdeal B.space φ := hG.set.1.phi.1.1
  constructor
  · intro h1
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hV.1 hξ
    have hξl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra ξ := Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.isLocalSubalgebra_of_mem_variety hB hNv (hV.1 hξ)
    rw [hIdls.pull_at (J := φ) hXv hR₀ hξl hd] at h1
    have hat := hIdls.at_pt (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hVar hXv) hφ hR₀
    have h2 : (1 : B.K) ∈ φ R₀ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_of_one_mem_spanIn_of_dominates hB hξl hd hat.1 hat.2.1 h1
    have hR₀N := hIso R₀ hR₀ h2
    have he : ξ = R₀ := hVar.dom_eq hNv (hV.1 hξ) hR₀N hξl ⟨le_rfl, subset_rfl⟩ hd
    subst he
    exact ⟨hR₀, h2⟩
  · rintro ⟨hξX, h1⟩
    exact Submodule.subset_span ⟨ξ, hξX, ⟨le_rfl, subset_rfl⟩, h1⟩

theorem frameOverInvariantOpenStrataEq (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FrameOverInvariantOpenStrataEq kk := by
  intro B φ N E I V F' c' hG hI hIso hV hinvV hne hX hloc pp hπ fx uv ξ r
  have e : ∀ ξ, F'.π ξ = B.F.π ξ := fun ξ => by rw [hπ, B.hπ]
  have hC : (∃ C : Desingularization.LogRegularModels.LogCoordinates ξ (F'.π ξ), Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C ∧ C.c = 0 ∧ C.r = r) ↔
      (∃ C : Desingularization.LogRegularModels.LogCoordinates ξ (B.F.π ξ), Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C ∧ C.c = 0 ∧ C.r = r) := by rw [e]
  constructor
  · rintro ⟨hξV, h1p, hc⟩
    have hξV' : ξ ∈ V := hX ▸ hξV
    obtain ⟨hξX, h1⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_pullback_iff p kk B φ E I V hG hI hIso hV ξ hξV').1 h1p
    exact ⟨hξV', hξX, h1, hC.1 hc⟩
  · rintro ⟨hξV, hξX, h1, hc⟩
    exact ⟨(by show ξ ∈ F'.X; rw [hX]; exact hξV), (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_pullback_iff p kk B φ E I V hG hI hIso hV ξ hξV).2 ⟨hξX, h1⟩, hC.2 hc⟩

theorem frameOverInvariantOpenRelativeUnit (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FrameOverInvariantOpenRelativeUnit kk := by
  intro B φ N E I V F' c' hG hI hIso hV hinvV hne hX hloc hπ
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hVar := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hIdls := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hXv : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hNv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var hXv hI.1.1).1
  have htor : c'.tor = B.c.tor := Desingularization.SemistableReduction.BallFamilies.TorusPresentationLift.eq_of_isTorusPresentation c'.isTor (by rw [hloc.G_eq]; exact B.c.isTor)
  intro m' hm' R hR hϖ q hq hqU
  have hRV : R ∈ V := hX ▸ hR
  have hRN := hV.1 hRV
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hRN
  have hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.isLocalSubalgebra_of_mem_variety hB hNv (hV.1 hRV)
  obtain ⟨m, hm, hAt⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_of_forall₂_of_mem_right hloc.lifts hm'
  have hq' : q ∈ m.presAt R := by rw [← hAt R hR]; exact hq
  obtain ⟨i, rfl, S, hS, hdS⟩ := hq'
  have hSX : S ∈ B.space := (m.chart i).2.1 hS
  have hSR₀ : S = R₀ := hVar.dom_eq hXv hSX hR₀ hRl hdS hd
  subst hSR₀
  have hTS : (m.p i).T ∈ S := (hB.spec_iff.1 hS).2.1 (m.chart i).2.2.1.1
  have hU0 : Desingularization.LogRegularModels.IsUnitIn S (m.p i).T := by
    by_contra hn; exact (hdS.2 ⟨hTS, hn⟩).2 hqU
  have hϖS : B.ϖ ∈ S := by
    apply (hIdls.at_pt (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hVar hXv) B.F.idl hSX).1
    rw [B.hπ]; exact Submodule.subset_span rfl
  have hϖN : B.ϖ ∈ Desingularization.LogRegularModels.nonUnits S := ⟨hϖS, fun hu => hϖ.2 ⟨hdS.1 hu.1, hu.2.1, hdS.1 hu.2.2⟩⟩
  have h1 := hG.rad S hSX hϖN m hm (m.p i) ⟨i, rfl, S, hS, le_rfl, subset_rfl⟩ hU0
  have hSN := hIso S hSX h1
  have hRS : R = S := hVar.dom_eq hNv (hV.1 hRV) hSN hRl ⟨le_rfl, subset_rfl⟩ hdS
  subst hRS
  have hu := B.unitV m hm R hSX hϖ (m.p i) ⟨i, rfl, R, hS, le_rfl, subset_rfl⟩ hqU
  have hpe : Desingularization.LogRegularModels.pullback F'.X F'.π R = Desingularization.LogRegularModels.pullback B.F.X B.F.π R := (hIdls.pull_self F'.var F'.idl hR).trans (hloc.π_eq R hR)
  unfold Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive at hu ⊢
  rw [hpe, htor]; exact hu

theorem spanIn_spanIn_of_le {k K : Type u} [Field k] [Field K] [Algebra k K] {R₀ R : Subalgebra k K} (hle : R₀ ≤ R) (S : Set K) :
    Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R₀ S) = Desingularization.LogRegularModels.spanIn R S := by
  unfold Desingularization.LogRegularModels.spanIn
  apply congrArg (fun M : Submodule R K => (M : Set K))
  apply le_antisymm
  · refine Submodule.span_le.2 (fun x hx => ?_)
    refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span R S) (fun y hy => Submodule.subset_span hy)
      (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun a x _ hx => ?_) hx
    have h : (a • x : K) = ((⟨a, hle a.2⟩ : R) • x) := rfl
    rw [h]; exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono Submodule.subset_span

theorem frameOverInvariantOpenLocusData (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FrameOverInvariantOpenLocusData kk := by
  intro B φ N E I V F' c' hG hI hIso hV hinvV hne hX hloc pp hπ fx uv
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hVar := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hIdls := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hXv : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hNv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space I) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var hXv hI.1.1).1
  have hLF := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.localizedFrameCompatibility kk p 0 hE B I F' c' hloc
  have hst : ∀ J, B.IsStableIdeal J → (Desingularization.SemistableReduction.LevelSubrings.sameUniformizerFrame B F' c' pp hπ fx uv).IsStableIdeal (Desingularization.LogRegularModels.pullback B.space J) := fun J hJ =>
    ((hLF.2.2.2.2.1 J hJ.1).2.1 hJ)
  have e : ∀ ξ, F'.π ξ = B.F.π ξ := fun ξ => by rw [hπ, B.hπ]
  have key := fun R (hR : R ∈ V) => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_pullback_iff p kk B φ E I V hG hI hIso hV R hR
  refine ⟨⟨⟨hst φ hG.set.1.phi, fun l => hst (E l) (hG.set.1.st l), ?_⟩, ?_⟩, ?_, ?_⟩
  · intro R hR h1
    obtain ⟨hRX, h1'⟩ := (key R (hX ▸ hR)).1 h1
    obtain ⟨C, α, hs, hE1, hE2⟩ := hG.set.1.loc R hRX h1'
    show ∃ (C : Desingularization.LogRegularModels.LogCoordinates R (F'.π R)) (α : Fin C.r ↪ Fin N), Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C ∧
      (∀ i, Desingularization.LogRegularModels.pullback B.space (E (α i)) R = Desingularization.LogRegularModels.spanIn R {(C.e i : B.K)}) ∧ ∀ l, l ∉ Set.range α → (1 : B.K) ∈ Desingularization.LogRegularModels.pullback B.space (E l) R
    rw [e R]
    refine ⟨C, α, hs, fun i => ?_, fun l hl => ?_⟩
    · rw [hIdls.pull_self hXv (hG.set.1.st _).1.1 hRX]; exact hE1 i
    · rw [hIdls.pull_self hXv (hG.set.1.st _).1.1 hRX]; exact hE2 l hl
  · intro R hR
    have hRV : R ∈ V := hX ▸ hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hV.1 hRV
    have hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.isLocalSubalgebra_of_mem_variety hB hNv (hV.1 hRV)
    obtain ⟨⟨g, hg⟩, hEl⟩ := hG.set.2 R₀ hR₀
    refine ⟨⟨g, ?_⟩, fun l => ?_⟩
    · rw [hIdls.pull_at (J := φ) hXv hR₀ hRl hd, hg, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanIn_spanIn_of_le hd.1]
    · obtain ⟨g', hg'⟩ := hEl l
      refine ⟨g', ?_⟩
      show Desingularization.LogRegularModels.pullback B.space (E l) R = _
      rw [hIdls.pull_at (J := E l) hXv hR₀ hRl hd, hg', Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spanIn_spanIn_of_le hd.1]
  · intro R hR h1
    obtain ⟨hRX, h1'⟩ := (key R (hX ▸ hR)).1 h1
    exact hG.ss R hRX h1'
  · intro R hR hϖ m' hm' q hq hqU
    have htor : c'.tor = B.c.tor := Desingularization.SemistableReduction.BallFamilies.TorusPresentationLift.eq_of_isTorusPresentation c'.isTor (by rw [hloc.G_eq]; exact B.c.isTor)
    have hRV : R ∈ V := hX ▸ hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hV.1 hRV
    have hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.isLocalSubalgebra_of_mem_variety hB hNv (hV.1 hRV)
    obtain ⟨m, hm, hAt⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_of_forall₂_of_mem_right hloc.lifts hm'
    have hq' : q ∈ m.presAt R := by rw [← hAt R hR]; exact hq
    obtain ⟨i, rfl, S, hS, hdS⟩ := hq'
    have hSX : S ∈ B.space := (m.chart i).2.1 hS
    have hSR₀ : S = R₀ := hVar.dom_eq hXv hSX hR₀ hRl hdS hd
    subst hSR₀
    have hTS : (m.p i).T ∈ S := (hB.spec_iff.1 hS).2.1 (m.chart i).2.2.1.1
    have hU0 : Desingularization.LogRegularModels.IsUnitIn S (m.p i).T := by
      by_contra hn; exact (hdS.2 ⟨hTS, hn⟩).2 hqU
    have hϖS : B.ϖ ∈ S := by
      apply (hIdls.at_pt (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self hVar hXv) B.F.idl hSX).1
      rw [B.hπ]; exact Submodule.subset_span rfl
    have hϖN : B.ϖ ∈ Desingularization.LogRegularModels.nonUnits S := ⟨hϖS, fun hu => hϖ.2 ⟨hdS.1 hu.1, hu.2.1, hdS.1 hu.2.2⟩⟩
    have h1 := hG.rad S hSX hϖN m hm (m.p i) ⟨i, rfl, S, hS, le_rfl, subset_rfl⟩ hU0
    have hSN := hIso S hSX h1
    have hRS : R = S := hVar.dom_eq hNv (hV.1 hRV) hSN hRl ⟨le_rfl, subset_rfl⟩ hdS
    subst hRS
    exact (key R hRV).2 ⟨hSX, h1⟩

theorem invariantOpenIsLevelFrame (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.LevelSubrings.InvariantOpenIsLevelFrame kk :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.invariantOpenIsLevelFrame_of_frameOverInvariantOpen p kk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.frameOverInvariantOpenRelativeUnit p kk) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.frameOverInvariantOpenLocusData p kk) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.frameOverInvariantOpenStrataEq p kk)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
