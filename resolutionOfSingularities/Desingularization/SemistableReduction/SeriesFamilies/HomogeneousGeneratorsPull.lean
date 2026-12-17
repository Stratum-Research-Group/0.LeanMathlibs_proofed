import Desingularization.SemistableReduction.SeriesFamilies.NormalizedAdjoinUnitDomination
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma isInvariant_of_isInvariant_of_hasMuWeight (hGrad : GradingProperties k) {j : ℕ} (G0 : Desingularization.LogRegularModels.TorusGrading k K' j) {i : K →ₐ[k] K'} {μ : K'} (G : Desingularization.LogRegularModels.TorusGrading k K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasMuWeight i μ (l 0) x})
    (hGhom : ∀ L (x : K'), x ∈ G0.pc L → ∃ e : ℤ, HasMuWeight i μ e x) {E : Subalgebra k K'} (hE : G0.IsInvariant E) :
    G.IsInvariant E := by
  intro x hx
  obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hE hx
  refine Submodule.sum_mem _ fun L _ => ?_
  obtain ⟨e, he⟩ := hGhom L (c L) (hc L).1
  exact Submodule.mem_iSup_of_mem (fun _ : Fin 1 => e) (Submodule.mem_inf.mpr ⟨mem_homogeneousComponent_of_hasMuWeight G hGpc e he, (hc L).2⟩)

lemma exists_homogeneous_generators_pull (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hGrad : GradingProperties k) {j : ℕ} {W : Desingularization.LogRegularModels.Model k K'} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    (G0 : Desingularization.LogRegularModels.TorusGrading k K' j) (hW0 : G0.IsCoveredByInvariantCharts W) {J : Desingularization.LogRegularModels.IdealSheaf k K'} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (hJ0 : G0.IsInvariantIdeal W J)
    (G : Desingularization.LogRegularModels.TorusGrading k K' 1) (hG0G : ∀ {E : Subalgebra k K'}, G0.IsInvariant E → G.IsInvariant E)
    (hHom : ∀ L (x : K'), x ∈ G0.pc L → IsHomogeneous G x)
    {D : Subalgebra k K'} (hD : Desingularization.LogRegularModels.IsAffineChart D) (hDG : G.IsInvariant D)
    (hover : ∀ P ∈ Desingularization.LogRegularModels.spec D, ∃ R₂ ∈ W, Desingularization.LogRegularModels.Dominates P R₂) :
    ∃ S : Set K', S.Finite ∧ S ⊆ D ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty ∧
      ∀ O : Subalgebra k K', IsLocalSubalgebra O → D ≤ O → Desingularization.LogRegularModels.pullback W J O = Desingularization.LogRegularModels.spanIn O S := by
  have hloc : ∀ P ∈ Desingularization.LogRegularModels.spec D, ∃ A' S', Desingularization.LogRegularModels.IsAffineChart A' ∧ G.IsInvariant A' ∧ P ∈ Desingularization.LogRegularModels.spec A' ∧ IsGeneratedOn A' (Desingularization.LogRegularModels.pullback W J) S' ∧
      (∀ f ∈ S', IsHomogeneous G f) ∧ ∃ f ∈ S', f ≠ 0 := by
    intro P hP
    obtain ⟨R₂, hR₂, hd₂⟩ := hover P hP
    obtain ⟨A₂, hA₂, hA₂i, hR₂A, hA₂W⟩ := hW0 R₂ hR₂
    obtain ⟨S₂, -, hgen, hS₂h, hS₂0, ⟨f, hf⟩⟩ := hI.inv_fin hJ hJ0 hA₂ hA₂i hA₂W
    have hA₂P : A₂ ≤ P := (le_of_mem_spec hR₂A).trans hd₂.1
    obtain ⟨h, hh, hhG, hhU, hA₂h⟩ := hGrad.spread hDG (hG0G hA₂i) hA₂.1 hP hA₂P
    obtain ⟨hch, hsp⟩ := hB.away_chart hD hh hhU.2.1
    have hinv : G.IsInvariant (away D h) := hGrad.adjoin hDG (by
      rintro x rfl
      obtain ⟨l, hl⟩ := hhG
      exact ⟨-l, G.inv _ _ hl⟩)
    refine ⟨away D h, S₂, hch, hinv, by rw [hsp]; exact ⟨hP, hhU⟩, ⟨hgen.1.trans hA₂h, ?_⟩,
      fun f hf => let ⟨L, hL⟩ := hS₂h f hf; hHom L f hL, f, hf, hS₂0 f hf⟩
    intro P' hP'
    have hP'l : IsLocalSubalgebra P' := (hB.spec_iff.mp hP').1
    obtain ⟨R₄, ⟨hR₄, hd₄⟩, -⟩ := hB.centre hP'l (hA₂h.trans (le_of_mem_spec hP'))
    rw [hI.pull_at hW (hA₂W hR₄) hP'l hd₄, hgen.2 R₄ hR₄]
    exact spanIn_spanIn_of_le hd₄.1
  have hIdl : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.spec D) (Desingularization.LogRegularModels.pullback W J) := hI.loc fun P hP =>
    let ⟨A', S', h1, _, h3, h4, _, h6⟩ := hloc P hP; ⟨A', S', h1, h3, h4, h6⟩
  have hInv : G.IsInvariantIdeal (Desingularization.LogRegularModels.spec D) (Desingularization.LogRegularModels.pullback W J) := hI.inv_loc fun P hP =>
    let ⟨A', S', h1, h2, h3, h4, h5, _⟩ := hloc P hP; ⟨A', S', h1, h2, h3, h4, h5⟩
  obtain ⟨S, hSf, hgen, hSh, hS0, hSne⟩ := hI.inv_fin hIdl hInv hD hDG subset_rfl
  refine ⟨S, hSf, hgen.1, hSh, hS0, hSne, fun O hO hDO => ?_⟩
  obtain ⟨P, ⟨hP, hdP⟩, -⟩ := hB.centre hO hDO
  obtain ⟨R₂, hR₂, hd₂⟩ := hover P hP
  have hPl : IsLocalSubalgebra P := (hB.spec_iff.mp hP).1
  have e1 := hI.pull_at (J := J) hW hR₂ hO (dominates_trans hdP hd₂)
  have e2 := hI.pull_at (J := J) hW hR₂ hPl hd₂
  rw [e1, ← spanIn_spanIn_of_le hdP.1, ← e2, hgen.2 P hP, spanIn_spanIn_of_le hdP.1]
end
end Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
