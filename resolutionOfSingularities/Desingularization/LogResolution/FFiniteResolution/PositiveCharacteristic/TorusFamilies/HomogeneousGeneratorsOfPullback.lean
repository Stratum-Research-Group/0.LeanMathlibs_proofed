import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GeneratedOnDomination
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma isInvariant_of_hasWeight_component (hGrad : GradedSubalgebraProperties k) {j : ℕ} (G0 : TorusGrading k K' j) {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading k K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x})
    (hGhom : ∀ L (x : K'), x ∈ G0.pc L → ∃ e : ℤ, HasWeight i μ e x) {E : Subalgebra k K'} (hE : G0.IsGradedSubalgebra E) :
    G.IsGradedSubalgebra E := by
  intro x hx
  obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hE hx
  refine Submodule.sum_mem _ fun L _ => ?_
  obtain ⟨e, he⟩ := hGhom L (c L) (hc L).1
  exact Submodule.mem_iSup_of_mem (fun _ : Fin 1 => e)
    (Submodule.mem_inf.mpr ⟨mem_component_of_hasWeight G hGpc e he, (hc L).2⟩)

lemma exists_finite_homogeneous_generators_pullback (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hGrad : GradedSubalgebraProperties k) {j : ℕ} {W : BirationalSpace k K'} (hW : IsNormalSeparatedVariety W)
    (G0 : TorusGrading k K' j) (hW0 : G0.IsCoveredByGradedCharts W) {J : IdealSheaf k K'} (hJ : IsCoherentIdeal W J) (hJ0 : G0.IsHomogeneousIdeal W J)
    (G : TorusGrading k K' 1) (hG0G : ∀ {E : Subalgebra k K'}, G0.IsGradedSubalgebra E → G.IsGradedSubalgebra E)
    (hHom : ∀ L (x : K'), x ∈ G0.pc L → IsHomogeneous G x)
    {D : Subalgebra k K'} (hD : GlobalPresentations.IsAffineChart D) (hDG : G.IsGradedSubalgebra D)
    (hover : ∀ P ∈ spec D, ∃ R₂ ∈ W, Dominates P R₂) :
    ∃ S : Set K', S.Finite ∧ S ⊆ D ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty ∧
      ∀ O : Subalgebra k K', IsLocalSubalgebra O → D ≤ O → pullback W J O = spanIn O S := by
  have hloc : ∀ P ∈ spec D, ∃ A' S', GlobalPresentations.IsAffineChart A' ∧ G.IsGradedSubalgebra A' ∧ P ∈ spec A' ∧ IsGeneratedOn A' (pullback W J) S' ∧
      (∀ f ∈ S', IsHomogeneous G f) ∧ ∃ f ∈ S', f ≠ 0 := by
    intro P hP
    obtain ⟨R₂, hR₂, hd₂⟩ := hover P hP
    obtain ⟨A₂, hA₂, hA₂i, hR₂A, hA₂W⟩ := hW0 R₂ hR₂
    obtain ⟨S₂, -, hgen, hS₂h, hS₂0, ⟨f, hf⟩⟩ := hI.inv_fin hJ hJ0 hA₂ hA₂i hA₂W
    have hA₂P : A₂ ≤ P := (le_of_mem_spec hR₂A).trans hd₂.1
    obtain ⟨h, hh, hhG, hhU, hA₂h⟩ := hGrad.spread hDG (hG0G hA₂i) hA₂.1 hP hA₂P
    obtain ⟨hch, hsp⟩ := hB.away_chart hD hh hhU.2.1
    have hinv : G.IsGradedSubalgebra (localizationAway D h) := hGrad.adjoin hDG (by
      rintro x rfl
      obtain ⟨l, hl⟩ := hhG
      exact ⟨-l, G.inv _ _ hl⟩)
    refine ⟨localizationAway D h, S₂, hch, hinv, by rw [hsp]; exact ⟨hP, hhU⟩, ⟨hgen.1.trans hA₂h, ?_⟩,
      fun f hf => let ⟨L, hL⟩ := hS₂h f hf; hHom L f hL, f, hf, hS₂0 f hf⟩
    intro P' hP'
    have hP'l : IsLocalSubalgebra P' := (hB.spec_iff.mp hP').1
    obtain ⟨R₄, ⟨hR₄, hd₄⟩, -⟩ := hB.centre hP'l (hA₂h.trans (le_of_mem_spec hP'))
    rw [hI.pull_at hW (hA₂W hR₄) hP'l hd₄, hgen.2 R₄ hR₄]
    exact spanIn_spanIn hd₄.1
  have hIdl : IsCoherentIdeal (spec D) (pullback W J) := hI.loc fun P hP =>
    let ⟨A', S', h1, _, h3, h4, _, h6⟩ := hloc P hP; ⟨A', S', h1, h3, h4, h6⟩
  have hInv : G.IsHomogeneousIdeal (spec D) (pullback W J) := hI.inv_loc fun P hP =>
    let ⟨A', S', h1, h2, h3, h4, h5, _⟩ := hloc P hP; ⟨A', S', h1, h2, h3, h4, h5⟩
  obtain ⟨S, hSf, hgen, hSh, hS0, hSne⟩ := hI.inv_fin hIdl hInv hD hDG subset_rfl
  refine ⟨S, hSf, hgen.1, hSh, hS0, hSne, fun O hO hDO => ?_⟩
  obtain ⟨P, ⟨hP, hdP⟩, -⟩ := hB.centre hO hDO
  obtain ⟨R₂, hR₂, hd₂⟩ := hover P hP
  have hPl : IsLocalSubalgebra P := (hB.spec_iff.mp hP).1
  have e1 := hI.pull_at (J := J) hW hR₂ hO (dominates_trans hdP hd₂)
  have e2 := hI.pull_at (J := J) hW hR₂ hPl hd₂
  rw [e1, ← spanIn_spanIn hdP.1, ← e2, hgen.2 P hP, spanIn_spanIn hdP.1]
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
