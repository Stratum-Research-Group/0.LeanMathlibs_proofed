import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalizedBlowupEquivariance
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

lemma weightIdeal_eq_spanIn_hasWeight {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') (μ : K') (l : ℕ) (R : Subalgebra k K') :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.weightIdeal i μ l R = spanIn R {f | f ∈ R ∧ HasWeight i μ (l : ℤ) f} := by
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.weightIdeal
  congr 1
  ext f
  simp [HasWeight, zpow_natCast]

lemma isGradedSubalgebra_bot {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) :
    G.IsGradedSubalgebra (⊥ : Subalgebra k K) := by
  intro x hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c G.one
  · exact (⊥ : Subalgebra k K).algebraMap_mem c

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma isWeightInvariant_of_isGradedSubalgebra {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading k K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {E : Subalgebra k K'} (hE : G.IsGradedSubalgebra E) :
    IsWeightInvariant i μ E := by
  intro f hf
  have h := hE hf
  refine Submodule.iSup_induction _ (motive := fun x => x ∈ Submodule.span k {g | g ∈ E ∧ IsWeightHomogeneous i μ g})
    h ?_ (zero_mem _) (fun x y hx hy => add_mem hx hy)
  intro l x hx
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
  apply Submodule.subset_span
  refine ⟨h2, l 0, ?_⟩
  rw [← SetLike.mem_coe, hGpc l] at h1
  exact h1

lemma isInvariant_weight_of_isInvariant (hGrad : GradedSubalgebraProperties k) {j : ℕ} (G0 : TorusGrading k K' j) {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading k K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x})
    (hGhom : ∀ L (x : K'), x ∈ G0.pc L → ∃ e : ℤ, HasWeight i μ e x) {E : Subalgebra k K'} (hE : G0.IsGradedSubalgebra E) :
    G.IsGradedSubalgebra E := by
  intro x hx
  obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hE hx
  refine Submodule.sum_mem _ fun L _ => ?_
  obtain ⟨e, he⟩ := hGhom L (c L) (hc L).1
  have hmem : c L ∈ G.pc (fun _ => e) := by
    rw [← SetLike.mem_coe, hGpc]
    exact he
  exact Submodule.mem_iSup_of_mem (fun _ : Fin 1 => e) (Submodule.mem_inf.mpr ⟨hmem, (hc L).2⟩)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorificIdeals
