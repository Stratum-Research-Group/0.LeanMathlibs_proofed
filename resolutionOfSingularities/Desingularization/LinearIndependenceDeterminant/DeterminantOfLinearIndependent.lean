import Mathlib

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.NoDefectGalois

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.Nondegeneracy.exists_det_ne_zero_of_linearIndependent {ι X L : Type*} [Fintype ι] [DecidableEq ι] [Field L] (f : ι → X → L)
    (hf : LinearIndependent L f) : ∃ p : ι → X, (Matrix.of fun i j => f i (p j)).det ≠ 0 := by
  let ev : X → (ι → L) := fun x i => f i x
  have hspan : Submodule.span L (Set.range ev) = ⊤ := by
    by_contra h
    obtain ⟨φ, hφ0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have key : ∑ i, φ (Pi.single i 1) • f i = 0 := by
      funext x
      have h0 : φ (ev x) = 0 := hle (Submodule.subset_span ⟨x, rfl⟩)
      have h1 : ev x = ∑ i, f i x • (Pi.single i 1 : ι → L) := by
        ext j
        simp [ev, Pi.single_apply]
      rw [h1, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h0]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hc := Fintype.linearIndependent_iff.1 hf _ key
    apply hφ0
    apply LinearMap.pi_ext'
    intro i
    ext
    simp [hc i]
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent L (Set.range ev)
  let B : Module.Basis b L (ι → L) := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan, hspan])
  let e : ι ≃ b := (Pi.basisFun L ι).indexEquiv B
  have hp : ∀ j, ∃ x, ev x = (e j : ι → L) := fun j => hbS (e j).2
  choose p hp using hp
  refine ⟨p, ?_⟩
  have hcol : LinearIndependent L (Matrix.of fun i j => f i (p j)).col := by
    have h1 : (Matrix.of fun i j => f i (p j)).col = fun j => ((e j : b) : ι → L) := by
      funext j i
      rw [← hp j]
      rfl
    rw [h1]
    exact hbli.comp e e.injective
  have hu := (Matrix.linearIndependent_cols_iff_isUnit).1 hcol
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.NoDefectGalois
