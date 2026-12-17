import Desingularization.SemistableReduction.SncBlowups.IteratedExpansion
import Desingularization.SemistableReduction.PolydiscInvariance.GroupLawExpansion
import Desingularization.SemistableReduction.PolydiscInvariance.MultiplicativePresentation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.TorusCarriedAndCubeTorusProduct
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u

def cubeVarEquiv {na nb ja jb s : ℕ} {ι : Type} (hA : na = ja) (hB : nb = jb) (σ : Fin jb ≃ Fin ja ⊕ ι) (e : Fin s ≃ ι) :
    Fin na ⊕ Fin s ≃ Fin nb :=
  (Equiv.sumCongr (finCongr hA) e).trans (σ.symm.trans (finCongr hB.symm))

theorem prod_one_add_X_pow_reindex {K : Type u} [CommRing K] {na nb ja jb s : ℕ} {ι : Type} (hA : na = ja) (hB : nb = jb)
    (σ : Fin jb ≃ Fin ja ⊕ ι) (e : Fin s ≃ ι) (F : ℤ → ℕ) (l : Fin ja → ℤ) (m : ι → ℤ) :
    (∏ c : Fin nb, ((1 : MvPowerSeries (Fin nb) K) + X c) ^ F (Sum.elim l m (σ (Fin.cast hB c)))) =
      (∏ a : Fin na, ((1 : MvPowerSeries (Fin nb) K) + X (cubeVarEquiv hA hB σ e (Sum.inl a))) ^ F (l (Fin.cast hA a))) *
      ∏ b : Fin s, ((1 : MvPowerSeries (Fin nb) K) + X (cubeVarEquiv hA hB σ e (Sum.inr b))) ^ F (m (e b)) := by
  rw [← Fintype.prod_equiv (cubeVarEquiv hA hB σ e) (fun t => ((1 : MvPowerSeries (Fin nb) K) + X (cubeVarEquiv hA hB σ e t)) ^
    F (Sum.elim l m (σ (Fin.cast hB (cubeVarEquiv hA hB σ e t))))) _ (fun t => rfl), Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    simp [cubeVarEquiv]
  · refine Finset.prod_congr rfl fun b _ => ?_
    simp [cubeVarEquiv]

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem adjoin_homogeneous_union_range_eq_top {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (i : K →ₐ[k] K') {ι : Type} (v : ι → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    IntermediateField.adjoin k ((i '' ⋃ l, (G.pc l : Set K)) ∪ Set.range v) = ⊤ := by
  rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
  have hsum : ∀ a ∈ ⨆ l, G.pc l, i a ∈ IntermediateField.adjoin k ((i '' ⋃ l, (G.pc l : Set K)) ∪ Set.range v) := by
    intro a ha
    refine Submodule.iSup_induction _ (motive := fun a => i a ∈ IntermediateField.adjoin k
      ((i '' ⋃ l, (G.pc l : Set K)) ∪ Set.range v)) ha ?_ ?_ ?_
    · intro l x hx
      exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, Set.mem_iUnion.2 ⟨l, hx⟩, rfl⟩)
    · rw [map_zero]; exact zero_mem _
    · intro x y hx hy; rw [map_add]; exact add_mem hx hy
  rintro _ (⟨y, rfl⟩ | ⟨b, rfl⟩)
  · obtain ⟨a, ha, c, hc, -, rfl⟩ := G.frac y
    rw [map_div₀]
    exact div_mem (hsum a ha) (hsum c hc)
  · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, rfl⟩)

end
end Desingularization.SemistableReduction.SingularLocusIdeals.TorusCarriedAndCubeTorusProduct
