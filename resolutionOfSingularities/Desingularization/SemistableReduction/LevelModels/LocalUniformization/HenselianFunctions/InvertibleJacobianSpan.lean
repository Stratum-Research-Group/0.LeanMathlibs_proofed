import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselRootSolutions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselApproximation
open MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace LocalHenselianPoints

theorem sub_mem_span_aeval_of_isUnit_det_jacobian {T : Type*} [CommRing T] (I : Ideal T) (hI : I ≤ Ideal.jacobson ⊥) {m : ℕ}
    (G : Fin m → MvPolynomial (Fin m) T) (y y₀ : Fin m → T) (hy : ∀ i, aeval y (G i) = 0)
    (hδ : ∀ i, y i - y₀ i ∈ I) (hdet : IsUnit (jacobian G y₀).det) :
    ∀ i, y i - y₀ i ∈ Ideal.span (Set.range fun i => aeval y₀ (G i)) := by
  classical
  set δ : Fin m → T := fun i => y i - y₀ i with hδdef
  set D : Ideal T := Ideal.span (Set.range δ)
  set J' : Ideal T := Ideal.span (Set.range fun i => aeval y₀ (G i))
  have hD : ∀ i, δ i ∈ D := fun i => Ideal.subset_span ⟨i, rfl⟩
  have hyδ : y₀ + δ = y := by funext i; simp [δ]
  set M := jacobian G y₀
  have hsq : ∀ i, M.mulVec δ i ∈ J' ⊔ D * D := by
    intro i
    have h := MultivariateHensel.aeval_add_sub_sub_sum_pderiv_mem_mul D y₀ δ hD (G i)
    rw [hyδ, hy i] at h
    have e : M.mulVec δ i = -(aeval y₀ (G i)) -
        (0 - aeval y₀ (G i) - ∑ j, aeval y₀ (pderiv j (G i)) * δ j) := by
      simp only [Matrix.mulVec, dotProduct, M, jacobian]
      ring
    rw [e]
    exact sub_mem (neg_mem (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)))
      (Ideal.mem_sup_right h)
  have hK : ∀ j, δ j ∈ J' ⊔ D * D := by
    intro j
    have e : δ = M⁻¹.mulVec (M.mulVec δ) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
    rw [e]
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (by simpa [Matrix.mulVec, dotProduct] using hsq i)
  have hDI : D ≤ I := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hδ i)
  have hle : D ≤ J' ⊔ I • D := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    have := hK j
    have h2 : D * D ≤ I • D := Ideal.mul_mono_left hDI
    exact (sup_le_sup_left h2 J') this
  have hfin : D.FG :=
    ⟨(Finset.univ.image δ), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  have := Submodule.le_of_le_smul_of_le_jacobson_bot hfin hI hle
  exact fun i => this (hD i)

end LocalHenselianPoints
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
