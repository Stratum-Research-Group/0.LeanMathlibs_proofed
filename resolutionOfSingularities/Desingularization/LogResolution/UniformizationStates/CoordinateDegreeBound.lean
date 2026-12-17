import Desingularization.LogResolution.UniformizationStates.IntegralCoordinateDegreeBound
import Desingularization.LogResolution.UniformizationStates.CommonDenominatorDegreeBound
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields.CommonDenominators Desingularization.NonarchimedeanAnalysis.Homogenization

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

theorem coordinateDegreeBoundOfIntegral {p : ℕ} [Fact p.Prime] : CoordinateDegreeBoundOfIntegral.{u} p := by
  unfold CoordinateDegreeBoundOfIntegral
  intro κ _ _ j u hsp hind e f L _ _ b hinj hli hspan
  let F := FractionRing (MvPolynomial (Fin e) κ)
  let _ : Algebra F L := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin e) κ) F L :=
    IsScalarTower.of_algebraMap_eq (fun r => (IsFractionRing.lift_algebraMap hinj r).symm)
  have hliF : LinearIndependent F b :=
    (LinearIndependent.iff_fractionRing (MvPolynomial (Fin e) κ) F).1 hli
  have hsp' : ⊤ ≤ Submodule.span F (Set.range b) := by
    intro x _
    obtain ⟨d, c, hd, hx⟩ := hspan x
    have hd' : algebraMap (MvPolynomial (Fin e) κ) F d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ F)).2 hd
    have hx' : x = ∑ i, ((algebraMap (MvPolynomial (Fin e) κ) F d)⁻¹ *
        algebraMap (MvPolynomial (Fin e) κ) F (c i)) • b i := by
      simp_rw [← smul_smul, ← Finset.smul_sum, algebraMap_smul, ← hx, ← algebraMap_smul F d x,
        smul_smul, inv_mul_cancel₀ hd', one_smul]
    rw [hx']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bb := Module.Basis.mk hliF hsp'
  have hbb : ∀ i, bb i = b i := fun i => Module.Basis.mk_apply hliF hsp' i
  cases e with
  | zero =>
    obtain ⟨Δ, hΔ0, hΔ⟩ := exists_common_denominator_repr_of_isIntegral (e := 0) u hsp hind bb
    refine ⟨Δ, 0, hΔ0, fun m x g hg hx _ => ?_⟩
    obtain ⟨c, hc⟩ := hΔ x ⟨g, hg, hx⟩
    refine ⟨c, fun i => by rw [totalDegree_fin_zero]; omega, ?_⟩
    have := smul_eq_sum_smul_basis_of_repr bb Δ x c hc
    simpa only [hbb] using this
  | succ e =>
    obtain ⟨Δ, C, hΔ0, h⟩ := exists_common_denominator_repr_totalDegree_le (e := e) u hsp hind bb
    refine ⟨Δ, C, hΔ0, fun m x g hg hx hdeg => ?_⟩
    obtain ⟨c, hcd, hc⟩ := h m x g hg hx hdeg
    have := smul_eq_sum_smul_basis_of_repr bb Δ x c hc
    exact ⟨c, hcd, by simpa only [hbb] using this⟩

end Desingularization.LogResolution.AlgClosedValuedFields
