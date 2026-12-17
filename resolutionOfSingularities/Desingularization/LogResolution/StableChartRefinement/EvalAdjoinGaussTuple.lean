import Desingularization.HenselianFunctions.DualNumberEvaluation
import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleCenterRing
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {F : IntermediateField k Ω} {N : ℕ}

theorem nnnorm_coeff_mul_prod_le_nnnorm_eval₂ {x : Fin N → Ω} {r : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation Ω) F.val x r) (p : MvPolynomial (Fin N) F)
    (d : Fin N →₀ ℕ) : ‖((p.coeff d : F) : Ω)‖₊ * ∏ i, ‖x i‖₊ ^ d i ≤ ‖eval₂ (algebraMap F Ω) x p‖₊ := by
  have hbound := hG.2 p d
  have hnorm : ∀ i, ‖x i‖₊ = r i := fun i => hG.1 i
  simp only [hnorm]
  exact hbound

theorem eq_zero_of_eval₂_eq_zero_of_isGaussTuple {x : Fin N → Ω} {r : Fin N → ℝ≥0} (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) F.val x r)
    (p : MvPolynomial (Fin N) F) (hp : eval₂ (algebraMap F Ω) x p = 0) : p = 0 := by
  ext d
  have hbound := nnnorm_coeff_mul_prod_le_nnnorm_eval₂ hG p d
  rw [hp, nnnorm_zero] at hbound
  have hnorm : ∀ i, ‖x i‖₊ = r i := fun i => hG.1 i
  simp only [hnorm] at hbound
  have hprod : 0 < ∏ i, r i ^ d i := Finset.prod_pos fun i _ => pow_pos (hr i) _
  have hzero : ‖((p.coeff d : F) : Ω)‖₊ = 0 := by
    by_contra hne
    exact absurd hbound (not_le.2 (mul_pos (pos_iff_ne_zero.2 hne) hprod))
  simpa using nnnorm_eq_zero.1 hzero

noncomputable def evalAdjoin (x : Fin N → Ω) : MvPolynomial (Fin N) F →+* adjoinTuple F x :=
  eval₂Hom (inclusion (le_sup_left : F ≤ adjoinTuple F x)).toRingHom fun i =>
    ⟨x i, (le_sup_right : adjoin k _ ≤ adjoinTuple F x) (subset_adjoin k _ ⟨i, rfl⟩)⟩

theorem coe_evalAdjoin (x : Fin N → Ω) (p : MvPolynomial (Fin N) F) :
    ((evalAdjoin x p : adjoinTuple F x) : Ω) = eval₂ (algebraMap F Ω) x p := by
  have hcomp := comp_eval₂Hom (inclusion (le_sup_left : F ≤ adjoinTuple F x)).toRingHom
    (fun i => (⟨x i, (le_sup_right : adjoin k _ ≤ adjoinTuple F x) (subset_adjoin k _ ⟨i, rfl⟩)⟩ : adjoinTuple F x))
    ((adjoinTuple F x).val : adjoinTuple F x →+* Ω)
  exact congrArg (fun φ : MvPolynomial (Fin N) F →+* Ω => φ p) hcomp

end Desingularization.LogResolution.PushedBall.DerivationExtension
