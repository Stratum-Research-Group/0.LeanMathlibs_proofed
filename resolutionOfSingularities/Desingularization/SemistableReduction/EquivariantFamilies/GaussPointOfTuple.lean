import Desingularization.SemistableReduction.EquivariantFamilies.ShiftActionHenselization
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem isGaussPoint_of_isGaussTuple_one {M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ} {b : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) M.val b (fun _ => 1)) :
    Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint M.val (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) M).integer) b := by
  have hb := (norm_eq_and_norm_coeff_le_of_isGaussTuple hG).1
  refine ⟨fun i => by rw [hb]; simp, fun p d => ?_⟩
  have h1 := (norm_eq_and_norm_coeff_le_of_isGaussTuple hG).2 (p.map (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) M).integer.subtype) d
  rw [coeff_map, eval₂_map] at h1
  have hm : ‖∏ i, b i ^ d i‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, hb]; simp
  rw [hm, mul_one] at h1
  exact h1

theorem isGaussTuple_mul_of_norm_eq_one {K L : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hKL : K ≤ L) {u c : Desingularization.AbsorbingWords.RealHahnSeries κ} {ρ : ℝ≥0}
    (hc : c ∈ L) (hc1 : ‖c‖ = 1) (hu : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) L.val ![u] (fun _ => ρ)) :
    IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val ![u * c] (fun _ => ρ) := by
  classical
  have hun : ‖u‖ = ρ := (norm_eq_and_norm_coeff_le_of_isGaussTuple hu).1 0
  refine isGaussTuple_of_norm (fun i => by rw [Subsingleton.elim i 0]; simp [norm_mul, hc1, hun]) fun p d => ?_
  let p' : MvPolynomial (Fin 1) L := ∑ d' ∈ p.support,
    monomial d' (IntermediateField.inclusion hKL (p.coeff d') * (⟨c, hc⟩ : L) ^ (d' 0))
  have hcoeff : p'.coeff d = IntermediateField.inclusion hKL (p.coeff d) * (⟨c, hc⟩ : L) ^ (d 0) := by
    simp only [p', coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h]; simp
  have heval : eval₂ (L.val : L →+* Desingularization.AbsorbingWords.RealHahnSeries κ) ![u] p' = eval₂ (K.val : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) ![u * c] p := by
    simp only [p']
    rw [eval₂_sum, eval₂_eq_sum_support K.val]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_one,
      Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, map_mul, map_pow, RingHom.coe_coe, AlgHom.coe_toRingHom,
      IntermediateField.coe_val, IntermediateField.coe_inclusion]
    rw [mul_pow]; ring
  have h1 := (norm_eq_and_norm_coeff_le_of_isGaussTuple hu).2 p' d
  rw [heval, hcoeff] at h1
  have e1 : ‖L.val (IntermediateField.inclusion hKL (p.coeff d) * (⟨c, hc⟩ : L) ^ (d 0))‖ =
      ‖K.val (p.coeff d)‖ := by
    rw [map_mul, map_pow, norm_mul, norm_pow]
    simp only [IntermediateField.coe_val, IntermediateField.coe_inclusion]
    rw [hc1, one_pow, mul_one]
  have e2 : ‖∏ i, (![u * c] : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) i ^ d i‖ = ‖∏ i, (![u] : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) i ^ d i‖ := by
    rw [Fin.prod_univ_one, Fin.prod_univ_one, norm_pow, norm_pow]
    simp only [Matrix.cons_val_zero]
    rw [norm_mul, hc1, mul_one]
  rw [e1] at h1
  rwa [e2]

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
