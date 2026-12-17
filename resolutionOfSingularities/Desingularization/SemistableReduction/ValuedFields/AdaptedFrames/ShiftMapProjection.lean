import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LowerOrderPart
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j) (B : EquivariantData U)

lemma coeff_zero_shiftMap (y : U.AA) : PowerSeries.coeff 0 (substitutionAlgebraHom U B y) = y :=
  Subtype.ext (by rw [coe_coeff_substMapRing, B.zero])

lemma shiftMap_apply_base : substitutionAlgebraHom U B B.b = PowerSeries.C B.b + PowerSeries.X := by
  apply map_injective_of_injective U.AA.subtype (fun _ _ h => Subtype.ext h)
  rw [map_substMapRing, B.b_mov, map_add, PowerSeries.map_C, PowerSeries.map_X]; rfl

lemma shiftMap_iterate (y : U.AA) (l m : ℕ) : PowerSeries.coeff l (substitutionAlgebraHom U B (PowerSeries.coeff m (substitutionAlgebraHom U B y))) =
    ((l + m).choose l : U.AA) * PowerSeries.coeff (l + m) (substitutionAlgebraHom U B y) := by
  apply Subtype.ext
  have e : PowerSeries.coeff m (substitutionAlgebraHom U B y) = ⟨PowerSeries.coeff m (B.ψ y), (B.mem y m).1⟩ :=
    Subtype.ext (coe_coeff_substMapRing U B y m)
  rw [coe_coeff_substMapRing, e, B.iter y l m, MulMemClass.coe_mul, coe_coeff_substMapRing]
  simp

lemma sub_projection (q : ℕ) (hq : 0 < q) (x : U.AA) : x - quotientProjection (substitutionAlgebraHom U B) B.b q x =
    -∑ n ∈ Finset.Ico 1 q, PowerSeries.coeff n (substitutionAlgebraHom U B x) * (-B.b) ^ n := by
  rw [quotientProjection, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq, coeff_zero_shiftMap]
  ring

lemma norm_projection_le (q : ℕ) (x : U.AA) (hx : ‖(x : P)‖ ≤ 1) :
    ‖((quotientProjection (substitutionAlgebraHom U B) B.b q x : U.AA) : P)‖ ≤ 1 := by
  rw [quotientProjection]
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun n _ => ?_
  rw [norm_mul, norm_pow, coe_coeff_substMapRing]
  have hb : ‖((-B.b : U.AA) : P)‖ ≤ 1 := by
    rw [show ((-B.b : U.AA) : P) = -(B.b : P) from rfl, norm_neg]; exact B.b_le
  exact mul_le_one₀ ((B.mem x n).2.trans hx) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) hb)

lemma projection_mem (N : ℕ) (x : U.AA) (n : ℕ) (hn0 : 0 < n) (hn : n < p ^ N) :
    PowerSeries.coeff n (B.ψ (quotientProjection (substitutionAlgebraHom U B) B.b (p ^ N) x)) = 0 := by
  rw [← coe_coeff_substMapRing, coeff_map_quotient p (substitutionAlgebraHom U B) B.b (shiftMap_apply_base U B) (shiftMap_iterate U B) N n hn0 hn x]
  rfl

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
