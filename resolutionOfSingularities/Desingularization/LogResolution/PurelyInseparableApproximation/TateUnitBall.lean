import Desingularization.LogResolution.PurelyInseparableApproximation.MinpolyTateFractionField
open scoped NNReal Topology
open Filter Polynomial

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateFractionField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

noncomputable def tateUnitBallInClosure (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) : Subring Pc where
  carrier := {x | ((x : Pc) : H) ∈ tateAlgebra P w ∧ ‖((x : Pc) : H)‖ ≤ 1}
  zero_mem' := ⟨(tateAlgebra P w).zero_mem, by simp⟩
  one_mem' := ⟨(tateAlgebra P w).one_mem, by simp⟩
  add_mem' := fun ha hb => ⟨by push_cast; exact (tateAlgebra P w).add_mem ha.1 hb.1, by
    push_cast; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  neg_mem' := fun ha => ⟨by push_cast; exact (tateAlgebra P w).neg_mem ha.1, by
    push_cast; rw [norm_neg]; exact ha.2⟩
  mul_mem' := fun ha hb => ⟨by push_cast; exact (tateAlgebra P w).mul_mem ha.1 hb.1, by
    push_cast; rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩

noncomputable abbrev algebraTateUnitBall (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) : Algebra (tateUnitBallInClosure P w Pc) H :=
  ((algebraMap Pc H).comp (tateUnitBallInClosure P w Pc).subtype).toAlgebra

lemma isScalarTower_tateUnitBallInClosure (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) :
    @IsScalarTower (tateUnitBallInClosure P w Pc) Pc H _ _ (algebraTateUnitBall P w Pc).toSMul := by
  letI := algebraTateUnitBall P w Pc
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

lemma norm_le_one_of_monic_root {Pc : Subfield H} (p : (tateUnitBallInClosure P w Pc)[X]) (hp : p.Monic) {x : H}
    (hx : @aeval (tateUnitBallInClosure P w Pc) H _ _ (algebraTateUnitBall P w Pc) x p = 0) : ‖x‖ ≤ 1 := by
  letI := algebraTateUnitBall P w Pc
  by_contra hlt
  push Not at hlt
  set D := p.natDegree
  have hD : D ≠ 0 := by
    intro h0
    have h1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp h0
    rw [h1, map_one] at hx
    exact one_ne_zero hx
  have e := congrArg (aeval x) hp.as_sum
  rw [hx, map_add, map_pow, aeval_X, map_sum] at e
  have hS : ‖∑ i ∈ Finset.range D, aeval x (C (p.coeff i) * X ^ i)‖ ≤ ‖x‖ ^ (D - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, norm_mul, norm_pow]
    have hc : ‖algebraMap (tateUnitBallInClosure P w Pc) H (p.coeff i)‖ ≤ 1 := (p.coeff i).2.2
    rw [Finset.mem_range] at hi
    calc ‖algebraMap (tateUnitBallInClosure P w Pc) H (p.coeff i)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (D - 1) :=
          mul_le_mul hc (pow_le_pow_right₀ hlt.le (by omega)) (by positivity) zero_le_one
      _ = ‖x‖ ^ (D - 1) := one_mul _
  have h1 : ‖x ^ D‖ = ‖∑ i ∈ Finset.range D, aeval x (C (p.coeff i) * X ^ i)‖ := by
    rw [← norm_neg, eq_neg_of_add_eq_zero_left e.symm, neg_neg]
  rw [norm_pow] at h1
  have h2 : ‖x‖ ^ (D - 1) < ‖x‖ ^ D := pow_lt_pow_right₀ hlt (by omega)
  linarith

lemma exists_mul_pow_mem_tateAlgebra_of_monic_root {Pc : Subfield H} {x : H} (hxF : x ∈ tateFractionField P w) (p : (tateUnitBallInClosure P w Pc)[X])
    (hp : p.Monic) (hx : @aeval (tateUnitBallInClosure P w Pc) H _ _ (algebraTateUnitBall P w Pc) x p = 0) :
    ∃ c ∈ tateAlgebra P w, c ≠ 0 ∧ ∀ N : ℕ, c * x ^ N ∈ tateAlgebra P w := by
  letI := algebraTateUnitBall P w Pc
  obtain ⟨a, ha, d, hd, rfl⟩ := Subfield.mem_closure_iff.1 hxF
  rw [Subring.closure_eq] at ha hd
  by_cases hd0 : d = 0
  · refine ⟨1, (tateAlgebra P w).one_mem, one_ne_zero, fun N => ?_⟩
    rw [hd0, div_zero, one_mul]
    rcases N with _ | N
    · rw [pow_zero]; exact (tateAlgebra P w).one_mem
    · rw [zero_pow (Nat.succ_ne_zero _)]; exact (tateAlgebra P w).zero_mem
  set D := p.natDegree
  have hp1 : p ≠ 1 := by
    rintro rfl
    rw [map_one] at hx
    exact one_ne_zero hx
  refine ⟨d ^ D, (tateAlgebra P w).pow_mem hd _, pow_ne_zero _ hd0, fun N => ?_⟩
  set q := (X ^ N : (tateUnitBallInClosure P w Pc)[X]) %ₘ p
  have hq : aeval (a / d) q = (a / d) ^ N := by
    rw [aeval_modByMonic_eq_self_of_root hx, map_pow, aeval_X]
  have hqdeg : q.natDegree < D := natDegree_modByMonic_lt _ hp hp1
  rw [← hq, aeval_eq_sum_range, Finset.mul_sum]
  refine (tateAlgebra P w).sum_mem fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hjD : j ≤ D := by omega
  have e : d ^ D * (q.coeff j • (a / d) ^ j) =
      algebraMap (tateUnitBallInClosure P w Pc) H (q.coeff j) * (d ^ (D - j) * a ^ j) := by
    rw [Algebra.smul_def]
    have hsplit : d ^ D = d ^ (D - j) * d ^ j := by rw [← pow_add, Nat.sub_add_cancel hjD]
    rw [hsplit, div_pow]
    field_simp
  rw [e]
  exact (tateAlgebra P w).mul_mem (q.coeff j).2.1
    ((tateAlgebra P w).mul_mem ((tateAlgebra P w).pow_mem hd _) ((tateAlgebra P w).pow_mem ha _))

end Desingularization.LogResolution.DeckTransformations.TateFractionField
