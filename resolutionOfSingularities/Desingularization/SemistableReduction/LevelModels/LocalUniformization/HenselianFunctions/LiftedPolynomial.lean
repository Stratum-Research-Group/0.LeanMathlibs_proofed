import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SimpleRootPolynomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace LiftedCoordinateAction
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem norm_le_one_of_mem_axisRing (A : FormalFlow L) {y : Ω} (hy : y ∈ A.Sg) : ‖y‖ ≤ 1 := by
  obtain ⟨B, hB, hS⟩ := A.Sg_aff
  have h' : y ∈ (A.Sg : Set Ω) := hy
  rw [hS] at h'
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := h'
  have hg1 : ‖g‖₊ ≤ 1 := hB.2.1 g hg
  have hh1 : ‖h‖₊ = 1 := h1
  rw [norm_div]
  have : ‖h‖ = 1 := by
    have := congrArg (fun r : ℝ≥0 => (r : ℝ)) hh1
    simpa using this
  rw [this, div_one]
  exact_mod_cast hg1

def axisSubalgebra (A : FormalFlow L) : Subalgebra (groundValuationRing k (normValuation Ω)) L := A.Sg.comap (L.val.restrictScalars (groundValuationRing k (normValuation Ω)))

theorem aeval_coord_mem_axisSubalgebra (A : FormalFlow L) (p : MvPolynomial (Fin A.D) (groundValuationRing k (normValuation Ω))) : MvPolynomial.aeval A.tt p ∈ axisSubalgebra A := by
  have h : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range A.tt) ≤ axisSubalgebra A := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact A.tt_mem i)
  apply h
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

theorem eval_mem_axisSubalgebra (A : FormalFlow L) (q : Polynomial L) (hq : ∀ n, q.coeff n ∈ axisSubalgebra A) {y : L} (hy : y ∈ axisSubalgebra A) :
    q.eval y ∈ axisSubalgebra A := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun n _ => mul_mem (hq n) (pow_mem hy n)

theorem derivative_coeff_mem_axisSubalgebra (A : FormalFlow L) (q : Polynomial L) (hq : ∀ n, q.coeff n ∈ axisSubalgebra A) (n : ℕ) :
    (Polynomial.derivative q).coeff n ∈ axisSubalgebra A := by
  rw [Polynomial.coeff_derivative]
  exact mul_mem (hq _) (add_mem (natCast_mem _ n) (one_mem _))

variable {A : FormalFlow L} {z' : L}

theorem coeff_toPowerSeries_coord_mul_pow_mem_integer (H : RadiusHypotheses A z') (i : Fin A.D) (e : ℕ) :
    PowerSeries.coeff e (A.τ (A.tt i)) * z' ^ e ∈ (restrictValuation (normValuation Ω) L).integer := by
  apply mem_integer_of_norm_le_one
  rw [MulMemClass.coe_mul, norm_mul, SubmonoidClass.coe_pow, norm_pow]
  exact (norm_coeff_mul_norm_pow_le H (A.tt i) e).trans (norm_le_one_of_mem_axisRing A (A.tt_mem i))

noncomputable def coordDegreeBound (A : FormalFlow L) (i : Fin A.D) : ℕ := (A.poly i).choose

theorem coeff_toPowerSeries_coord_eq_zero_of_lt (A : FormalFlow L) (i : Fin A.D) (e : ℕ) (he : coordDegreeBound A i < e) :
    PowerSeries.coeff e (A.τ (A.tt i)) = 0 :=
  Subtype.ext ((A.poly i).choose_spec e he)

noncomputable def liftedCoordinate (H : RadiusHypotheses A z') (i : Fin A.D) : MvPolynomial (Fin 1) (restrictValuation (normValuation Ω) L).integer :=
  ∑ e ∈ Finset.range (coordDegreeBound A i + 1), MvPolynomial.C (⟨_, coeff_toPowerSeries_coord_mul_pow_mem_integer H i e⟩ : (restrictValuation (normValuation Ω) L).integer) * MvPolynomial.X 0 ^ e

variable [CompleteSpace Ω]

theorem evalPoint_liftedCoordinate (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1)
    (i : Fin A.D) : evalPoint (restrictPoint P (restrictValuation (normValuation Ω) L).integer) s (liftedCoordinate H i) = axisAction H P s (A.tt i) := by
  rw [axisAction_eq_extendAlgHom H hP hs, extendAlgHom_eq_seriesSum_of_memSubalgebra H P hP _ _ (A.tt_mem i)]
  unfold seriesSum
  rw [tsum_eq_sum (s := Finset.range (coordDegreeBound A i + 1)) (fun e he => by
    rw [Finset.mem_range, not_lt] at he
    rw [seriesTerm, coeff_toPowerSeries_coord_eq_zero_of_lt A i e (by omega), map_zero, zero_mul])]
  simp only [liftedCoordinate, RingHom.map_finsetSum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [evalPoint, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, restrictPoint,
    RingHom.coe_comp, Function.comp_apply, Subring.coe_subtype, seriesTerm]
  change P (PowerSeries.coeff e (A.τ (A.tt i)) * z' ^ e) * s 0 ^ e = _
  rw [map_mul, map_pow, mul_pow, mul_assoc]

noncomputable def toValuationInteger : groundValuationRing k (normValuation Ω) →+* (restrictValuation (normValuation Ω) L).integer :=
  ((algebraMap k L).comp (groundValuationRing k (normValuation Ω)).subtype).codRestrict (restrictValuation (normValuation Ω) L).integer (fun c => mem_integer_of_norm_le_one (by
    have h : ‖algebraMap k Ω (c : k)‖₊ ≤ 1 := c.2
    show ‖((algebraMap k L (c : k) : L) : Ω)‖ ≤ 1
    rw [IntermediateField.coe_algebraMap_apply]; exact_mod_cast h))

noncomputable def liftedPolynomial (H : RadiusHypotheses A z') (n₀ : ℕ)
    (p : ℕ → MvPolynomial (Fin A.D) (groundValuationRing k (normValuation Ω))) : Polynomial (MvPolynomial (Fin 1) (restrictValuation (normValuation Ω) L).integer) :=
  ∑ n ∈ Finset.range (n₀ + 1),
    Polynomial.monomial n (MvPolynomial.eval₂ (MvPolynomial.C.comp toValuationInteger) (liftedCoordinate H) (p n))

theorem liftedPolynomial_map_evalPoint (H : RadiusHypotheses A z') (G : Polynomial L)
    (p : ℕ → MvPolynomial (Fin A.D) (groundValuationRing k (normValuation Ω))) (hp : ∀ n, G.coeff n = MvPolynomial.aeval A.tt (p n))
    {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1) :
    (liftedPolynomial H G.natDegree p).map (evalPoint (restrictPoint P (restrictValuation (normValuation Ω) L).integer) s) = G.map (axisAction H P s).toRingHom := by
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_map, liftedPolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rw [MvPolynomial.eval₂_comp_left, hp n]
    have hc : (evalPoint (restrictPoint P (restrictValuation (normValuation Ω) L).integer) s).comp (MvPolynomial.C.comp toValuationInteger) = algebraMap (groundValuationRing k (normValuation Ω)) Ω := by
      ext c
      simp only [RingHom.coe_comp, Function.comp_apply, evalPoint, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, restrictPoint,
        Subring.coe_subtype, toValuationInteger]
      change P (algebraMap k L (c : k)) = algebraMap k Ω (c : k)
      exact P.commutes _
    have hT : ⇑(evalPoint (restrictPoint P (restrictValuation (normValuation Ω) L).integer) s) ∘ liftedCoordinate H = fun i => axisAction H P s (A.tt i) :=
      funext (evalPoint_liftedCoordinate H hP hs)
    rw [hc, hT]
    exact (MvPolynomial.comp_aeval_apply (f := A.tt) ((axisAction H P s).restrictScalars (groundValuationRing k (normValuation Ω))) (p n)).symm
  · have : G.coeff n = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Finset.mem_range, not_lt] at hn
      omega
    rw [map_zero, this, map_zero]

end LiftedCoordinateAction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
