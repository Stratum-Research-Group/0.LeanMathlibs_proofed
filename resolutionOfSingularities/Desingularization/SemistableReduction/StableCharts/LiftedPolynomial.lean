import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.StableCharts.SeparableRootPolynomial
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace HenselianPresentation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem norm_le_one_of_mem_localSubalgebra (A : FormalFlow L) {y : Ω} (hy : y ∈ A.Sg) : ‖y‖ ≤ 1 := by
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

def axisRing (A : FormalFlow L) : Subalgebra k L := A.Sg.comap L.val

theorem aeval_coord_mem_axisRing (A : FormalFlow L) (p : MvPolynomial (Fin A.D) k) : MvPolynomial.aeval A.tt p ∈ axisRing A := by
  have h : Algebra.adjoin k (Set.range A.tt) ≤ axisRing A := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact A.tt_mem i)
  apply h
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

theorem eval_mem_axisRing (A : FormalFlow L) (q : Polynomial L) (hq : ∀ n, q.coeff n ∈ axisRing A) {y : L} (hy : y ∈ axisRing A) :
    q.eval y ∈ axisRing A := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun n _ => mul_mem (hq n) (pow_mem hy n)

theorem coeff_derivative_mem_axisRing (A : FormalFlow L) (q : Polynomial L) (hq : ∀ n, q.coeff n ∈ axisRing A) (n : ℕ) :
    (Polynomial.derivative q).coeff n ∈ axisRing A := by
  rw [Polynomial.coeff_derivative]
  exact mul_mem (hq _) (by
    have : ((n : L) + 1) = algebraMap k L ((n : k) + 1) := by simp
    rw [this]
    exact Subalgebra.algebraMap_mem _ _)

variable {A : FormalFlow L} {z' : L}

theorem coeff_toPowerSeries_coord_mul_pow_mem_integer (H : RadiusHypotheses A z') (i : Fin A.D) (e : ℕ) :
    PowerSeries.coeff e (A.τ (A.tt i)) * z' ^ e ∈ (Desingularization.restrict (normValuation Ω) L).integer := by
  apply mem_integer_of_norm_le_one
  rw [MulMemClass.coe_mul, norm_mul, SubmonoidClass.coe_pow, norm_pow]
  exact (norm_coeff_mul_pow_le H (A.tt i) e).trans (norm_le_one_of_mem_localSubalgebra A (A.tt_mem i))

noncomputable def coordinateDegreeBound (A : FormalFlow L) (i : Fin A.D) : ℕ := (A.poly i).choose

theorem coeff_toPowerSeries_coord_eq_zero_of_lt (A : FormalFlow L) (i : Fin A.D) (e : ℕ) (he : coordinateDegreeBound A i < e) :
    PowerSeries.coeff e (A.τ (A.tt i)) = 0 :=
  Subtype.ext ((A.poly i).choose_spec e he)

noncomputable def liftedCoordinate (H : RadiusHypotheses A z') (i : Fin A.D) : MvPolynomial (Fin 1) (Desingularization.restrict (normValuation Ω) L).integer :=
  ∑ e ∈ Finset.range (coordinateDegreeBound A i + 1), MvPolynomial.C (⟨_, coeff_toPowerSeries_coord_mul_pow_mem_integer H i e⟩ : (Desingularization.restrict (normValuation Ω) L).integer) * MvPolynomial.X 0 ^ e

variable [CompleteSpace Ω]

theorem evalPoint_liftedCoordinate (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : IsOverValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1)
    (i : Fin A.D) : Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s (liftedCoordinate H i) = pointAction H P s (A.tt i) := by
  rw [pointAction_eq_seriesAlgHom H hP hs, seriesAlgHom_eq_termSeries H P hP _ _ (A.tt_mem i)]
  unfold termSeries
  rw [tsum_eq_sum (s := Finset.range (coordinateDegreeBound A i + 1)) (fun e he => by
    rw [Finset.mem_range, not_lt] at he
    rw [seriesTerm, coeff_toPowerSeries_coord_eq_zero_of_lt A i e (by omega), map_zero, zero_mul])]
  simp only [liftedCoordinate, RingHom.map_finsetSum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Desingularization.HenselianFunctions.evalPoint, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, restrictPoint,
    RingHom.coe_comp, Function.comp_apply, Subring.coe_subtype, seriesTerm]
  change P (PowerSeries.coeff e (A.τ (A.tt i)) * z' ^ e) * s 0 ^ e = _
  rw [map_mul, map_pow, mul_pow, mul_assoc]

noncomputable def baseToInteger (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) : k →+* (Desingularization.restrict (normValuation Ω) L).integer :=
  (algebraMap k L).codRestrict (Desingularization.restrict (normValuation Ω) L).integer (fun c => mem_integer_of_norm_le_one (by rw [IntermediateField.coe_algebraMap_apply]; exact hk c))

noncomputable def liftedPolynomial (H : RadiusHypotheses A z') (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) (n₀ : ℕ)
    (p : ℕ → MvPolynomial (Fin A.D) k) : Polynomial (MvPolynomial (Fin 1) (Desingularization.restrict (normValuation Ω) L).integer) :=
  ∑ n ∈ Finset.range (n₀ + 1),
    Polynomial.monomial n (MvPolynomial.eval₂ (MvPolynomial.C.comp (baseToInteger hk)) (liftedCoordinate H) (p n))

theorem liftedPolynomial_map_evalPoint (H : RadiusHypotheses A z') (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) (G : Polynomial L)
    (p : ℕ → MvPolynomial (Fin A.D) k) (hp : ∀ n, G.coeff n = MvPolynomial.aeval A.tt (p n))
    {P : L →ₐ[k] Ω} (hP : IsOverValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1) :
    (liftedPolynomial H hk G.natDegree p).map (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s) = G.map (pointAction H P s).toRingHom := by
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_map, liftedPolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rw [MvPolynomial.eval₂_comp_left, hp n]
    have hc : (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s).comp (MvPolynomial.C.comp (baseToInteger hk)) = algebraMap k Ω := by
      ext c
      simp only [RingHom.coe_comp, Function.comp_apply, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, restrictPoint,
        Subring.coe_subtype, baseToInteger]
      change P (algebraMap k L c) = algebraMap k Ω c
      exact P.commutes c
    have hT : ⇑(Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s) ∘ liftedCoordinate H = fun i => pointAction H P s (A.tt i) :=
      funext (evalPoint_liftedCoordinate H hP hs)
    rw [hc, hT]
    exact (MvPolynomial.comp_aeval_apply (f := A.tt) (pointAction H P s) (p n)).symm
  · have : G.coeff n = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Finset.mem_range, not_lt] at hn
      omega
    rw [map_zero, this, map_zero]

end HenselianPresentation
end Desingularization.SemistableReduction.FormalFlows
