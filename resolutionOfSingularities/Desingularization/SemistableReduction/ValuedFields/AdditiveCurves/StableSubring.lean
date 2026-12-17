import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.EvaluationMapExtension
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def coeffSeries (A : Subalgebra k K) : Subring (MvPowerSeries Unit K) where
  carrier := {f | ∀ n, MvPowerSeries.coeff n f ∈ A}
  mul_mem' := by
    classical
    intro a b ha hb n
    rw [MvPowerSeries.coeff_mul]
    exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (ha _) (hb _)
  one_mem' := by
    classical
    intro n; rw [MvPowerSeries.coeff_one]; split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  add_mem' := by intro a b ha hb n; rw [map_add]; exact Subalgebra.add_mem _ (ha n) (hb n)
  zero_mem' := by intro n; rw [map_zero]; exact Subalgebra.zero_mem _
  neg_mem' := by intro a ha n; rw [map_neg]; exact Subalgebra.neg_mem _ (ha n)

lemma eval_mem_subring (A : Subalgebra k K) (P : Polynomial (MvPowerSeries Unit K))
    (hP : ∀ i, P.coeff i ∈ coeffSeries A) {x : MvPowerSeries Unit K} (hx : x ∈ coeffSeries A) :
    P.eval x ∈ coeffSeries A := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hP i) (Subring.pow_mem _ hx i)

def stableSubspace (θ : K →ₐ[k] PowerSeries K) (A : Subalgebra k K) : Subalgebra k K where
  carrier := {g | ∀ m, coeffMap θ m g ∈ A}
  mul_mem' := by
    intro a b ha hb m
    unfold coeffMap; rw [map_mul, PowerSeries.coeff_mul]
    exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (ha _) (hb _)
  add_mem' := by intro a b ha hb m; unfold coeffMap; rw [map_add, map_add]; exact Subalgebra.add_mem _ (ha m) (hb m)
  algebraMap_mem' := by
    intro c m
    unfold coeffMap
    rw [θ.commutes, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
    split_ifs
    · exact Subalgebra.algebraMap_mem _ c
    · exact Subalgebra.zero_mem _

lemma psi_mem_subring {θ : K →ₐ[k] PowerSeries K} {A : Subalgebra k K} {g : K}
    (hg : g ∈ stableSubspace θ A) : linearTerm θ g ∈ coeffSeries A := fun n => by rw [coeff_psi]; exact hg _

theorem stable_root (θ : K →ₐ[k] PowerSeries K) (hconst : ∀ g, coeffMap θ 0 g = g) (A : Subalgebra k K)
    (Q : Polynomial K) (y : K) (hQ : Q.eval y = 0) (hΔ : Q.derivative.eval y ≠ 0)
    (hΔA : (Q.derivative.eval y)⁻¹ ∈ A) (hyA : y ∈ A) (hc : ∀ i, Q.coeff i ∈ stableSubspace θ A) :
    y ∈ stableSubspace θ A := by
  classical
  set P := Q.map (linearTerm θ) with hP
  set f := linearTerm θ y with hfdef
  set Δ := Q.derivative.eval y with hΔdef
  have hf : P.eval f = 0 := by rw [hP, Polynomial.eval_map, Polynomial.eval₂_hom, hQ, map_zero]
  have hPc : ∀ i, P.coeff i ∈ coeffSeries A := fun i => by
    rw [hP, Polynomial.coeff_map]; exact psi_mem_subring (hc i)
  have hcomp : (MvPowerSeries.constantCoeff).comp (linearTerm θ) = RingHom.id K := by
    ext g
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_psi]; exact hconst g
  suffices H : ∀ d, ∀ n : Unit →₀ ℕ, n.degree = d → MvPowerSeries.coeff n f ∈ A by
    intro m
    have := H _ (Finsupp.single () m) rfl
    rwa [hfdef, coeff_psi, Finsupp.single_eq_same] at this
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro n hnd
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rw [Finsupp.degree_eq_zero_iff] at hnd
    subst hnd
    rw [hfdef, coeff_psi]; simpa [hconst] using hyA
  have htr : trace d f ∈ coeffSeries A := fun m => by
    rw [coeff_trunc]; split_ifs with h
    · exact ih _ h m rfl
    · exact Subalgebra.zero_mem _
  have h1 := coeff_eval_succ P (trace d f) (f - trace d f) hd (order_sub_trunc d f) n hnd
  have hcc : MvPowerSeries.constantCoeff (P.derivative.eval (trace d f)) = Δ := by
    rw [constantCoeff_eval, constantCoeff_trunc hd, hfdef, hP, Polynomial.derivative_map,
      Polynomial.map_map, ← RingHom.comp_apply, hcomp, Polynomial.map_id, RingHom.id_apply]
  rw [add_sub_cancel, hf, hcc, map_sub, coeff_trunc, if_neg (by omega), sub_zero, map_zero] at h1
  have h2 : MvPowerSeries.coeff n f = -(Δ⁻¹ * MvPowerSeries.coeff n (P.eval (trace d f))) := by
    have hΔc : Δ * MvPowerSeries.coeff n f = -MvPowerSeries.coeff n (P.eval (trace d f)) := by
      linear_combination (-1 : K) * h1
    calc MvPowerSeries.coeff n f = Δ⁻¹ * (Δ * MvPowerSeries.coeff n f) := by
          rw [← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
      _ = _ := by rw [hΔc]; ring
  rw [h2]
  exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ hΔA (eval_mem_subring A P hPc htr n))

theorem stable_inv (θ : K →ₐ[k] PowerSeries K) (hconst : ∀ g, coeffMap θ 0 g = g) (A : Subalgebra k K)
    {h : K} (hh : h ∈ stableSubspace θ A) (hi : h⁻¹ ∈ A) : h⁻¹ ∈ stableSubspace θ A := by
  classical
  by_cases h0 : h = 0
  · subst h0; simpa using Subalgebra.zero_mem (_root_.Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials.stableSubspace θ A)
  refine stable_root θ hconst A (Polynomial.C h * Polynomial.X - 1) h⁻¹ (by simp [h0]) (by simp [h0])
    (by simpa using hi) hi ?_
  intro i
  rcases i with _ | _ | i
  · simpa using Subalgebra.neg_mem _ (Subalgebra.one_mem (_root_.Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials.stableSubspace θ A))
  · simpa [Polynomial.coeff_one] using hh
  · have : (Polynomial.C h * Polynomial.X - 1).coeff (i + 2) = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]; simp
    rw [this]; exact Subalgebra.zero_mem _

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials
