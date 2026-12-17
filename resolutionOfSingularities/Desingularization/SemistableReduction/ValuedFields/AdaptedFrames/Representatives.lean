import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TrivialExtension
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.GeometricConvergence
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PolynomialSubmodule
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TruncationEstimate
open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}

def Representative (Y : ChartDatum p η t j hj κ) (Q : Y.S.M →+* P) (G : series (n - j) P) (x : P) : Prop :=
  ∃ (r : ℕ) (c : Fin r → P) (h : Fin r → Y.S.M), G = ∑ s, c s • Y.Hj.ex (h s) ∧
    x = ∑ s, c s * Q (h s)

variable {Y : ChartDatum p η t j hj κ} {Q : Y.S.M →+* P}

lemma rep_C (a : P) : Representative Y Q (C a) a :=
  ⟨1, fun _ => a, fun _ => 1, by simp [smul_eq_C_mul], by simp⟩

lemma Representative.add {G G' : series (n - j) P} {x x' : P} (h1 : Representative Y Q G x) (h2 : Representative Y Q G' x') :
    Representative Y Q (G + G') (x + x') := by
  obtain ⟨r, c, h, rfl, rfl⟩ := h1
  obtain ⟨r', c', h', rfl, rfl⟩ := h2
  exact ⟨r + r', Fin.append c c', Fin.append h h', by simp [Fin.sum_univ_add],
    by simp [Fin.sum_univ_add]⟩

lemma sum_of_isFreeAction {X : Type*} [AddCommMonoid X] {r r' : ℕ} (F : Fin r → Fin r' → X) :
    ∑ i : Fin (r * r'), F (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 =
      ∑ s, ∑ s', F s s' := by
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun q => F q.1 q.2), Fintype.sum_prod_type]

lemma Representative.mul {G G' : series (n - j) P} {x x' : P} (h1 : Representative Y Q G x) (h2 : Representative Y Q G' x') :
    Representative Y Q (G * G') (x * x') := by
  obtain ⟨r, c, h, rfl, rfl⟩ := h1
  obtain ⟨r', c', h', rfl, rfl⟩ := h2
  refine ⟨r * r', fun i => c (finProdFinEquiv.symm i).1 * c' (finProdFinEquiv.symm i).2,
    fun i => h (finProdFinEquiv.symm i).1 * h' (finProdFinEquiv.symm i).2, ?_, ?_⟩
  · rw [sum_of_isFreeAction (fun s s' => (c s * c' s') • Y.Hj.ex (h s * h' s')), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [map_mul, smul_mul_smul_comm]
  · rw [sum_of_isFreeAction (fun s s' => (c s * c' s') * Q (h s * h' s')), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [map_mul]; ring

lemma Representative.neg {G : series (n - j) P} {x : P} (h1 : Representative Y Q G x) : Representative Y Q (-G) (-x) := by
  have := (rep_C (Y := Y) (Q := Q) (-1)).mul h1
  simpa using this

lemma Representative.sub {G G' : series (n - j) P} {x x' : P} (h1 : Representative Y Q G x) (h2 : Representative Y Q G' x') :
    Representative Y Q (G - G') (x - x') := by
  simpa [sub_eq_add_neg] using h1.add h2.neg

lemma rep_exists (h : Y.S.M) : Representative Y Q (Y.Hj.ex h) (Q h) :=
  ⟨1, fun _ => 1, fun _ => h, by simp, by simp⟩

lemma rep_finsupp (c : Y.S.M →₀ P) :
    Representative Y Q (c.sum fun i a => a • Y.Hj.ex i) (c.sum fun i a => a * Q i) := by
  classical
  let e := c.support.equivFin
  refine ⟨c.support.card, fun s => c (e.symm s), fun s => e.symm s, ?_, ?_⟩
  · rw [Finsupp.sum, ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp e.symm (fun i : c.support => c i • Y.Hj.ex i)).symm
  · rw [Finsupp.sum, ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp e.symm (fun i : c.support => c i * Q i)).symm

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}

theorem hull_point (Y : ChartDatum p η t j hj κ) (Q : Y.S.M →+* P)
    (hQ : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → Y.S.M),
      ‖∑ s, c s * Q (h s)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • Y.Hj.ex (h s))) :
    ∃ z : Fin (n - j) → P, (∀ l, ‖z l‖ ≤ 1) ∧ ∀ h, Q h = evalAt z (Y.Hj.ex h) := by
  have := completeSpace_of_inverseLimit Y
  have hb : ∀ G x, Representative Y Q G x → ‖x‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm G := by
    rintro G x ⟨r, c, h, rfl, rfl⟩; exact hQ r c h
  have hX : ∀ l, ∃ x, Representative Y Q (X l) x := by
    intro l
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (Y.Hj.coord l)
    exact ⟨_, hc ▸ rep_finsupp c⟩
  choose z hz using hX
  have hz1 : ∀ l, ‖z l‖ ≤ 1 := fun l => (hb _ _ (hz l)).trans (supNorm_X l).le
  have hpoly : ∀ q : MvPolynomial (Fin (n - j)) P,
      Representative Y Q (q : series (n - j) P) (MvPolynomial.eval z q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simpa using rep_C a
    | add p q hp hq => simpa using hp.add hq
    | mul_X p l hp => simpa using hp.mul (hz l)
  refine ⟨z, hz1, fun h => ?_⟩
  by_contra hne
  have hd : 0 < ‖Q h - evalAt z (Y.Hj.ex h)‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set ε := ‖Q h - evalAt z (Y.Hj.ex h)‖ / 2 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨q, hq⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton.exists_truncation (Y.Hj.ex h) (Y.Hj.restr h) hε
  have hdiff : ∀ I, ‖coeff I (Y.Hj.ex h - (q : series (n - j) P))‖ ≤ ε := fun I => by
    rw [map_sub, MvPolynomial.coeff_coe]; exact (hq I).2.le
  have hsup : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (Y.Hj.ex h - (q : series (n - j) P)) ≤ ε := supNorm_le hε.le hdiff
  have r1 : ‖Q h - MvPolynomial.eval z q‖ ≤ ε := (hb _ _ ((rep_exists h).sub (hpoly q))).trans hsup
  have r2 : ‖evalAt z (Y.Hj.ex h) - MvPolynomial.eval z q‖ ≤ ε := by
    rw [← Desingularization.SemistableReduction.RegularModels.AnalyticFrame.WeierstrassAffine.eval_coe, ← Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_sub hz1 (Y.Hj.restr h)
      (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.WeierstrassAffine.isRestricted_coe q)]
    exact Desingularization.SemistableReduction.RegularModels.AnalyticFrame.WeierstrassAffine.norm_eval_le hz1 hε.le hdiff
  have : ‖Q h - evalAt z (Y.Hj.ex h)‖ ≤ ε := by
    have e : Q h - evalAt z (Y.Hj.ex h) = (Q h - MvPolynomial.eval z q) -
        (evalAt z (Y.Hj.ex h) - MvPolynomial.eval z q) := by ring
    rw [e]
    have := IsUltrametricDist.norm_add_le_max (Q h - MvPolynomial.eval z q)
      (-(evalAt z (Y.Hj.ex h) - MvPolynomial.eval z q))
    rw [norm_neg, ← sub_eq_add_neg] at this
    exact this.trans (max_le r1 r2)
  linarith

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation
