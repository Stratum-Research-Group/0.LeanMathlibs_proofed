import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SplitPolynomials
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.WeightedTruncation
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ApproximatingSequence
open Polynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation.RootInRadius

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma hasSum_eval_line (g : MvPowerSeries (Option (Fin j)) P) (hg : IsBounded g) {b : P} (hb : ‖b‖ < 1) :
    HasSum (fun e : ℕ => MvPowerSeries.coeff (Finsupp.single none e) g * b ^ e)
      (evalAt (fun o : Option (Fin j) => Option.elim o b fun _ => 0) g) := by
  classical
  let _ : LinearOrder (Option (Fin j)) := inferInstanceAs (LinearOrder (WithBot (Fin j)))
  set w : Option (Fin j) → P := fun o => Option.elim o b fun _ => 0 with hw
  have hw1 : ∀ o, ‖w o‖ < 1 := fun o => by cases o <;> simp [hw, hb]
  have hs := (summable_eval hw1 hg).hasSum
  have hinj : Function.Injective (fun e : ℕ => (Finsupp.single none e : Option (Fin j) →₀ ℕ)) :=
    Finsupp.single_injective none
  have hz : ∀ I ∉ Set.range (fun e : ℕ => (Finsupp.single none e : Option (Fin j) →₀ ℕ)),
      MvPowerSeries.coeff I g * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w I = 0 := by
    intro I hI
    have : ∃ l, I (some l) ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hI
      refine ⟨I none, Finsupp.ext fun o => ?_⟩
      cases o with
      | none => simp
      | some l => simp [hc l]
    obtain ⟨l, hl⟩ := this
    have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w I = 0 := by
      unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial Finsupp.prod
      apply Finset.prod_eq_zero (i := some l) (Finsupp.mem_support_iff.2 hl)
      simp [hw, zero_pow hl]
    rw [this, mul_zero]
  have := (hinj.hasSum_iff hz).2 hs
  rw [eval_eq_tsum]
  convert this using 1
  funext e
  simp only [Function.comp_apply, monomial_single, hw, Option.elim]

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [NormedField Q]
  [IsUltrametricDist Q] {ι : P →+* Q}

lemma norm_translate_eq {T : Q} (hT : associatedPolynomial ι T) : ‖T‖ = 1 := by
  simpa using hT 0 (by simp)

lemma norm_eval_le_radius (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : associatedPolynomial ι T) (π : P) (hπ : 1 ≤ ‖π‖) (V : P[X]) :
    ‖V.eval₂ ι (ι π * T)‖ ≤ ‖π‖ ^ V.natDegree * ‖V.eval₂ ι T‖ := by
  rw [hT.eval₂_eq hι]
  refine norm_eval₂_le hι V hπ ?_
  rw [norm_mul, hι, norm_translate_eq hT, mul_one]

lemma norm_le_radius (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : associatedPolynomial ι T) (π : P) (hπ : 1 ≤ ‖π‖) (H : P[X])
    (hH : ∀ z ∈ H.roots, ‖π‖ < ‖z‖) : ‖H.eval₂ ι T‖ ≤ ‖H.eval₂ ι (ι π * T)‖ := by
  rw [hT.eval₂_eq hι]
  have := gaussNorm_le_norm_eval₂ hι one_pos H (t := ι π * T) fun z hz => by
    have hz' := hH z hz
    have e : ‖ι π * T - ι z‖ = ‖z‖ := by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_neg, hι,
        norm_mul, hι, norm_translate_eq hT, mul_one, max_eq_right hz'.le]
      rw [norm_neg, hι, norm_mul, hι, norm_translate_eq hT, mul_one]; exact hz'.ne
    rw [e, one_mul, max_eq_right (hπ.trans hz'.le)]
  simpa using this

lemma gaussNorm_le_radius (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : associatedPolynomial ι T) (π : P) (hπ : 1 ≤ ‖π‖) (V : P[X]) :
    generator V ≤ ‖V.eval₂ ι (ι π * T)‖ := by
  obtain ⟨n, hn⟩ := exists_gaussNorm_eq V
  rw [← hn]
  exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hπ)).trans (PowerSeriesApproximation.norm_weighted_le hι hT π V n)

variable [CompleteSpace Q]

lemma inv_mem (hι : ∀ x, ‖ι x‖ = ‖x‖) {t : Q} (H : P[X])
    (hr : ∀ z ∈ H.roots, ‖t‖ < ‖z‖) : (H.eval₂ ι t)⁻¹ ∈ initialDatum ι t := by
  have e := congrArg (fun W : P[X] => W.eval₂ ι t) (eq_prod_X_sub_C_roots H)
  simp only [eval₂_mul, eval₂_C, eval₂_prod_X_sub_C] at e
  rw [e, mul_inv]
  refine Subring.mul_mem _ ?_ ?_
  · rw [← map_inv₀]; exact map_mem_subring ι t _
  · have := inv_prod_mem_subring ι hι (t := t) (fun z => -z) (fun _ => 1) H.roots fun z hz => by
      have h1 := hr z hz
      refine ⟨neg_ne_zero.2 fun h0 => ?_, by rw [norm_one, one_mul, norm_neg]; exact h1⟩
      rw [h0, norm_zero] at h1
      exact (norm_nonneg _).not_gt h1
    convert this using 3
    refine Multiset.map_congr rfl fun z _ => ?_
    rw [map_neg, map_one, one_mul]; ring

end

lemma norm_third_order_term_le {E : Type u} [NormedField E] [IsUltrametricDist E] {a b c : E} {C : ℝ} (ha : ‖a‖ ≤ C)
    (hb : ‖b‖ ≤ C) (hc : ‖c‖ ≤ C) : ‖a + b + c‖ ≤ C :=
  (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)) hc)

lemma norm_second_order_term_le {E : Type u} [NormedField E] [IsUltrametricDist E] {a b : E} {C : ℝ} (ha : ‖a‖ ≤ C)
    (hb : ‖b‖ ≤ C) : ‖a - b‖ ≤ C := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rw [norm_neg]; exact hb))

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {ι : P →+* Q}

theorem exists_smaller_norm (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : associatedPolynomial ι T) {j : ℕ}
    (β : Fin j → MvPowerSeries (Fin j) P) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (π πR : P) (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1)
    (z : Fin j → Q) (hzS : ∀ l, z l ∈ initialDatum ι (ι πR * T)) (hz : ∀ l, ‖z l‖ ≤ ‖π‖)
    (Y : Fin j → P[X])
    (hzY : ∀ m, evalAt z (MvPowerSeries.map ι (β m)) = (Y m).eval₂ ι (ι πR * T))
    (c : Fin j → ℕ → P) (t : P) (ht : ‖t‖ ≤ 1) (hR : 1 ≤ ‖πR‖)
    (hc : ∀ l (W : P[X]), ‖∑' n, c l n * t ^ n - W.eval t‖ ≤ ‖z l - W.eval₂ ι (ι πR * T)‖)
    (m : Fin j) : evalAt (fun l => ∑' n, c l n * t ^ n) (β m) = (Y m).eval t := by
  set ρ := ‖π‖ with hρ
  set T'' := ι πR * T with hT''
  set Zt : Fin j → P := fun l => ∑' n, c l n * t ^ n with hZt
  have hρ0 : 0 < ρ := norm_pos_iff.2 hπ0
  rw [← sub_eq_zero]
  refine eq_zero_of_norm_le_pow (A := B * ρ) hρ0.le hπ1 fun N => ?_
  set δ := ρ ^ (N + 2) with hδ
  have hδ0 : 0 < δ := pow_pos hρ0 _
  have hδρ : δ / ρ = ρ ^ (N + 1) := by
    rw [hδ, pow_succ, mul_div_assoc, div_self hρ0.ne', mul_one]
  have hδle : δ ≤ ρ := by
    rw [hδ]; exact pow_le_of_le_one hρ0.le hπ1.le (by omega)
  choose V hV using fun l => exists_approx_mem_subring ι (hzS l) hδ0
  have hVT : ∀ l, ‖(V l).eval₂ ι T''‖ ≤ ρ := fun l => by
    have : (V l).eval₂ ι T'' = z l - (z l - (V l).eval₂ ι T'') := by ring
    rw [this]; exact norm_second_order_term_le (hz l) ((hV l).le.trans hδle)
  have hZV : ∀ l, ‖Zt l - (V l).eval t‖ ≤ δ := fun l => (hc l (V l)).trans (hV l).le
  have hZ : ∀ l, ‖Zt l‖ ≤ ρ := fun l => by
    have := hc l 0
    simp only [Polynomial.eval_zero, sub_zero, eval₂_zero] at this
    exact this.trans (hz l)
  have hVt : ∀ l, ‖(V l).eval t‖ ≤ ρ := fun l => by
    have : (V l).eval t = Zt l - (Zt l - (V l).eval t) := by ring
    rw [this]; exact norm_second_order_term_le (hZ l) ((hZV l).trans hδle)
  obtain ⟨W, hW⟩ := norm_truncation_sub_le β hB0 hB V 1 N
  have e1 := hW Q ι hι T'' (by simp) ρ hρ0.le hπ1 (fun l => by simpa using hVT l) m
  simp only [eval₂_one, div_one, one_pow] at e1
  have e2 := hW P (RingHom.id P) (fun _ => rfl) t (by simp) ρ hρ0.le hπ1
    (fun l => by simpa using hVt l) m
  simp only [eval₂_one, div_one, one_pow, MvPowerSeries.map_id, RingHom.id_apply, eval₂_id] at e2
  have hBc : ∀ I, ‖MvPowerSeries.coeff I (MvPowerSeries.map ι (β m))‖ ≤ B := fun I => by
    rw [norm_coeff_map hι]; exact hB m I
  have e3 := lipschitzWith_eval hB0 hBc (π := ι π) ((map_ne_zero ι).2 hπ0) (by rw [hι]; exact hπ1)
    (x := fun l => (V l).eval₂ ι T'') (x' := z) (fun l => by rw [hι]; exact hVT l)
    (fun l => by rw [hι]; exact hz l) hδ0.le (fun l => by rw [norm_sub_rev]; exact (hV l).le)
  rw [hι, hδρ, hzY m] at e3
  have e4 := lipschitzWith_eval hB0 (hB m) hπ0 hπ1 (x := Zt) (x' := fun l => (V l).eval t) hZ hVt hδ0.le hZV
  rw [hδρ] at e4
  have e5 : ‖(W m - Y m).eval t‖ ≤ B * ρ ^ (N + 1) := by
    have h1 := norm_eval₂_le (ι := RingHom.id P) (fun _ => rfl) (W m - Y m) le_rfl ht
    rw [one_pow, one_mul, eval₂_id] at h1
    refine h1.trans ((gaussNorm_le_radius hι hT πR hR _).trans ?_)
    rw [eval₂_sub]
    have : (W m).eval₂ ι T'' - (Y m).eval₂ ι T'' =
        -(evalAt (fun l => (V l).eval₂ ι T'') (MvPowerSeries.map ι (β m)) - (W m).eval₂ ι T'') +
        (evalAt (fun l => (V l).eval₂ ι T'') (MvPowerSeries.map ι (β m)) - (Y m).eval₂ ι T'') := by
      ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_neg]; exact e1) e3)
  have : evalAt Zt (β m) - (Y m).eval t = (evalAt Zt (β m) - evalAt (fun l => (V l).eval t) (β m)) +
      (evalAt (fun l => (V l).eval t) (β m) - (W m).eval t) + (W m - Y m).eval t := by
    rw [Polynomial.eval_sub]; ring
  rw [this, show B * ρ * ρ ^ N = B * ρ ^ (N + 1) by ring]
  exact norm_third_order_term_le e4 e2 e5

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation.RootInRadius
