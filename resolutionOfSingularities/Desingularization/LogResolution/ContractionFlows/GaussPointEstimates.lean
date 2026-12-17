import Desingularization.LogResolution.ContractionFlows.RootFactorization
import Desingularization.LogResolution.ContractionFlows.PolynomialTruncation
import Desingularization.LogResolution.ContractionFlows.PolynomialClosureSeries
open Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition.PolynomialClosureSolution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma hasSum_coeff_single_none_mul_pow (g : MvPowerSeries (Option (Fin j)) P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) {b : P} (hb : ‖b‖ < 1) :
    HasSum (fun e : ℕ => MvPowerSeries.coeff (Finsupp.single none e) g * b ^ e)
      (Desingularization.NonarchimedeanAnalysis.evalTsum (fun o : Option (Fin j) => Option.elim o b fun _ => 0) g) := by
  classical
  let _ : LinearOrder (Option (Fin j)) := inferInstanceAs (LinearOrder (WithBot (Fin j)))
  set w : Option (Fin j) → P := fun o => Option.elim o b fun _ => 0 with hw
  have hw1 : ∀ o, ‖w o‖ < 1 := fun o => by cases o <;> simp [hw, hb]
  have hs := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hw1 hg).hasSum
  have hinj : Function.Injective (fun e : ℕ => (Finsupp.single none e : Option (Fin j) →₀ ℕ)) :=
    Finsupp.single_injective none
  have hz : ∀ I ∉ Set.range (fun e : ℕ => (Finsupp.single none e : Option (Fin j) →₀ ℕ)),
      MvPowerSeries.coeff I g * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I = 0 := by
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
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I = 0 := by
      unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
      apply Finset.prod_eq_zero (i := some l) (Finsupp.mem_support_iff.2 hl)
      simp [hw, zero_pow hl]
    rw [this, mul_zero]
  have := (hinj.hasSum_iff hz).2 hs
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  convert this using 1
  funext e
  simp only [Function.comp_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, hw, Option.elim]

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [NormedField Q]
  [IsUltrametricDist Q] {ι : P →+* Q}

lemma norm_eq_one_of_isGaussPoint {T : Q} (hT : IsGaussPoint ι T) : ‖T‖ = 1 := by
  simpa using hT 0 (by simp)

lemma norm_eval₂_mul_le_pow_natDegree_mul (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (π : P) (hπ : 1 ≤ ‖π‖) (V : P[X]) :
    ‖V.eval₂ ι (ι π * T)‖ ≤ ‖π‖ ^ V.natDegree * ‖V.eval₂ ι T‖ := by
  rw [hT.norm_eval₂_eq_gaussNorm hι]
  refine norm_eval₂_le_pow_mul_gaussNorm hι V hπ ?_
  rw [norm_mul, hι, norm_eq_one_of_isGaussPoint hT, mul_one]

lemma norm_eval₂_le_norm_eval₂_mul_of_isGaussPoint (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (π : P) (hπ : 1 ≤ ‖π‖) (H : P[X])
    (hH : ∀ z ∈ H.roots, ‖π‖ < ‖z‖) : ‖H.eval₂ ι T‖ ≤ ‖H.eval₂ ι (ι π * T)‖ := by
  rw [hT.norm_eval₂_eq_gaussNorm hι]
  have := gaussNorm_mul_pow_natDegree_le_norm_eval₂ hι one_pos H (t := ι π * T) fun z hz => by
    have hz' := hH z hz
    have e : ‖ι π * T - ι z‖ = ‖z‖ := by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_neg, hι,
        norm_mul, hι, norm_eq_one_of_isGaussPoint hT, mul_one, max_eq_right hz'.le]
      rw [norm_neg, hι, norm_mul, hι, norm_eq_one_of_isGaussPoint hT, mul_one]; exact hz'.ne
    rw [e, one_mul, max_eq_right (hπ.trans hz'.le)]
  simpa using this

lemma gaussNorm_le_norm_eval₂_mul_of_isGaussPoint (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (π : P) (hπ : 1 ≤ ‖π‖) (V : P[X]) :
    gaussNorm V ≤ ‖V.eval₂ ι (ι π * T)‖ := by
  obtain ⟨n, hn⟩ := exists_norm_coeff_eq_gaussNorm V
  rw [← hn]
  exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hπ)).trans (CoefficientSeriesLimit.norm_coeff_mul_pow_le_norm_eval₂ hι hT π V n)

variable [CompleteSpace Q]

lemma inv_eval₂_mem_polynomialClosure_of_norm_lt_roots (hι : ∀ x, ‖ι x‖ = ‖x‖) {t : Q} (H : P[X])
    (hr : ∀ z ∈ H.roots, ‖t‖ < ‖z‖) : (H.eval₂ ι t)⁻¹ ∈ polynomialClosure ι t := by
  have e := congrArg (fun W : P[X] => W.eval₂ ι t) (eq_C_leadingCoeff_mul_prod_roots H)
  simp only [eval₂_mul, eval₂_C, eval₂_prod_X_sub_C] at e
  rw [e, mul_inv]
  refine Subring.mul_mem _ ?_ ?_
  · rw [← map_inv₀]; exact map_mem_polynomialClosure ι t _
  · have := inv_prod_mem_polynomialClosure ι hι (t := t) (fun z => -z) (fun _ => 1) H.roots fun z hz => by
      have h1 := hr z hz
      refine ⟨neg_ne_zero.2 fun h0 => ?_, by rw [norm_one, one_mul, norm_neg]; exact h1⟩
      rw [h0, norm_zero] at h1
      exact (norm_nonneg _).not_gt h1
    convert this using 3
    refine Multiset.map_congr rfl fun z _ => ?_
    rw [map_neg, map_one, one_mul]; ring

end

lemma norm_add_add_le_of_le_of_le_of_le {E : Type u} [NormedField E] [IsUltrametricDist E] {a b c : E} {C : ℝ} (ha : ‖a‖ ≤ C)
    (hb : ‖b‖ ≤ C) (hc : ‖c‖ ≤ C) : ‖a + b + c‖ ≤ C :=
  (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)) hc)

lemma norm_sub_le_of_le_of_le {E : Type u} [NormedField E] [IsUltrametricDist E] {a b : E} {C : ℝ} (ha : ‖a‖ ≤ C)
    (hb : ‖b‖ ≤ C) : ‖a - b‖ ≤ C := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rw [norm_neg]; exact hb))

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {ι : P →+* Q}

theorem evalTsum_tsum_eq_eval_of_polynomialClosure_solution (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) {j : ℕ}
    (β : Fin j → MvPowerSeries (Fin j) P) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (π πR : P) (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1)
    (z : Fin j → Q) (hzS : ∀ l, z l ∈ polynomialClosure ι (ι πR * T)) (hz : ∀ l, ‖z l‖ ≤ ‖π‖)
    (Y : Fin j → P[X])
    (hzY : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (MvPowerSeries.map ι (β m)) = (Y m).eval₂ ι (ι πR * T))
    (c : Fin j → ℕ → P) (t : P) (ht : ‖t‖ ≤ 1) (hR : 1 ≤ ‖πR‖)
    (hc : ∀ l (W : P[X]), ‖∑' n, c l n * t ^ n - W.eval t‖ ≤ ‖z l - W.eval₂ ι (ι πR * T)‖)
    (m : Fin j) : Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => ∑' n, c l n * t ^ n) (β m) = (Y m).eval t := by
  set ρ := ‖π‖ with hρ
  set T'' := ι πR * T with hT''
  set Zt : Fin j → P := fun l => ∑' n, c l n * t ^ n with hZt
  have hρ0 : 0 < ρ := norm_pos_iff.2 hπ0
  rw [← sub_eq_zero]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow (A := B * ρ) hρ0.le hπ1 fun N => ?_
  set δ := ρ ^ (N + 2) with hδ
  have hδ0 : 0 < δ := pow_pos hρ0 _
  have hδρ : δ / ρ = ρ ^ (N + 1) := by
    rw [hδ, pow_succ, mul_div_assoc, div_self hρ0.ne', mul_one]
  have hδle : δ ≤ ρ := by
    rw [hδ]; exact pow_le_of_le_one hρ0.le hπ1.le (by omega)
  choose V hV using fun l => exists_norm_sub_eval₂_lt_of_mem_polynomialClosure ι (hzS l) hδ0
  have hVT : ∀ l, ‖(V l).eval₂ ι T''‖ ≤ ρ := fun l => by
    have : (V l).eval₂ ι T'' = z l - (z l - (V l).eval₂ ι T'') := by ring
    rw [this]; exact norm_sub_le_of_le_of_le (hz l) ((hV l).le.trans hδle)
  have hZV : ∀ l, ‖Zt l - (V l).eval t‖ ≤ δ := fun l => (hc l (V l)).trans (hV l).le
  have hZ : ∀ l, ‖Zt l‖ ≤ ρ := fun l => by
    have := hc l 0
    simp only [eval_zero, sub_zero, eval₂_zero] at this
    exact this.trans (hz l)
  have hVt : ∀ l, ‖(V l).eval t‖ ≤ ρ := fun l => by
    have : (V l).eval t = Zt l - (Zt l - (V l).eval t) := by ring
    rw [this]; exact norm_sub_le_of_le_of_le (hZ l) ((hZV l).trans hδle)
  obtain ⟨W, hW⟩ := exists_polynomial_truncation_norm_sub_le β hB0 hB V 1 N
  have e1 := hW Q ι hι T'' (by simp) ρ hρ0.le hπ1 (fun l => by simpa using hVT l) m
  simp only [eval₂_one, div_one, one_pow] at e1
  have e2 := hW P (RingHom.id P) (fun _ => rfl) t (by simp) ρ hρ0.le hπ1
    (fun l => by simpa using hVt l) m
  simp only [eval₂_one, div_one, one_pow, MvPowerSeries.map_id, RingHom.id_apply, eval₂_id] at e2
  have hBc : ∀ I, ‖MvPowerSeries.coeff I (MvPowerSeries.map ι (β m))‖ ≤ B := fun I => by
    rw [norm_coeff_map hι]; exact hB m I
  have e3 := norm_evalTsum_sub_le_of_mem_polydisc hB0 hBc (π := ι π) ((map_ne_zero ι).2 hπ0) (by rw [hι]; exact hπ1)
    (x := fun l => (V l).eval₂ ι T'') (x' := z) (fun l => by rw [hι]; exact hVT l)
    (fun l => by rw [hι]; exact hz l) hδ0.le (fun l => by rw [norm_sub_rev]; exact (hV l).le)
  rw [hι, hδρ, hzY m] at e3
  have e4 := norm_evalTsum_sub_le_of_mem_polydisc hB0 (hB m) hπ0 hπ1 (x := Zt) (x' := fun l => (V l).eval t) hZ hVt hδ0.le hZV
  rw [hδρ] at e4
  have e5 : ‖(W m - Y m).eval t‖ ≤ B * ρ ^ (N + 1) := by
    have h1 := norm_eval₂_le_pow_mul_gaussNorm (ι := RingHom.id P) (fun _ => rfl) (W m - Y m) le_rfl ht
    rw [one_pow, one_mul, eval₂_id] at h1
    refine h1.trans ((gaussNorm_le_norm_eval₂_mul_of_isGaussPoint hι hT πR hR _).trans ?_)
    rw [eval₂_sub]
    have : (W m).eval₂ ι T'' - (Y m).eval₂ ι T'' =
        -(Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (V l).eval₂ ι T'') (MvPowerSeries.map ι (β m)) - (W m).eval₂ ι T'') +
        (Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (V l).eval₂ ι T'') (MvPowerSeries.map ι (β m)) - (Y m).eval₂ ι T'') := by
      ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_neg]; exact e1) e3)
  have : Desingularization.NonarchimedeanAnalysis.evalTsum Zt (β m) - (Y m).eval t = (Desingularization.NonarchimedeanAnalysis.evalTsum Zt (β m) - Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (V l).eval t) (β m)) +
      (Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (V l).eval t) (β m) - (W m).eval t) + (W m - Y m).eval t := by
    rw [eval_sub]; ring
  rw [this, show B * ρ * ρ ^ N = B * ρ ^ (N + 1) by ring]
  exact norm_add_add_le_of_le_of_le_of_le e4 e2 e5

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition.PolynomialClosureSolution
