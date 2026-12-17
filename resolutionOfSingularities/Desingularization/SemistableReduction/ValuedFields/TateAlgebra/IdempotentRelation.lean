import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.PolynomialTruncation
open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation

theorem idempotentRelation {p : ℕ} [hp : Fact p.Prime] : IdempotentLifting.{u} p := by
  intro E _ _ _ _ K' j M m u x y hK hval hu hx1 hyK hxrep hind
  classical
  have : CompleteSpace K' := hK.completeSpace_coe
  have : CharP K' p := (RingHom.charP_iff_charP K'.subtype p).2 inferInstance
  choose yt hyt using fun l => exists_polynomial_lift K' (y l) (hyK l)
  have heval : ∀ l, MvPolynomial.eval x (y l) = MvPolynomial.eval₂ K'.subtype x (yt l) := by
    intro l; rw [← hyt l, MvPolynomial.eval_map]
  have hmonu : ∀ I : Fin j → Fin p, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun i => (u i : E)) I = K'.subtype (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I) := by
    intro I; simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial, map_prod, map_pow]
  have hmony : ∀ L : Fin m → Fin p, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun l => MvPolynomial.eval x (y l)) L =
      ∏ l, MvPolynomial.eval₂ K'.subtype x (yt l) ^ (L l : ℕ) := by
    intro L; simp only [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial, heval]
  have hT : ∀ a, x a ∈ termSet p K'.subtype x u yt := by
    intro a
    obtain ⟨r, hr1, hr⟩ := hxrep a
    choose rt hrt using fun I J => exists_polynomial_lift K' (r I J) (hr1 I J)
    refine ⟨rt, ?_⟩
    rw [hr]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    rw [hmonu, hmony, ← hrt I J, MvPolynomial.eval_map]
  have hφE : ∀ c : K', ‖K'.subtype c‖ ≤ ‖c‖ := fun c => le_rfl
  have h1E : ‖(1 : E)‖ ≤ 1 := by rw [norm_one]
  have hevx : ∀ c : MvPowerSeries (Fin M) K', evalAt x (map K'.subtype c) = evalRing K'.subtype x c := by
    intro c; rfl
  let Ms : Set (Fin 1 → MvPowerSeries (Fin M) K') := {v | Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (v 0) ∧ evalRing K'.subtype x (v 0) = 0}
  obtain ⟨T, gg, hgg, hrep⟩ := tateAlgebra_spec K' M 1 Ms
    (fun v hv i => by rw [Subsingleton.elim i 0]; exact hv.1)
    ⟨Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_zero, evalRestricted_zero⟩
    (fun v hv v' hv' => ⟨isRestricted_add hv.1 hv'.1, by
      simp only [Pi.add_apply]; rw [Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation.eval_add hφE h1E hx1 hv.1 hv'.1, hv.2, hv'.2, add_zero]⟩)
    (fun c hc v hv => ⟨by simp only [Pi.smul_apply, smul_eq_mul]; exact isRestricted_mul hc hv.1, by
      simp only [Pi.smul_apply, smul_eq_mul]; rw [evalRestricted_mul hφE h1E hx1 hc hv.1, hv.2, mul_zero]⟩)
  obtain ⟨g, hgdef⟩ : ∃ g : Fin T → MvPowerSeries (Fin M) K', g = fun l => gg l 0 := ⟨_, rfl⟩
  have hgR : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (g l) := fun l => by rw [hgdef]; exact (hgg l).1
  have hg0 : ∀ l, evalRing K'.subtype x (g l) = 0 := fun l => by rw [hgdef]; exact (hgg l).2
  have hrep' : ∀ c : MvPowerSeries (Fin M) K', Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c → evalRing K'.subtype x c = 0 →
      ∃ b : Fin T → MvPowerSeries (Fin M) K', (∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (b l)) ∧ c = ∑ l, b l * g l := by
    intro c hc hc0
    obtain ⟨b, hb, heq, -⟩ := hrep (fun _ => c) ⟨hc, hc0⟩
    refine ⟨b, hb, ?_⟩
    have := congrFun heq 0
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hgdef] using this
  choose tt htt hid using fun l => exists_decomposition (ι := K'.subtype) (x := x) (yt := yt) hu hT (hgR l)
  have htt0 : ∀ l I L, evalRing K'.subtype x (tt l I L) = 0 := by
    intro l
    have hz := hid l E K'.subtype x hφE h1E hx1 (fun G hG => hG)
    rw [hg0 l] at hz
    have hc := hind (fun I L => evalRing K'.subtype x (tt l I L)) ?_ ?_
    · intro I L; exact congrFun (congrFun hc I) L
    · intro I L
      obtain ⟨A, -, hA⟩ := null_bounded (t := fun K => coeff K (tt l I L)) (htt l I L)
      exact ⟨A, map K'.subtype (tt l I L), htt l I L,
        fun K => ⟨(coeff K (tt l I L)).2, hA K⟩, hevx _⟩
    · refine Eq.trans (Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun L _ => ?_) hz.symm
      rw [hmonu, hmony]
  choose bb hbbR hbbeq using fun (q : Fin T × (Fin j → Fin p) × (Fin m → Fin p)) =>
    hrep' (tt q.1 q.2.1 q.2.2) (htt _ _ _) (htt0 _ _ _)
  choose Ab hAb0 hAb using fun (q : Fin T × (Fin j → Fin p) × (Fin m → Fin p)) (l' : Fin T) =>
    null_bounded (t := fun K => coeff K (bb q l')) (hbbR q l')
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = ∑ q, ∑ l', Ab q l' := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := by
    rw [hCb]; exact Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun l' _ => (hAb0 q l').le
  have hAbC : ∀ q l', Ab q l' ≤ Cb := fun q l' => by
    rw [hCb]
    exact (Finset.single_le_sum (f := fun l' => Ab q l') (fun i _ => (hAb0 q i).le)
      (Finset.mem_univ l')).trans (Finset.single_le_sum (f := fun q => ∑ l', Ab q l')
        (fun q _ => Finset.sum_nonneg fun i _ => (hAb0 q i).le) (Finset.mem_univ q))
  obtain ⟨Py, hPy⟩ : ∃ Py : (Fin j → Fin p) → (Fin m → Fin p) → MvPolynomial (Fin M) K',
      Py = fun I L => MvPolynomial.C (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I) * ∏ l, yt l ^ (L l : ℕ) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ I, ∑ L, ∑ d ∈ (Py I L).support, ‖(Py I L).coeff d‖ := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun L _ =>
      Finset.sum_nonneg fun d _ => norm_nonneg _
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = T * D * Cb ^ p := ⟨_, rfl⟩
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * ((T : ℝ) + 1) ^ 2 * (K0 + 1)) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  choose Qt hQt using fun l => exists_truncation (hgR l) hεpos
  refine ⟨T, fun l => MvPolynomial.map K'.subtype (Qt l), ε, hεpos, ?_, ?_, ?_⟩
  · intro l I
    rw [MvPolynomial.coeff_map]
    exact ((Qt l).coeff I).2
  · intro l
    rw [MvPolynomial.eval_map, ← evalRestricted_coe]
    have e : evalRing K'.subtype x ((Qt l : MvPowerSeries (Fin M) K')) =
        - evalRing K'.subtype x (g l - Qt l) := by
      rw [evalRestricted_sub hφE h1E hx1 (hgR l) (isRestricted_coe _), hg0 l]; ring
    rw [e, norm_neg]
    exact norm_evalRestricted_le hφE h1E hx1 hεpos.le (fun K => by rw [_root_.map_sub]; exact hQt l K)
  intro R _ _ _ φ z hφ h1 hz hrelz hG c hc hc0
  by_cases hsub : Subsingleton R
  · have h0 : ∀ r : R, r = 0 := fun r => Subsingleton.elim r 0
    convert hasSum_zero with I
  rw [not_subsingleton_iff_nontrivial] at hsub
  have : CharP R p := charP_of_injective_ringHom φ.injective p
  have hgz : ∀ l, ‖evalRing φ z (g l)‖ ≤ ε := by
    intro l
    have e : evalRing φ z (g l) = evalRing φ z (g l - Qt l) + MvPolynomial.eval₂ φ z (Qt l) := by
      rw [evalRestricted_sub hφ h1 hz (hgR l) (isRestricted_coe _), evalRestricted_coe]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact norm_evalRestricted_le hφ h1 hz hεpos.le (fun K => by rw [_root_.map_sub]; exact hQt l K)
    · exact hG l (Qt l) rfl
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ l, ‖evalRing φ z (g l)‖ := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun l _ => norm_nonneg _
  have hSle : S ≤ T * ε := by
    rw [hS]
    calc ∑ l, ‖evalRing φ z (g l)‖ ≤ ∑ _l : Fin T, ε := Finset.sum_le_sum fun l _ => hgz l
      _ = T * ε := by simp
  have htz : ∀ l I L, ‖evalRing φ z (tt l I L)‖ ≤ Cb * S := by
    intro l I L
    have hq := hbbeq (l, I, L)
    dsimp only at hq
    rw [hq, evalRestricted_sum hφ h1 hz _ _ (fun l' _ => isRestricted_mul (hbbR _ l') (hgR l'))]
    refine (norm_sum_le _ _).trans ?_
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun l' _ => ?_
    rw [evalRestricted_mul hφ h1 hz (hbbR _ l') (hgR l')]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_evalRestricted_le hφ h1 hz (hAb0 _ l').le (hAb _ l')).trans (hAbC _ l')
  have hgl : ∀ l, ‖evalRing φ z (g l)‖ ≤ D * (Cb * S) ^ p := by
    intro l
    rw [hid l R φ z hφ h1 hz hrelz, hD, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun L _ => ?_)
    have hPyz : φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I) * ∏ l, MvPolynomial.eval₂ φ z (yt l) ^ (L l : ℕ) =
        MvPolynomial.eval₂ φ z (Py I L) := by
      simp [hPy, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod,
        MvPolynomial.eval₂_pow]
    rw [hPyz]
    refine (norm_mul_le _ _).trans (mul_le_mul (norm_eval₂_le hφ h1 hz _) ?_ (norm_nonneg _)
      (Finset.sum_nonneg fun d _ => norm_nonneg _))
    exact (norm_pow_le' _ hp.out.pos).trans (pow_le_pow_left₀ (norm_nonneg _) (htz l I L) p)
  have hSLeMulPow : S ≤ K0 * S ^ p := by
    calc S = ∑ l, ‖evalRing φ z (g l)‖ := hS
      _ ≤ ∑ _l : Fin T, D * (Cb * S) ^ p := Finset.sum_le_sum fun l _ => hgl l
      _ = K0 * S ^ p := by simp [hK0, mul_pow]; ring
  have hSz := real_inequality hp.out.two_le hS0 hK00 (Nat.cast_nonneg T) hε hSle hSLeMulPow
  have hgz0 : ∀ l, evalRing φ z (g l) = 0 := by
    intro l
    rw [hS] at hSz
    exact norm_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => norm_nonneg (evalRing φ z (g l)))).1 hSz l (Finset.mem_univ _))
  obtain ⟨b, hb, hcb⟩ := hrep' c hc (by rw [← hevx]; exact hc0)
  have hcz : evalRing φ z c = 0 := by
    rw [hcb, evalRestricted_sum hφ h1 hz _ _ (fun l _ => isRestricted_mul (hb l) (hgR l))]
    exact Finset.sum_eq_zero fun l _ => by rw [evalRestricted_mul hφ h1 hz (hb l) (hgR l), hgz0 l, mul_zero]
  have hsum := hasSum_evalRestricted hφ h1 hz hc
  rw [hcz] at hsum
  exact hsum

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
