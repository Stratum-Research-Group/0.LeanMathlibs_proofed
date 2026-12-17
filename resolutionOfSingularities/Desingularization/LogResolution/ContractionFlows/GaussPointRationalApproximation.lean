import Desingularization.LogResolution.ContractionFlows.RootFactorization
import Desingularization.LogResolution.ContractionFlows.PolynomialTruncation
import Desingularization.LogResolution.ContractionFlows.PolynomialClosureSeries
import Desingularization.LogResolution.ContractionFlows.EquationRhsPolynomial
open Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

theorem isOverconvergent_of_rational_approx_at_gaussPoint {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [CompleteSpace P]
    [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (ι : P →+* Q) (hι : ∀ x, ‖ι x‖ = ‖x‖)
    (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {j : ℕ}
    (β : Fin j → MvPowerSeries (Fin j) P) (i : Fin j) (lam : P)
    (φ : Fin j → MvPowerSeries (Option (Fin j)) P)
    {B : ℝ} (hB1 : 1 ≤ B) (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (hlam : ‖lam‖ ≤ B)
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    (hinjQ : ∀ x x' : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum x' (MvPowerSeries.map ι (β m))) → x = x')
    (hinjP : ∀ x x' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum x' (β m)) → x = x')
    (hflowP : ∀ b : P, ‖b‖ < 1 →
      (∀ l, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun o : Option (Fin j) => Option.elim o b fun _ => 0) (φ l)‖ < 1) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum (fun o : Option (Fin j) => Option.elim o b fun _ => 0) (φ l)) (β m) =
        MvPowerSeries.constantCoeff (β m) + if m = i then lam * b else 0)
    (hφ : ∀ l I, ‖MvPowerSeries.coeff I (φ l)‖ ≤ 1)
    {ρ₀ : ℝ} (hρ₀0 : 0 ≤ ρ₀) (hρ₀ : ρ₀ < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (T : Q), IsGaussPoint ι T → ∀ (q : ℕ), 1 ≤ q → ∀ (a : Fin j → Q),
      (∀ m, ‖a m‖ ≤ ρ₀) →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) =
        ι (MvPowerSeries.constantCoeff (β m)) + if m = i then ι lam * T ^ q else 0) →
      ∀ (G : Fin j → P[X]) (H : P[X]), H ≠ 0 → (∀ z ∈ H.roots, 1 < ‖z‖) →
      (∀ m, ‖a m - (G m).eval₂ ι T / H.eval₂ ι T‖ ≤ ε₀) → Desingularization.LogResolution.ArtinSchreierFlows.IsOverconvergent φ := by
  classical
  obtain ⟨π₂, hπ₂⟩ := hP ((1 + ρ₀) / 2) (by linarith)
  set ρ₂ := ‖π₂‖ with hρ₂
  have hρ₂0 : 0 < ρ₂ := by rw [hπ₂]; linarith
  have hρ₀₂ : ρ₀ < ρ₂ := by rw [hπ₂]; linarith
  have hρ₂1 : ρ₂ < 1 := by rw [hπ₂]; linarith
  have hπ0 : π₂ ≠ 0 := norm_pos_iff.1 hρ₂0
  set J := ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ with hJdef
  have hJ0 : 0 < J := norm_pos_iff.2 hJ.1
  set L := (2 * B) ^ j / (ρ₂ ^ j * J) with hL
  have hL0 : 0 ≤ L := by positivity
  set d := 1 + L + 2 * B * L ^ 2 with hd
  have hd0 : 0 < d := by positivity
  set η₀ := 1 / (2 * d) with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  set ε₀ := min ((ρ₂ - ρ₀) / 2) (η₀ * ρ₂ / (4 * B)) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by linarith) (by positivity)
  refine ⟨ε₀, hε₀0, fun T hT q hq a ha hsol G H hH hroots happ => ?_⟩
  set η := 4 * B * ε₀ / ρ₂ with hη
  have hη0 : 0 ≤ η := by positivity
  have hηη₀ : η ≤ η₀ := by
    rw [hη, div_le_iff₀ hρ₂0]
    have := min_le_right ((ρ₂ - ρ₀) / 2) (η₀ * ρ₂ / (4 * B))
    rw [← hε₀, le_div_iff₀ (by linarith)] at this
    linarith
  have h1 : L * η ≤ 1 := by
    calc L * η ≤ L * η₀ := mul_le_mul_of_nonneg_left hηη₀ hL0
      _ ≤ 1 := by
        rw [hη₀, mul_one_div, div_le_one (by positivity)]
        nlinarith
  have h2 : 2 * B * L ^ 2 * η ≤ 1 / 2 := by
    calc 2 * B * L ^ 2 * η ≤ 2 * B * L ^ 2 * η₀ := mul_le_mul_of_nonneg_left hηη₀ (by positivity)
      _ ≤ 1 / 2 := by
        rw [hη₀, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  set ρ₁ := max ρ₀ ε₀ with hρ₁
  have hε₀ρ : ε₀ ≤ (ρ₂ - ρ₀) / 2 := min_le_left _ _
  have hρ₁2 : ρ₁ < ρ₂ := max_lt hρ₀₂ (by linarith)
  have hρ₁0 : 0 < ρ₁ := lt_max_of_lt_right hε₀0
  have HT0 : H.eval₂ ι T ≠ 0 := hT.eval₂_ne_zero hι hH
  set A : Fin j → Q := fun m => (G m).eval₂ ι T / H.eval₂ ι T with hAdef
  have hA : ∀ m, ‖A m‖ ≤ ρ₁ := fun m => by
    have : A m = a m - (a m - A m) := by ring
    rw [this]
    exact PolynomialClosureSolution.norm_sub_le_of_le_of_le ((ha m).trans (le_max_left _ _)) ((happ m).trans (le_max_right _ _))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε₀0 hρ₂1
  have hN1 : ρ₂ ^ (N + 1) ≤ ε₀ := (pow_le_pow_of_le_one hρ₂0.le hρ₂1.le (by omega)).trans hN.le
  obtain ⟨W, hW⟩ := exists_polynomial_truncation_norm_sub_le β (by linarith) hB G H N
  have tT := hW Q ι hι T HT0 ρ₂ hρ₂0.le hρ₂1 fun l => (hA l).trans hρ₁2.le
  have hBc : ∀ m I, ‖MvPowerSeries.coeff I (MvPowerSeries.map ι (β m))‖ ≤ B := fun m I => by
    rw [norm_coeff_map hι]; exact hB m I
  have hπι0 : ι π₂ ≠ 0 := (map_ne_zero ι).2 hπ0
  have hπι1 : ‖ι π₂‖ < 1 := by rw [hι]; exact hρ₂1
  have lipT : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum A (MvPowerSeries.map ι (β m)) - Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m))‖
      ≤ B * (ε₀ / ρ₂) := fun m => by
    have := norm_evalTsum_sub_le_of_mem_polydisc (by linarith) (hBc m) hπι0 hπι1 (x := A) (x' := a)
      (fun l => by rw [hι]; exact (hA l).trans hρ₁2.le)
      (fun l => by rw [hι]; exact (ha l).trans hρ₀₂.le) hε₀0.le
      (fun l => by rw [norm_sub_rev]; exact happ l)
    rwa [hι] at this
  have hfa : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) = (PolynomialClosureSolution.equationRhsPolynomial β i lam q m).eval₂ ι T := fun m => by
    rw [hsol m, PolynomialClosureSolution.equationRhsPolynomial_eval₂]
  set E : Fin j → P[X] := fun m => W m - PolynomialClosureSolution.equationRhsPolynomial β i lam q m * H ^ N with hE
  have hEt : ∀ t : Q, H.eval₂ ι t ≠ 0 → ∀ m, (E m).eval₂ ι t / H.eval₂ ι t ^ N =
      (W m).eval₂ ι t / H.eval₂ ι t ^ N - (PolynomialClosureSolution.equationRhsPolynomial β i lam q m).eval₂ ι t := by
    intro t ht m
    rw [hE, eval₂_sub, eval₂_mul, eval₂_pow, sub_div, mul_div_assoc, div_self (pow_ne_zero _ ht),
      mul_one]
  have hρ₂le : ε₀ ≤ ε₀ / ρ₂ := le_div_self hε₀0.le hρ₂0 hρ₂1.le
  have hET : ∀ m, ‖(E m).eval₂ ι T / H.eval₂ ι T ^ N‖ ≤ B * ε₀ / ρ₂ := fun m => by
    rw [hEt T HT0 m, ← hfa m]
    have e : (W m).eval₂ ι T / H.eval₂ ι T ^ N - Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) =
        -(Desingularization.NonarchimedeanAnalysis.evalTsum A (MvPowerSeries.map ι (β m)) - (W m).eval₂ ι T / H.eval₂ ι T ^ N) +
        (Desingularization.NonarchimedeanAnalysis.evalTsum A (MvPowerSeries.map ι (β m)) - Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m))) := by ring
    rw [e, mul_div_assoc]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (lipT m))
    rw [norm_neg]
    exact (tT m).trans (mul_le_mul_of_nonneg_left (hN1.trans hρ₂le) (by linarith))
  set D := q + ∑ m, ((G m).natDegree + (E m).natDegree) with hD
  have hGD : ∀ m, (G m).natDegree ≤ D := fun m => by
    have := Finset.single_le_sum (f := fun m => (G m).natDegree + (E m).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    beta_reduce at this; omega
  have hED : ∀ m, (E m).natDegree ≤ D := fun m => by
    have := Finset.single_le_sum (f := fun m => (G m).natDegree + (E m).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    beta_reduce at this; omega
  have hqD : q ≤ D := by omega
  set cst := min 2 (ρ₂ / ρ₁) with hcst
  have hcst1 : 1 < cst := lt_min (by norm_num) ((one_lt_div hρ₁0).2 hρ₁2)
  have ev : ∀ᶠ x in 𝓝[>] (1 : ℝ), (x ^ D < cst ∧ ∀ z ∈ H.roots.toFinset, x < ‖z‖) ∧ x ∈ Set.Ioi 1 := by
    refine Filter.Eventually.and (Filter.Eventually.and ?_ ?_) eventually_mem_nhdsWithin
    · refine nhdsWithin_le_nhds ?_
      have ht := (continuous_pow D).tendsto (1 : ℝ)
      rw [one_pow] at ht
      exact ht.eventually_lt_const hcst1
    · refine nhdsWithin_le_nhds ((Filter.eventually_all_finset _).2 fun z hz => ?_)
      exact eventually_lt_nhds (hroots z (Multiset.mem_toFinset.1 hz))
  obtain ⟨R, ⟨hRD, hRr⟩, hR1⟩ := ev.exists
  obtain ⟨πR, hπR⟩ := hP R (by linarith [Set.mem_Ioi.1 hR1])
  have hR : 1 ≤ ‖πR‖ := by rw [hπR]; exact (Set.mem_Ioi.1 hR1).le
  have hr : ∀ z ∈ H.roots, ‖πR‖ < ‖z‖ := fun z hz => by
    rw [hπR]; exact hRr z (Multiset.mem_toFinset.2 hz)
  have hRpow : ∀ k ≤ D, ‖πR‖ ^ k ≤ cst := fun k hk => by
    refine (pow_le_pow_right₀ hR hk).trans ?_
    rw [hπR]; exact hRD.le
  set T'' := ι πR * T with hT''
  have hT''n : ‖T''‖ = ‖πR‖ := by rw [hT'', norm_mul, hι, PolynomialClosureSolution.norm_eq_one_of_isGaussPoint hT, mul_one]
  have HR0 : H.eval₂ ι T'' ≠ 0 := by
    rw [← norm_pos_iff]
    exact (norm_pos_iff.2 HT0).trans_le (PolynomialClosureSolution.norm_eval₂_le_norm_eval₂_mul_of_isGaussPoint hι hT πR hR H hr)
  set A'' : Fin j → Q := fun m => (G m).eval₂ ι T'' / H.eval₂ ι T'' with hA''
  have hA''n : ∀ m, ‖A'' m‖ ≤ ρ₂ := fun m => by
    have := PolynomialClosureSolution.norm_eval₂_mul_div_pow_le_mul_norm_div_pow hι hT πR hR H hH hr (G m) 1 (by linarith) (hRpow _ (hGD m))
    simp only [pow_one] at this
    refine this.trans ((mul_le_mul (min_le_right _ _) (hA m) (norm_nonneg _) (by positivity)).trans ?_)
    rw [div_mul_cancel₀ _ hρ₁0.ne']
  have tR := hW Q ι hι T'' HR0 ρ₂ hρ₂0.le hρ₂1 hA''n
  have hval : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum A'' (MvPowerSeries.map ι (β m)) -
      (PolynomialClosureSolution.equationRhsPolynomial β i lam q m).eval₂ ι T''‖ ≤ η := fun m => by
    have hE2 := PolynomialClosureSolution.norm_eval₂_mul_div_pow_le_mul_norm_div_pow hι hT πR hR H hH hr (E m) N (by linarith) (hRpow _ (hED m))
    rw [hEt T'' HR0 m] at hE2
    have e : Desingularization.NonarchimedeanAnalysis.evalTsum A'' (MvPowerSeries.map ι (β m)) - (PolynomialClosureSolution.equationRhsPolynomial β i lam q m).eval₂ ι T'' =
        (Desingularization.NonarchimedeanAnalysis.evalTsum A'' (MvPowerSeries.map ι (β m)) - (W m).eval₂ ι T'' / H.eval₂ ι T'' ^ N) +
        ((W m).eval₂ ι T'' / H.eval₂ ι T'' ^ N - (PolynomialClosureSolution.equationRhsPolynomial β i lam q m).eval₂ ι T'') := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · have hBe := mul_pos (by linarith : (0:ℝ) < B) hε₀0
      have : B * ρ₂ ^ (N + 1) ≤ B * (ε₀ / ρ₂) :=
        mul_le_mul_of_nonneg_left (hN1.trans hρ₂le) (by linarith)
      refine (tR m).trans (this.trans ?_)
      rw [hη, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by nlinarith) hρ₂0.le
    · refine hE2.trans ?_
      calc cst * ‖(E m).eval₂ ι T / H.eval₂ ι T ^ N‖ ≤ 2 * (B * ε₀ / ρ₂) :=
            mul_le_mul (min_le_left _ _) (hET m) (norm_nonneg _) (by norm_num)
        _ ≤ η := by
            have hBe := mul_pos (by linarith : (0:ℝ) < B) hε₀0
            rw [hη, mul_div_assoc']
            exact div_le_div_of_nonneg_right (by nlinarith) hρ₂0.le
  have hxS : ∀ m, A'' m ∈ polynomialClosure ι T'' := fun m => by
    show (G m).eval₂ ι T'' / H.eval₂ ι T'' ∈ polynomialClosure ι T''
    rw [div_eq_mul_inv]
    exact Subring.mul_mem _ (eval₂_mem_polynomialClosure ι _ _)
      (PolynomialClosureSolution.inv_eval₂_mem_polynomialClosure_of_norm_lt_roots hι H fun z hz => by rw [hT''n]; exact hr z hz)
  have hRq : ‖πR‖ ^ q ≤ 2 := (hRpow q hqD).trans (min_le_left _ _)
  obtain ⟨z, hzS, hz, hzv⟩ := PolynomialClosureSolution.exists_solution_mem_polynomialClosure hι β hB1 hB hJ i lam hlam q π₂ hπ0 hρ₂1 πR
    (PolynomialClosureSolution.norm_eq_one_of_isGaussPoint hT).le hRq A'' hxS hA''n hη0 hval h1 h2
  choose cf hcf using fun l => exists_series_of_mem_polynomialClosure hι hT πR hR (hzS l)
  set Z : P → Fin j → P := fun t l => ∑' n, cf l n * t ^ n with hZ
  set U : P → Fin j → P := fun b l =>
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun o : Option (Fin j) => Option.elim o b fun _ => 0) (φ l) with hU
  have hZU : ∀ t : P, ‖t‖ < 1 → Z t = U (t ^ q) := by
    intro t ht
    have htR : ‖t‖ < ‖πR‖ := ht.trans_le hR
    have htq : ‖t ^ q‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht (by omega)
    have hZn : ∀ l, ‖Z t l‖ ≤ ρ₂ := fun l => by
      have := ((hcf l).2 t htR).2 0
      simp only [eval_zero, sub_zero, eval₂_zero] at this
      exact this.trans (hz l)
    refine hinjP _ _ (fun l => (hZn l).trans_lt hρ₂1) (hflowP _ htq).1 fun m => ?_
    rw [(hflowP _ htq).2 m]
    have := PolynomialClosureSolution.evalTsum_tsum_eq_eval_of_polynomialClosure_solution hι hT β (by linarith) hB π₂ πR hπ0 hρ₂1 z hzS hz (PolynomialClosureSolution.equationRhsPolynomial β i lam q) hzv cf t
      ht.le hR (fun l W => ((hcf l).2 t htR).2 W) m
    rw [this]
    have e := PolynomialClosureSolution.equationRhsPolynomial_eval₂ (RingHom.id P) β i lam q m t
    rw [eval₂_id] at e
    rw [e]
    split_ifs <;> simp
  have hq0 : 0 < q := by omega
  have hcoef : ∀ l e, MvPowerSeries.coeff (Finsupp.single none e) (φ l) = cf l (q * e) := by
    intro l
    set dd : ℕ → P := fun n => cf l n -
      (if q ∣ n then MvPowerSeries.coeff (Finsupp.single none (n / q)) (φ l) else 0) with hdd
    have hcn : ∀ n, ‖cf l n‖ ≤ 1 := fun n =>
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR)).trans
        (((hcf l).1 n).trans ((hz l).trans hρ₂1.le))
    have hd0 : dd = 0 := by
      refine eq_zero_of_forall_hasSum_zero hP dd (C := 1) (fun n => PolynomialClosureSolution.norm_sub_le_of_le_of_le (hcn n) ?_) fun t ht => ?_
      · split_ifs
        · exact hφ l _
        · rw [norm_zero]; norm_num
      · have htR : ‖t‖ < ‖πR‖ := ht.trans_le hR
        have htq : ‖t ^ q‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht (by omega)
        have s1 : HasSum (fun n => cf l n * t ^ n) (Z t l) := ((hcf l).2 t htR).1.hasSum
        have s2 := PolynomialClosureSolution.hasSum_coeff_single_none_mul_pow (φ l) ⟨1, hφ l⟩ htq
        have hinj : Function.Injective (fun e : ℕ => q * e) := fun x y h =>
          Nat.eq_of_mul_eq_mul_left hq0 h
        have s3 : HasSum (fun n => (if q ∣ n then
            MvPowerSeries.coeff (Finsupp.single none (n / q)) (φ l) else 0) * t ^ n) (U (t ^ q) l) := by
          refine (hinj.hasSum_iff ?_).1 ?_
          · intro n hn
            rw [if_neg, zero_mul]
            rintro ⟨k, rfl⟩
            exact hn ⟨k, rfl⟩
          · convert s2 using 1
            funext e
            simp only [Function.comp_apply, dvd_mul_right, if_true, Nat.mul_div_cancel_left e hq0,
              pow_mul]
        have := s1.sub s3
        rw [congrFun (hZU t ht) l, sub_self] at this
        have e : (fun n => dd n * t ^ n) = fun n => cf l n * t ^ n -
            (if q ∣ n then MvPowerSeries.coeff (Finsupp.single none (n / q)) (φ l) else 0) * t ^ n := by
          funext n; rw [hdd, sub_mul]
        rw [e]; exact this
    intro e
    have := congrFun hd0 (q * e)
    simp only [hdd, Pi.zero_apply, dvd_mul_right, if_true, Nat.mul_div_cancel_left e hq0,
      sub_eq_zero] at this
    exact this.symm
  refine ⟨‖πR‖ ^ q, ρ₂, one_lt_pow₀ (by rw [hπR]; exact hR1) (by omega), hρ₂1, fun l e => ?_⟩
  rw [hcoef, ← pow_mul]
  exact ((hcf l).1 (q * e)).trans (hz l)

end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition
