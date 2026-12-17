import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.PthRootSeries.PolynomialApproximation
open MvPowerSeries Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem exists_lineCoeff_bound_of_solution {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P]
    [Algebra k P] (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ → MvPowerSeries σ P)
    (i : σ) (lam : P) (φ : σ → MvPowerSeries (Option σ) P) (hbdd : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hD : HasConstantNorm (Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a))))
    (hinj : ∀ a a' : σ → P, (∀ m, ‖a m‖ < 1) → (∀ m, ‖a' m‖ < 1) →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β m)) → a = a') (hF : IsLineFlow β i lam φ)
    (u : σ → PowerSeries P) (f : PowerSeries P) (ρ : ℝ) (hρ : ρ < 1)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0 ∧ (∀ n, ‖PowerSeries.coeff n (u m)‖ ≤ ρ) ∧
      Tendsto (fun n => ‖PowerSeries.coeff n (u m)‖) atTop (𝓝 0))
    (hf0 : PowerSeries.constantCoeff f = 0) (hf : Tendsto (fun n => ‖PowerSeries.coeff n f‖) atTop (𝓝 0))
    (hsol : ∀ m, (subst u (β m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β m)) + if m = i then PowerSeries.C lam * f else 0)
    (h1 : ∃ n, 1 ≤ ‖PowerSeries.coeff n f‖) :
    ∃ r ρ' : ℝ, 1 < r ∧ ρ' < 1 ∧ ∀ m (e : ℕ), ‖coeff (Finsupp.single none e) (φ m)‖ * r ^ e ≤ ρ' := by
  classical
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hBig.sph
  have : IsAlgClosed P := hBig.ac
  choose Cf hCf using hbdd
  set C : ℝ := 1 + ∑ m, |Cf m| with hCdef
  have hC : 1 ≤ C := by rw [hCdef]; have := Finset.sum_nonneg (fun m (_ : m ∈ Finset.univ) => abs_nonneg (Cf m)); linarith
  have hβ : ∀ m I, ‖coeff I (β m)‖ ≤ C := fun m I =>
    (hCf m I).trans ((le_abs_self _).trans (by
      rw [hCdef]; linarith [Finset.single_le_sum (fun m (_ : m ∈ Finset.univ) => abs_nonneg (Cf m))
        (Finset.mem_univ m)]))
  set S : Set P := Classical.choose hBig.unc with hSdef
  have hSu : ¬ S.Countable := (Classical.choose_spec hBig.unc).1
  have hSG : ∀ G : MvPolynomial S k, G ≠ 0 → ‖MvPolynomial.aeval (Subtype.val : S → P) G‖ = 1 :=
    (Classical.choose_spec hBig.unc).2
  have hS : S.Infinite := fun h => hSu h.countable
  have hS1 : ∀ s ∈ S, ‖s‖ ≤ 1 := by
    intro s hs
    have := hSG (MvPolynomial.X ⟨s, hs⟩) (MvPolynomial.X_ne_zero _)
    rw [MvPolynomial.aeval_X] at this
    exact this.le
  have hSd : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ ‖s - s'‖ := by
    intro s hs s' hs' hne
    have hne' : (⟨s, hs⟩ : S) ≠ ⟨s', hs'⟩ := fun h => hne (congrArg Subtype.val h)
    have hG : (MvPolynomial.X ⟨s, hs⟩ - MvPolynomial.X ⟨s', hs'⟩ : MvPolynomial S k) ≠ 0 := by
      rw [sub_ne_zero]; exact fun h => hne' (MvPolynomial.X_injective h)
    have := hSG _ hG
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at this
    exact this.ge
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans ((hu i).2.1 0)
  have hu0 : ConstantCoeffsZero u := fun m => (hu m).1
  obtain ⟨s, hs0, hs1, hsb, n1, hn1⟩ := exists_rescale_norm_coeff_le_one_and_eq_one hf0 hf h1
  obtain ⟨c, hc⟩ := hBig.onto s hs0.le
  set g := PowerSeries.rescale c f with hgdef
  have hcg : ∀ n, ‖PowerSeries.coeff n g‖ = ‖PowerSeries.coeff n f‖ * s ^ n := fun n => by
    rw [hgdef, PowerSeries.coeff_rescale, norm_mul, norm_pow, hc, mul_comm]
  have hsn : ∀ n, s ^ n ≤ 1 := fun n => pow_le_one₀ hs0.le hs1
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hgdef, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, mul_zero]
  have hgr : CoeffTendstoZero g := squeeze_zero (fun n => norm_nonneg _) (fun n => by
    rw [hcg]; exact mul_le_of_le_one_right (norm_nonneg _) (hsn n)) hf
  set uc : σ → PowerSeries P := fun m => PowerSeries.rescale c (u m) with hucdef
  have hcuc : ∀ m n, ‖PowerSeries.coeff n (uc m)‖ = ‖PowerSeries.coeff n (u m)‖ * s ^ n := fun m n => by
    rw [hucdef]; simp only; rw [PowerSeries.coeff_rescale, norm_mul, norm_pow, hc, mul_comm]
  have huc0 : ConstantCoeffsZero uc := fun m => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hucdef]; simp only
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_zero_eq_constantCoeff_apply, (hu m).1, mul_zero]
  have hucb : ∀ m n, ‖PowerSeries.coeff n (uc m)‖ ≤ ρ := fun m n => by
    rw [hcuc]; exact (mul_le_of_le_one_right (norm_nonneg _) (hsn n)).trans ((hu m).2.1 n)
  have hucr : ∀ m, CoeffTendstoZero (uc m) := fun m => squeeze_zero (fun n => norm_nonneg _) (fun n => by
    rw [hcuc]; exact mul_le_of_le_one_right (norm_nonneg _) (hsn n)) (hu m).2.2
  have hresC : ∀ a : P, PowerSeries.rescale c (PowerSeries.C a) = PowerSeries.C a := fun a => by
    ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with h
    · rw [h, pow_zero, one_mul]
    · rw [mul_zero]
  have hsolc : ∀ m, subst uc (β m) = PowerSeries.C (constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * g else 0 := fun m => by
    rw [hucdef, subst_rescale hu0, hsol m, map_add, hresC]
    split_ifs
    · rw [map_mul, hresC]
    · rw [map_zero]
  obtain ⟨π0, hπ0⟩ := hBig.onto (1 / 2) (by norm_num)
  have hg1 : ∀ n, ‖PowerSeries.coeff n g‖ ≤ 1 := fun n => by rw [hcg]; exact hsb n
  obtain ⟨F, e', he, hlead, hcF, hF0, hF', ϑ, hϑ0, hϑ1, hFg⟩ :=
    exists_polynomial_approx_of_norm_coeff_le_one hg0 hgr hg1 ⟨n1, by rw [hcg]; exact hn1⟩ hπ0
  set a : Option σ → PowerSeries P := fun o => o.elim ((F : PowerSeries P) - g) uc with hadef
  have ha0 : ConstantCoeffsZero a := fun o => by
    cases o with
    | none =>
      show PowerSeries.constantCoeff ((F : PowerSeries P) - g) = 0
      rw [map_sub, hg0, sub_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hF0]
    | some m => exact huc0 m
  set θ := max ρ ϑ with hθdef
  have hθ0 : 0 ≤ θ := le_trans hϑ0 (le_max_right _ _)
  have hθ1 : θ < 1 := max_lt hρ hϑ1
  have haθ : ∀ o, WeightedCoeffBound 1 (a o) θ := fun o n => by
    rw [one_pow, mul_one]
    cases o with
    | none => exact (hFg n).trans (le_max_right _ _)
    | some m => exact (hucb m n).trans (le_max_left _ _)
  have har : ∀ o, CoeffTendstoZero (a o) := fun o => by
    cases o with
    | none => exact coeffTendstoZero_sub (coeffTendstoZero_coe F) hgr
    | some m => exact hucr m
  set u' : σ → PowerSeries P := fun m => subst a (φ m) with hu'def
  have hφ : HasSubst φ := hasSubst_of_constantCoeff_zero fun m => (hF.1 m).2
  have hu'0 : ConstantCoeffsZero u' := fun m => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hu'def]; simp only
    rw [coeff_zero_subst ha0, coeff_zero_eq_constantCoeff_apply]; exact (hF.1 m).2
  have hφθ : ∀ m I, ‖coeff I (φ m)‖ * θ ^ I.degree ≤ θ := fun m I => by
    by_cases hI : I = 0
    · rw [hI, coeff_zero_eq_constantCoeff_apply, (hF.1 m).2, norm_zero, zero_mul]; exact hθ0
    · have hd : 1 ≤ I.degree := by
        rcases Nat.eq_zero_or_pos I.degree with h | h
        · exact absurd ((Finsupp.degree_eq_zero_iff I).1 h) hI
        · exact h
      calc ‖coeff I (φ m)‖ * θ ^ I.degree ≤ 1 * θ ^ 1 :=
            mul_le_mul ((hF.1 m).1 I) (pow_le_pow_of_le_one hθ0 hθ1.le hd) (by positivity) zero_le_one
        _ = θ := by ring
  have hu'b : ∀ m n, ‖PowerSeries.coeff n (u' m)‖ ≤ θ := fun m n => by
    have := weightedCoeffBound_subst one_pos hθ0 hθ0 ha0 haθ (hφθ m) n
    rwa [one_pow, mul_one] at this
  have hu'r : ∀ m, CoeffTendstoZero (u' m) := fun m => coeffTendstoZero_subst hθ0 hθ1 zero_le_one ha0 har haθ fun I => (hF.1 m).1 I
  have hsome : HasSubst (fun m' : σ => (X (some m') : MvPowerSeries (Option σ) P)) :=
    hasSubst_of_constantCoeff_zero fun m' => by simp
  have hsol' : ∀ m, subst u' (β m) = PowerSeries.C (constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * (F : PowerSeries P) else 0 := by
    intro m
    have e1 : subst u' (β m) = subst a (subst φ (β m)) := by
      rw [subst_comp_subst_apply hφ ha0.hasSubst]
    have e2 : subst a (subst (fun m' : σ => (X (some m') : MvPowerSeries (Option σ) P)) (β m)) =
        subst uc (β m) := by
      rw [subst_comp_subst_apply hsome ha0.hasSubst]
      congr 1; funext m'; rw [subst_X ha0.hasSubst]; rfl
    rw [e1, hF.2.2 m, subst_add ha0.hasSubst, e2, hsolc m]
    split_ifs
    · rw [subst_mul ha0.hasSubst, subst_X ha0.hasSubst, subst_C]
      change _ = _ + PowerSeries.C lam * (F : PowerSeries P)
      have : a none = (F : PowerSeries P) - g := rfl
      rw [this]
      change PowerSeries.C (constantCoeff (β m)) + PowerSeries.C lam * g +
        PowerSeries.C lam * ((F : PowerSeries P) - g) = _
      ring
    · rw [← coe_substAlgHom ha0.hasSubst, map_zero, add_zero]
  exact exists_lineCoeff_bound_of_polynomial_solution hS hS1 hSd hC hβ hD hinj hF hu'0 hu'r hθ0 hθ1 hu'b he hlead hcF hF0 hF' hsol'

end Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound
