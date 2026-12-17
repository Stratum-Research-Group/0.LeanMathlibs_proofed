import LargeCharacteristic.Mixed.LogGerm.BaseChange
import LargeCharacteristic.Mixed.LogGerm.SpecialStepsCore
import LargeCharacteristic.Mixed.LogGerm.SpecialConverse
import LargeCharacteristic.Mixed.LogGerm.MuDecomposition
import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.Mixed.GRingMixed
import LargeCharacteristic.LocalInvariant.BaseChangeCore
import LargeCharacteristic.LocalInvariant.Completion
import LargeCharacteristic.Excellent.Unmixed
import LargeCharacteristic.Excellent.CompletionFacts

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section SpecialSteps

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logSpecialStep_isLogGerm [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] (hJ : ∃ j, e j ∈ y) :
    IsLogGerm (logCompletion (Localization.AtPrime y)) (logSubFamily e y) p₀ N₀ :=
  logSpecial_isLogGerm hD y hJ

private theorem logSpecialStepSpst2_finsum_dep {α : Type*} (P : α → Prop) (f : ∀ a, P a → ℤ) :
    ∑ᶠ (a : α) (h : P a), f a h = ∑ᶠ a : α, if h : P a then f a h else 0 :=
  finsum_congr fun a => finsum_eq_dif (f a)

theorem logSpecialStep_mu_le [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1 ∨ (y = logPStar D e g g ∧
      logEpStar D e g g ≠ 0)) :
    logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y) ≤ logMu D e := by
  classical
  obtain ⟨j₀, hj₀e⟩ := hJ
  have hj₀ : j₀ ∈ logSupportIn e y := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀e⟩
  set J := logSupportIn e y with hJdef
  have hJiff : ∀ j, j ∈ J ↔ e j ∈ y := fun j => by simp [hJdef, logSupportIn]
  have hDy := logSpecialStep_isLogGerm hD y ⟨j₀, hj₀e⟩
  obtain ⟨r, hr⟩ := muDecomp_ranksAt_nonempty hD j₀
  have hrμ : r = logMu D e := logMu_eq_of_mem hD j₀.pos
    (by rw [muDecomp_ranks_eq_iUnion]; exact Set.mem_iUnion.2 ⟨j₀, hr⟩)
  obtain ⟨κ, _, n, ψ, hdim, hinj, hfinψ, hC, hXl, hXr, -, hrk⟩ := hr
  have hsum := muDecomp_rank_eq hD hj₀ ψ hfinψ hXr
  rw [← hrk] at hsum
  have hyeq := muDecomp_logMu_completion hD y hJiff hj₀ hDy
  have hfin : (Ideal.span (e '' ↑J)).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing D _
  rw [logSpecialStepSpst2_finsum_dep] at hsum hyeq
  suffices h : (logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y) : ℤ) ≤ r by
    rw [hrμ] at h; exact_mod_cast h
  rw [show (logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y) : ℤ) = _ from hyeq,
    hsum]
  refine finsum_le_finsum' ?_ ?_ ?_
  · refine hfin.subset fun W hW => ?_
    by_contra h
    exact hW (dif_neg fun h1 => h h1.1)
  · refine hfin.subset fun W hW => ?_
    by_contra h
    exact hW (dif_neg h)
  · intro W
    dsimp only
    by_cases h1 : (Ideal.span (e '' ↑J)).IsMinimalPrime W ∧ W ≤ y
    · rw [dif_pos h1, dif_pos h1.1]
      have hm := muDecomp_one_le_mult hD hj₀ h1.1
      have hl := muDecomp_localMu_le hD y ⟨j₀, hj₀⟩ h1.1 h1.2
      have hr' := muDecomp_mu_le_subRank hD hj₀ ψ hdim hinj hfinψ hC hXl hXr h1.1
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl.trans hr') (by omega)
    · rw [dif_neg h1]
      by_cases h2 : (Ideal.span (e '' ↑J)).IsMinimalPrime W
      · rw [dif_pos h2]
        have hm := muDecomp_one_le_mult hD hj₀ h2
        exact mul_nonneg (by omega) (Int.natCast_nonneg _)
      · rw [dif_neg h2]

theorem logSpecialStep_inv1_le [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1 ∨ (y = logPStar D e g g ∧
      logEpStar D e g g ≠ 0))
    (hμ : logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y) = logMu D e) :
    logInv1 D e g ≤ logInv1 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g := by
  have hμ' : logMu (logCompletion (Localization.AtPrime y))
      (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
        (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) = logMu D e := hμ
  have h1 := logSpecialProj_inv1_le g hg hD y hJ hμ'
  have h3 := logSpecialProj_inv1_eq hD y hJ g
  rcases hy with hy | ⟨hyP, hε⟩
  · set p := ringChar (ResidueField D) with hp
    have : Fact p.Prime := ⟨hD.prime_residueChar⟩
    obtain ⟨hDD, hdimlt, hchar⟩ := logSpecialProj_isClassDD hD y hJ
    have : CharP (ResidueField (logSpecialQuot e y)) p := by
      have h := ringChar.charP (ResidueField (logSpecialQuot e y))
      rwa [hchar] at h
    have hyJ : ringKrullDim (logSpecialQuot e y ⧸ logSpecialPrime e y) = 1 := by
      rw [← hy]
      exact ringKrullDim_eq_of_ringEquiv
        (DoubleQuot.quotQuotEquivQuotOfLE (logSpecialIdeal_le e y))
    have := hDD.isNoetherianRing
    have : IsNoetherianRing (Localization.AtPrime (logSpecialPrime e y)) :=
      IsLocalization.isNoetherianRing (logSpecialPrime e y).primeCompl _ inferInstance
    have hinf : Infinite (ResidueField (Localization.AtPrime (logSpecialPrime e y))) := by
      have hnm : ¬ (logSpecialPrime e y).IsMaximal := fun h => by
        have h0 := ringKrullDim_eq_zero_of_isField
          ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp h)
        rw [hyJ] at h0
        exact one_ne_zero h0
      have hinfq : Infinite (logSpecialQuot e y ⧸ logSpecialPrime e y) := by
        by_contra hfin
        rw [not_infinite_iff_finite] at hfin
        exact hnm (Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _))
      have hcomap : (maximalIdeal (Localization.AtPrime (logSpecialPrime e y))).comap
          (algebraMap (logSpecialQuot e y) (Localization.AtPrime (logSpecialPrime e y))) =
            logSpecialPrime e y :=
        IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime (logSpecialPrime e y)) _
      exact Infinite.of_injective
        (Ideal.quotientMap (maximalIdeal (Localization.AtPrime (logSpecialPrime e y)))
          (algebraMap (logSpecialQuot e y) (Localization.AtPrime (logSpecialPrime e y)))
          hcomap.ge)
        (Ideal.quotientMap_injective' hcomap.le)
    have hι := LocalInvariant.isLocalCompletion_adicCompletion
      (Localization.AtPrime (logSpecialPrime e y))
    obtain ⟨-, m, a, f, x, Y, u, w, hL⟩ := logGerm_exists_lift g (hg p hD.le_residueChar) hD
    obtain ⟨φ, hφ, -, hφY, hφu, hφe, -⟩ := logSpecialProj_exists hD y hJ g hL
    obtain ⟨-, hmu⟩ := logSpecialProj_reduction hD y hJ hμ' g hL hφ hφY hφu hφe
    obtain ⟨hle, -, -⟩ := LocalInvariant.sc1_inv_of_mu_eq hDD g (hg p hD.le_residueChar)
      hdimlt (logSpecialPrime e y) hyJ hinf hι hmu
    calc logInv1 D e g ≤ ClassDD.inv (logSpecialQuot e y) g := h1
      _ ≤ ClassDD.inv (logSpecialCompletion e y) g := hle
      _ = logInv1 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g := h3.symm
  · calc logInv1 D e g ≤ ClassDD.inv (logSpecialQuot e y) g := h1
      _ ≤ ClassDD.inv (logSpecialCompletion e y) g :=
        logSpecialProj_inv_le_pStar g hg hD y hJ hyP hε hμ'
      _ = logInv1 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g := h3.symm

theorem logSpecialStep_lift [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1 ∨ (y = logPStar D e g g ∧
      logEpStar D e g g ≠ 0))
    (hμ : logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y) = logMu D e)
    (hc : logInv1 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g = logInv1 D e g)
    {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w)
    (hopt : ∀ (m' a' f' : ℕ) (x' : Fin m' → D) (Y' : Fin a' → D) (u' : Fin f' → D)
      (w' : Fin a' → ℚ), IsLogGermLift (e := e) g x' Y' u' w' →
        logOmega (e := e) x' Y' w' ⊆ logOmega (e := e) x Y w) :
    (∀ i, x i ∈ y) ∧ (∀ j, Y j ∈ y) ∧
      ∃ (f' : ℕ) (u' : Fin f' → logCompletion (Localization.AtPrime y)),
        IsLogGermLift (e := logSubFamily e y) g
          (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
          (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) u' w := by
  obtain ⟨hY, M, hM, hMΩ⟩ : (∀ j, Y j ∈ y) ∧ ∃ M : ℕ, 0 < M ∧
      (fun j => if e j ∈ y then (M : ℝ) else 0) ∈ logOmega (e := e) x Y w := by
    rcases hy with h1 | ⟨rfl, -⟩
    · exact logSpecialStep_centre_dimOne g hg hD y hJ h1 hμ hc hL hopt
    · exact logSpecialStep_centre_pStar g hg hD hL hopt
  obtain ⟨hx, f', u', hspan, hdim⟩ := logSpecialStep_preLift g hD y hJ hL hY hM hMΩ
  refine ⟨hx, hY, f', u', hspan, hdim, hL.2.2.1, ?_, ?_⟩
  · rw [hc]
    exact hL.2.2.2.1
  · intro i
    exact logSpecialStep_stratumLevel hD y hJ (fun j => (hL.2.2.1 j).1.le) hMΩ i

private theorem logSpecialStepSpst3_flat [IsNoetherianRing D] (y : Ideal D) [y.IsPrime] :
    Module.Flat D (logCompletion (Localization.AtPrime y)) :=
  Module.Flat.trans D (Localization.AtPrime y) (logCompletion (Localization.AtPrime y))

private theorem logSpecialStepSpst3_comap_minimal {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] {Q : Ideal S} (hQ : Q ∈ minimalPrimes S) :
    Q.comap (algebraMap R S) ∈ minimalPrimes R := by
  have hQp : Q.IsPrime := hQ.1.1
  refine ⟨⟨Ideal.comap_isPrime _ _, bot_le⟩, fun P hP hle => ?_⟩
  have hPp : P.IsPrime := hP.1
  obtain ⟨Q', hQ'le, hQ'p, hlies⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := P)
    (q := Q.under R) Q hle
  have hQQ' : Q ≤ Q' := hQ.2 ⟨hQ'p, bot_le⟩ hQ'le
  rw [hlies.over]
  exact Ideal.comap_mono hQQ'

private theorem logSpecialStepSpst3_supp_comap {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (v : RealValuation S) : (v.comap φ).supp = v.supp.comap φ :=
  Ideal.ext fun z => by
    simp only [AddValuation.mem_supp_iff, Ideal.mem_comap]
    rfl

private theorem logSpecialStepSpst3_ext_emb (y : Ideal D) (ε : Fin (logSupportIn e y).card → ℝ)
    (k : Fin (logSupportIn e y).card) :
    logExtendByZero e y ε ((logSupportIn e y).orderEmbOfFin rfl k) = ε k := by
  have h : (logSupportIn e y).orderEmbOfFin rfl k ∈ logSupportIn e y :=
    Finset.orderEmbOfFin_mem _ _ _
  rw [logExtendByZero, dif_pos h]
  congr 1
  rw [OrderIso.symm_apply_eq]
  ext
  simp [Finset.coe_orderIsoOfFin_apply]

private theorem logSpecialStepSpst3_emb_symm (y : Ideal D) (j : Fin s)
    (h : j ∈ logSupportIn e y) :
    (logSupportIn e y).orderEmbOfFin rfl (((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, h⟩) =
      j := by
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

private theorem logSpecialStepSpst3_omega_of_ext [IsNoetherianRing D] (y : Ideal D) [y.IsPrime]
    {m a : ℕ} {x : Fin m → D} {Y : Fin a → D} {w : Fin a → ℚ}
    (ε : Fin (logSupportIn e y).card → ℝ)
    (hε : logExtendByZero e y ε ∈ logOmega (e := e) x Y w) :
    ε ∈ logOmega (e := logSubFamily e y)
      (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) w := by
  have := logSpecialStepSpst3_flat (D := D) y
  set φ := algebraMap D (logCompletion (Localization.AtPrime y)) with hφ
  refine ⟨fun k => ?_, fun i => ?_⟩
  · have := hε.1 ((logSupportIn e y).orderEmbOfFin rfl k)
    rwa [logSpecialStepSpst3_ext_emb] at this
  · intro v hv h0 r hr hz
    have hv' : (v.comap φ).supp ∈ minimalPrimes D := by
      rw [logSpecialStepSpst3_supp_comap]
      exact logSpecialStepSpst3_comap_minimal hv
    have h0' : ∀ h : D, 0 ≤ v.comap φ h := fun h => h0 (φ h)
    have key := hε.2 i (v.comap φ) hv' h0' r hr (fun k => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · have := hz (Fin.castAdd _ j)
        simp only [Fin.append_left] at this ⊢
        exact this
      · simp only [Fin.append_right]
        by_cases hj : j ∈ logSupportIn e y
        · have hk := hz (Fin.natAdd a (((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, hj⟩))
          simp only [Fin.append_right, logSubFamily, logSpecialStepSpst3_emb_symm] at hk
          rw [logExtendByZero, dif_pos hj]
          exact hk
        · rw [logExtendByZero, dif_neg hj, zero_mul]
          exact h0' (e j))
    exact key

theorem logSpecialStep_omega [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1 ∨ (y = logPStar D e g g ∧
      logEpStar D e g g ≠ 0))
    (hμ : logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y) = logMu D e)
    (hc : logInv1 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g = logInv1 D e g)
    {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w)
    (hopt : ∀ (m' a' f' : ℕ) (x' : Fin m' → D) (Y' : Fin a' → D) (u' : Fin f' → D)
      (w' : Fin a' → ℚ), IsLogGermLift (e := e) g x' Y' u' w' →
        logOmega (e := e) x' Y' w' ⊆ logOmega (e := e) x Y w)
    {f' : ℕ} (u' : Fin f' → logCompletion (Localization.AtPrime y))
    (hLy : IsLogGermLift (e := logSubFamily e y) g
      (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) u' w) :
    logOmega (e := logSubFamily e y)
        (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
        (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) w =
      {ε | logExtendByZero e y ε ∈ logOmega (e := e) x Y w} := by
  ext ε
  rw [Set.mem_ofPred_eq]
  constructor
  · intro hε
    have hpos : ∀ k, 0 ≤ ε k := hε.1
    have hrat : ∀ (n : ℕ) k, ∃ q : ℚ, ε k < q ∧ (q : ℝ) < ε k + 1 / ((n : ℝ) + 1) := by
      intro n k
      refine exists_rat_btwn ?_
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    choose q hq1 hq2 using hrat
    have hmem : ∀ n, logExtendByZero e y (fun k => (q n k : ℝ)) ∈ logOmega (e := e) x Y w := by
      intro n
      refine logSpecialStep_omega_rat g hg hD y hJ hy hμ hc hL hopt u' hLy (q n) (fun k => ?_) ?_
      · have h1 : (0 : ℝ) < q n k := lt_of_le_of_lt (hpos k) (hq1 n k)
        exact_mod_cast h1
      · have h2 := logOmega_add_nonneg (e := logSubFamily e y) hε
          (δ := fun k => (q n k : ℝ) - ε k) (fun k => (sub_pos.2 (hq1 n k)).le)
        convert h2 using 1
        funext k
        simp
    have ht : Filter.Tendsto (fun n => logExtendByZero e y (fun k => (q n k : ℝ))) Filter.atTop
        (nhds (logExtendByZero e y ε)) := by
      rw [tendsto_pi_nhds]
      intro j
      by_cases hj : j ∈ logSupportIn e y
      · simp only [logExtendByZero, dif_pos hj]
        set k := ((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, hj⟩
        have hlim : Filter.Tendsto (fun n : ℕ => ε k + 1 / ((n : ℝ) + 1)) Filter.atTop
            (nhds (ε k)) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (ε k)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
          (fun n => (hq1 n k).le) (fun n => (hq2 n k).le)
      · simp only [logExtendByZero, dif_neg hj]
        exact tendsto_const_nhds
    exact (logOmega_isClosed g hD hL).mem_of_tendsto ht (Filter.Eventually.of_forall hmem)
  · exact logSpecialStepSpst3_omega_of_ext y ε

private theorem logSpecialStepSpst3_ext_smul (y : Ideal D) (c : ℝ)
    (ε : Fin (logSupportIn e y).card → ℝ) :
    logExtendByZero e y (c • ε) = c • logExtendByZero e y ε := by
  funext j
  by_cases hj : j ∈ logSupportIn e y
  · simp only [logExtendByZero, dif_pos hj, Pi.smul_apply]
  · simp only [logExtendByZero, dif_neg hj, Pi.smul_apply, smul_zero]

theorem logSpecialStep_optimal [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1 ∨ (y = logPStar D e g g ∧
      logEpStar D e g g ≠ 0))
    (hμ : logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y) = logMu D e)
    (hc : logInv1 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g = logInv1 D e g)
    {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w)
    (hopt : ∀ (m' a' f' : ℕ) (x' : Fin m' → D) (Y' : Fin a' → D) (u' : Fin f' → D)
      (w' : Fin a' → ℚ), IsLogGermLift (e := e) g x' Y' u' w' →
        logOmega (e := e) x' Y' w' ⊆ logOmega (e := e) x Y w)
    {f' : ℕ} (u' : Fin f' → logCompletion (Localization.AtPrime y))
    (hLy : IsLogGermLift (e := logSubFamily e y) g
      (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) u' w) :
    ∀ (m'' a'' f'' : ℕ) (x'' : Fin m'' → logCompletion (Localization.AtPrime y))
      (Y'' : Fin a'' → logCompletion (Localization.AtPrime y))
      (u'' : Fin f'' → logCompletion (Localization.AtPrime y)) (w'' : Fin a'' → ℚ),
      IsLogGermLift (e := logSubFamily e y) g x'' Y'' u'' w'' →
        logOmega (e := logSubFamily e y) x'' Y'' w'' ⊆
          logOmega (e := logSubFamily e y)
            (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
            (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) w := by
  intro m'' a'' f'' x'' Y'' u'' w'' hL''
  have hDy := logSpecialStep_isLogGerm hD y hJ
  have hgy : g.Good (ringChar (ResidueField (logCompletion (Localization.AtPrime y)))) :=
    hg _ hDy.le_residueChar
  refine logOptimal_optimal_of_no_solvable g hDy hLy rfl hgy ?_ m'' a'' f'' x'' Y'' u'' w'' hL''
  intro ε hε hτ hexp hsol
  obtain ⟨m', a', f₁, x', Y', u₁, w', t, hL', ht, hmem⟩ :=
    logSpecialStep_solvable g hg hD y hJ hy hμ hc hL hopt u' hLy ε hε hτ hexp hsol
  have h1 := hopt _ _ _ _ _ _ _ hL' hmem
  have htpos : 0 < t := lt_trans zero_lt_one ht
  have h2 : t⁻¹ • (fun k => (ε k : ℝ)) ∈ logOmega (e := logSubFamily e y)
      (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) w := by
    rw [logSpecialStep_omega g hg hD y hJ hy hμ hc hL hopt u' hLy, Set.mem_ofPred_eq,
      logSpecialStepSpst3_ext_smul]
    exact h1
  have h3 : ENNReal.ofReal t ≤ logTau (logCompletion (Localization.AtPrime y)) (logSubFamily e y)
      (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) w (fun k => (ε k : ℝ)) :=
    le_iSup_of_le t (le_iSup_of_le htpos (le_iSup_of_le h2 le_rfl))
  rw [hτ, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h3
  linarith

theorem logSpecialStep_of_pStar_le [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1 ∨ (y = logPStar D e g g ∧
      logEpStar D e g g ≠ 0))
    (hP : logPStar D e g g ≤ y) :
    logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y) = logMu D e ∧
      logInv1 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g ≤ logInv1 D e g := by
  classical
  have hD' := logSpecial_isLogGerm hD y hJ
  have hgD : g.Good (ringChar (ResidueField D)) := hg _ hD.le_residueChar
  have hgD' : g.Good (ringChar (ResidueField (logCompletion (Localization.AtPrime y)))) :=
    hg _ hD'.le_residueChar
  obtain ⟨m, a, f, x, Y, u, w, hL, hopt⟩ := logOptimal_exists g hgD hD
  obtain ⟨hmem, -, -⟩ := logEpStar_spec g hgD hD
  have hΩL : logOmegaStar D e g = logOmega (e := e) x Y w :=
    Set.Subset.antisymm (fun ε ⟨m', a', f', x', Y', u', w', hL', hε⟩ =>
      hopt m' a' f' x' Y' u' w' hL' hε) (fun ε hε => ⟨m, a, f, x, Y, u, w, hL, hε⟩)
  have hεL : (fun j => (logEpStar D e g g j : ℝ)) ∈ logOmega (e := e) x Y w := hΩL ▸ hmem
  obtain ⟨-, hPD⟩ := logDIdeal_eq g hgD hD hL hεL
  have hmemP : ∀ z, z ∈ Set.range x ∪ Set.range Y ∪
      {z | ∃ j, 0 < logEpStar D e g g j ∧ z = e j} → z ∈ y := fun z hz =>
    hP (by rw [hPD]; exact Ideal.subset_span hz)
  have hxy : ∀ i, x i ∈ y := fun i => hmemP _ (Or.inl (Or.inl ⟨i, rfl⟩))
  have hYy : ∀ j, Y j ∈ y := fun j => hmemP _ (Or.inl (Or.inr ⟨j, rfl⟩))
  have hsupp : ∀ j, 0 < logEpStar D e g g j → e j ∈ y := fun j hj =>
    hmemP _ (Or.inr ⟨j, hj, rfl⟩)
  have hnn : ∀ j, 0 ≤ logEpStar D e g g j := fun j => by
    have : (0 : ℝ) ≤ (logEpStar D e g g j : ℝ) := hεL.1 j
    exact_mod_cast this

  set M : ℕ := 1 + ∑ j, ⌈(logEpStar D e g g j : ℝ)⌉₊ with hMdef
  have hM : 0 < M := by omega
  have hMge : ∀ j, (logEpStar D e g g j : ℝ) ≤ M := fun j => by
    have h1 : (logEpStar D e g g j : ℝ) ≤ ⌈(logEpStar D e g g j : ℝ)⌉₊ := Nat.le_ceil _
    have h2 : ⌈(logEpStar D e g g j : ℝ)⌉₊ ≤ M := by
      have := Finset.single_le_sum (f := fun j => ⌈(logEpStar D e g g j : ℝ)⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    exact h1.trans (by exact_mod_cast h2)
  have hMΩ : (fun j => if e j ∈ y then (M : ℝ) else 0) ∈ logOmega (e := e) x Y w := by
    have hδ : ∀ j, 0 ≤ (fun j => if e j ∈ y then (M : ℝ) else 0) j -
        (logEpStar D e g g j : ℝ) := fun j => by
      by_cases hj : e j ∈ y
      · simp only [if_pos hj]; linarith [hMge j]
      · simp only [if_neg hj]
        have : logEpStar D e g g j = 0 := by
          by_contra hne
          exact hj (hsupp j (lt_of_le_of_ne (hnn j) (Ne.symm hne)))
        rw [this, Rat.cast_zero, sub_zero]
    have := logOmega_add_nonneg hεL hδ
    have heq : ((fun j => (logEpStar D e g g j : ℝ)) + fun j =>
        (fun j => if e j ∈ y then (M : ℝ) else 0) j - (logEpStar D e g g j : ℝ)) =
        fun j => if e j ∈ y then (M : ℝ) else 0 := by
      funext j; simp
    rwa [heq] at this
  obtain ⟨-, f', u', hgen, hdim⟩ := logSpecialStep_preLift g hD y hJ hL hYy hM hMΩ
  refine ⟨?_, ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hJ
    have hj₀J : j₀ ∈ logSupportIn e y := by simpa [logSupportIn] using hj₀
    obtain ⟨κ, _, ψ, hdimψ, hinj, hfin, hψC, hψt, hψe, hψY, hψu, hψr⟩ :=
      logConverse_liftProjection hD g hL j₀
    refine (muDecomp_logMu_eq_iff hD y (J := logSupportIn e y)
      (fun j => by simp [logSupportIn]) hj₀J hD' ψ hdimψ hinj hfin hψC hψt hψe hψr).mpr
      fun W hW => ⟨logConverse_component_le hD g hL y ⟨j₀, hj₀⟩ hM hMΩ hxy hYy hW, ?_⟩
    exact logConverse_localMu_eq hD g hL y hj₀J hM hMΩ hxy hYy ψ hinj hfin hψC hψe hψY hψu hW _
  · have : IsNoetherianRing (logCompletion (Localization.AtPrime y)) := hD'.isNoetherianRing
    have : IsReduced D := hD.isReduced
    have : IsReduced (logStratum (logCompletion (Localization.AtPrime y)) (logSubFamily e y)) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
    have hle : (Ideal.span (Set.range (logSubFamily e y))).radical ≤
        maximalIdeal (logCompletion (Localization.AtPrime y)) := by
      rw [(IsLocalRing.maximalIdeal.isMaximal _).isPrime.radical_le_iff, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact hD'.mem_maximalIdeal k
    have : Nontrivial (logStratum (logCompletion (Localization.AtPrime y)) (logSubFamily e y)) :=
      Ideal.Quotient.nontrivial_iff.mpr fun h =>
        (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (h ▸ hle))
    rw [← hL.2.2.2.1]
    refine logStratum_inv_le_psi g hgD' hD' hgen hdim hL.2.2.1 fun i => ?_
    have hπ : ∀ j, 0 < logEpStar D e g g j →
        ((logStratumMk (logCompletion (Localization.AtPrime y)) (logSubFamily e y)).comp
          (algebraMap D (logCompletion (Localization.AtPrime y)))) (e j) = 0 := fun j hj => by
      have hjJ : j ∈ logSupportIn e y := by simpa [logSupportIn] using hsupp j hj
      set k := ((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, hjJ⟩ with hk
      have hkj : (logSupportIn e y).orderEmbOfFin rfl k = j := by
        rw [← Finset.coe_orderIsoOfFin_apply, hk, OrderIso.apply_symm_apply]
      have he : algebraMap D (logCompletion (Localization.AtPrime y)) (e j) = logSubFamily e y k := by
        show _ = algebraMap D _ (e ((logSupportIn e y).orderEmbOfFin rfl k))
        rw [hkj]
      rw [RingHom.comp_apply, he]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical (Ideal.subset_span ⟨k, rfl⟩))
    have := logConverse_level_map
      ((logStratumMk (logCompletion (Localization.AtPrime y)) (logSubFamily e y)).comp
        (algebraMap D (logCompletion (Localization.AtPrime y)))) Y e w (logEpStar D e g g)
      (fun j => (hL.2.2.1 j).1.le) hnn hπ (hεL.2 i)
    simpa using this

end SpecialSteps

end LargeCharacteristic.Mixed

end

