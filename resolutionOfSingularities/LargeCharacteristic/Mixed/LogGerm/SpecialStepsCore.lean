import LargeCharacteristic.Mixed.LogGerm.BaseChange
import LargeCharacteristic.Mixed.LogGerm.SpecialBase
import LargeCharacteristic.Mixed.LogGerm.SpecialProjection
import LargeCharacteristic.Mixed.LogGerm.SpecialCone
import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.LocalInvariant.Semicontinuity
import LargeCharacteristic.LocalInvariant.Completion

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section SpecialStepsCore

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

private theorem logSpecialStepNc_natWeight (q : ℚ) (hq : 0 ≤ q) {N : ℕ} (hN : q.den ∣ N) :
    ∃ n : ℕ, (n : ℝ) = (N : ℝ) * (q : ℝ) := by
  obtain ⟨c, rfl⟩ := hN
  refine ⟨c * q.num.toNat, ?_⟩
  have h1 : ((q.num.toNat : ℤ) : ℚ) = (q.num : ℚ) := by
    rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)]
  have h2 : ((c * q.num.toNat : ℕ) : ℚ) = ((q.den * c : ℕ) : ℚ) * q := by
    push_cast
    rw [show ((q.num.toNat : ℕ) : ℚ) = ((q.num.toNat : ℤ) : ℚ) by norm_cast, h1,
      ← Rat.mul_den_eq_num q]
    ring
  exact_mod_cast h2

private theorem logSpecialStepNc_monomial_map {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') {k : ℕ} (z : Fin k → R) (nn : Fin k → ℕ) (d : ℕ) :
    valuativeMonomialIdeal (fun i => φ (z i)) nn d = (valuativeMonomialIdeal z nn d).map φ := by
  unfold valuativeMonomialIdeal
  rw [Ideal.map_span]
  congr 1
  ext g
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨∏ i, z i ^ β i, ⟨β, hβ, rfl⟩, by simp [map_prod, map_pow]⟩
  · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    exact ⟨β, hβ, by simp [map_prod, map_pow]⟩

private theorem logSpecialStepNc_monomial_val {R : Type*} [CommRing R] {k : ℕ} (z : Fin k → R)
    (nn : Fin k → ℕ) (v : RealValuation R) (h0 : ∀ g, 0 ≤ v g) {r : ℝ} (hr : 0 ≤ r)
    (hz : ∀ j, (((nn j : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (z j)) {d : ℕ} {c : R}
    (hc : c ∈ valuativeMonomialIdeal z nn d) : (((d : ℝ) * r : ℝ) : WithTop ℝ) ≤ v c := by
  have hmono : ∀ (β : Fin k → ℕ) (S : Finset (Fin k)),
      (((∑ j ∈ S, (nn j * β j : ℕ) : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (∏ j ∈ S, z j ^ β j) := by
    intro β S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, v.map_mul, v.map_pow, add_mul,
        WithTop.coe_add]
      refine add_le_add ?_ ih
      have h1 : ((((nn j * β j : ℕ) : ℝ) * r : ℝ) : WithTop ℝ) =
          β j • (((nn j : ℝ) * r : ℝ) : WithTop ℝ) := by
        rw [← WithTop.coe_nsmul, nsmul_eq_mul]
        congr 1
        push_cast
        ring
      rw [h1]
      exact nsmul_le_nsmul_right (hz j) _
  unfold valuativeMonomialIdeal at hc
  induction hc using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨β, hβ, rfl⟩ := hg
    refine le_trans ?_ (hmono β Finset.univ)
    refine WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right ?_ hr)
    exact_mod_cast hβ
  | zero => simp
  | add g g' _ _ hg hg' => exact le_trans (le_min hg hg') (v.map_add g g')
  | smul c g _ hg =>
    rw [smul_eq_mul, v.map_mul]
    simpa using add_le_add (h0 c) hg

private theorem logSpecialStepNc_span_val {R : Type*} [CommRing R] (S : Set R)
    (v : RealValuation R) (h0 : ∀ g, 0 ≤ v g) {B : WithTop ℝ} (hS : ∀ g ∈ S, B ≤ v g) {g : R}
    (hg : g ∈ Ideal.span S) : B ≤ v g := by
  induction hg using Submodule.span_induction with
  | mem g hg => exact hS g hg
  | zero => simp
  | add g g' _ _ hg hg' => exact le_trans (le_min hg hg') (v.map_add g g')
  | smul c g _ hg =>
    rw [smul_eq_mul, v.map_mul]
    simpa using add_le_add (h0 c) hg

private theorem logSpecialStepNc_omega_of_level [IsNoetherianRing D] {m a : ℕ} {x : Fin m → D} {Y : Fin a → D}
    {w : Fin a → ℚ} (hw : ∀ j, 0 ≤ w j) (y : Ideal D)
    (hx : ∀ i, Ideal.Quotient.mk (Ideal.span (e '' {j | e j ∈ y})).radical (x i) ∈
      valuativeLevel (fun j => Ideal.Quotient.mk (Ideal.span (e '' {j | e j ∈ y})).radical (Y j))
        (fun j => (w j : ℝ)) 1) :
    ∃ M : ℕ, 0 < M ∧ (fun j => if e j ∈ y then (M : ℝ) else 0) ∈ logOmega (e := e) x Y w := by
  set I := (Ideal.span (e '' {j | e j ∈ y})).radical with hIdef
  have hIred : IsReduced (D ⧸ I) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  set π := Ideal.Quotient.mk I with hπ
  set N : ℕ := ∏ j, (w j).den with hNdef
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := Finset.prod_pos fun j _ => (w j).den_pos
    exact_mod_cast this
  have hnn : ∀ j, ∃ n : ℕ, (n : ℝ) = (N : ℝ) * (w j : ℝ) := fun j =>
    logSpecialStepNc_natWeight (w j) (hw j) (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  choose nn hnn using hnn
  have hEq : ∀ i, ∃ (mi Ki : ℕ) (c : ℕ → D), 1 ≤ mi ∧ 1 ≤ Ki ∧
      (∀ l, c l ∈ valuativeMonomialIdeal Y nn (l * N)) ∧
      (x i ^ mi + ∑ l ∈ Finset.Icc 1 mi, c l * x i ^ (mi - l)) ^ Ki ∈
        Ideal.span (e '' {j | e j ∈ y}) := by
    intro i
    have h2 : π (x i) ∈ valuativeLevel (fun j => π (Y j)) (fun j => (nn j : ℝ)) (N : ℝ) := by
      have e1 : (fun j => (nn j : ℝ)) = (N : ℝ) • (fun j => (w j : ℝ)) := by
        funext j
        rw [hnn j, Pi.smul_apply, smul_eq_mul]
      rw [e1, valuativeLevel_smul_weights _ _ _ hNpos, div_self hNpos.ne']
      exact hx i
    obtain ⟨mi, cb, hm, hcb, heq⟩ := (valuativeLevel_iff_equation _ nn N _).1 h2
    have hlift : ∀ l, ∃ c' ∈ valuativeMonomialIdeal Y nn (l * N), π c' = cb l := by
      intro l
      have := hcb l
      rw [logSpecialStepNc_monomial_map π Y nn] at this
      exact (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).1 this
    choose c hc hcc using hlift
    have hE : x i ^ mi + ∑ l ∈ Finset.Icc 1 mi, c l * x i ^ (mi - l) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      show π _ = 0
      rw [map_add, map_pow, map_sum]
      simp only [map_mul, map_pow, hcc]
      exact heq
    obtain ⟨K0, hK0⟩ := hE
    exact ⟨mi, K0 + 1, c, hm, by omega, hc, by
      rw [pow_succ]
      exact Ideal.mul_mem_right _ _ hK0⟩
  choose mi Ki c hm hK hc hmem using hEq
  set M : ℕ := 1 + ∑ i, Ki i * mi i with hMdef
  refine ⟨M, by omega, fun j => by show (0:ℝ) ≤ (if e j ∈ y then (M : ℝ) else 0); split_ifs <;> positivity,
    fun i => ?_⟩
  intro v hv h0 ρ hρ hz
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← ht] at hlt
  have hlt' : t < ρ := by
    have : t < 1 * ρ := by exact_mod_cast hlt
    linarith
  have ht0 : 0 ≤ t := by
    have := h0 (x i)
    rw [← ht] at this
    exact_mod_cast this
  have hY : ∀ j, (((nn j : ℝ) * (ρ / N) : ℝ) : WithTop ℝ) ≤ v (Y j) := by
    intro j
    have := hz (Fin.castAdd s j)
    simp only [Fin.append_left] at this
    refine le_trans (le_of_eq ?_) this
    rw [hnn j]
    congr 1
    field_simp
  have he : ∀ g ∈ e '' {j | e j ∈ y}, (((M : ℝ) * ρ : ℝ) : WithTop ℝ) ≤ v g := by
    rintro _ ⟨j, hj, rfl⟩
    have := hz (Fin.natAdd a j)
    simp only [Fin.append_right] at this
    rw [if_pos (show e j ∈ y from hj)] at this
    exact this
  set E := x i ^ mi i + ∑ l ∈ Finset.Icc 1 (mi i), c i l * x i ^ (mi i - l) with hEdef
  have hsum : (((mi i : ℝ) * t : ℝ) : WithTop ℝ) <
      v (∑ l ∈ Finset.Icc 1 (mi i), c i l * x i ^ (mi i - l)) := by
    refine v.map_lt_sum WithTop.coe_ne_top fun l hl => ?_
    obtain ⟨hl1, hlm⟩ := Finset.mem_Icc.1 hl
    have hcl := logSpecialStepNc_monomial_val Y nn v h0 (div_nonneg hρ hNpos.le) hY (hc i l)
    rw [v.map_mul, v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
    refine lt_of_lt_of_le ?_ (add_le_add hcl le_rfl)
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    have e2 : ((l * N : ℕ) : ℝ) * (ρ / N) = l * ρ := by
      push_cast
      field_simp
    rw [e2]
    have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have hlm' : (l : ℝ) ≤ mi i := by exact_mod_cast hlm
    push_cast [Nat.cast_sub hlm]
    nlinarith
  have hvE : v E ≤ (((mi i : ℝ) * t : ℝ) : WithTop ℝ) := by
    by_contra hgt
    push Not at hgt
    have hxE : x i ^ mi i = E - ∑ l ∈ Finset.Icc 1 (mi i), c i l * x i ^ (mi i - l) := by
      rw [hEdef]
      ring
    have h3 := v.map_sub E (∑ l ∈ Finset.Icc 1 (mi i), c i l * x i ^ (mi i - l))
    rw [← hxE, v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul] at h3
    exact absurd h3 (not_le.2 (lt_min hgt hsum))
  have hlow := logSpecialStepNc_span_val _ v h0 he (hmem i)
  rw [v.map_pow] at hlow
  have hup : Ki i • v E ≤ (((Ki i : ℝ) * (mi i * t) : ℝ) : WithTop ℝ) := by
    rw [← nsmul_eq_mul, WithTop.coe_nsmul]
    exact nsmul_le_nsmul_right hvE _
  have h4 := le_trans hlow hup
  rw [WithTop.coe_le_coe] at h4
  have hKm : ((Ki i * mi i : ℕ) : ℝ) ≤ M := by
    have h5 : Ki i * mi i ≤ M := by
      have := Finset.single_le_sum (f := fun i => Ki i * mi i) (fun i _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    exact_mod_cast h5
  have hKm1 : (1 : ℝ) ≤ ((Ki i * mi i : ℕ) : ℝ) := by
    have : 1 ≤ Ki i * mi i := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := hK i; omega)
      (by have := hm i; omega))
    exact_mod_cast this
  push_cast at hKm hKm1
  nlinarith

private theorem logSpecialStepNc_monomial_quot {a : ℕ} (Y : Fin a → D) (nn : Fin a → ℕ) (y : Ideal D)
    (K : ℕ) (d : ℕ) {c : D}
    (hc : c ∈ valuativeMonomialIdeal (Fin.append Y e)
      (Fin.append nn (fun j => if e j ∈ y then K else 0)) d) :
    Ideal.Quotient.mk (logSpecialIdeal e y) c ∈
      valuativeMonomialIdeal (fun j => Ideal.Quotient.mk (logSpecialIdeal e y) (Y j)) nn d := by
  set π := Ideal.Quotient.mk (logSpecialIdeal e y)
  have heI : ∀ j, e j ∈ y → π (e j) = 0 := fun j hj => by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.le_radical (Ideal.subset_span ⟨j, hj, rfl⟩)
  unfold valuativeMonomialIdeal at hc
  induction hc using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨β, hβ, rfl⟩ := hg
    rw [Fin.prod_univ_add, map_mul]
    simp only [Fin.append_left, Fin.append_right]
    by_cases hz : ∃ j, e j ∈ y ∧ β (Fin.natAdd a j) ≠ 0
    · obtain ⟨j, hj, hβj⟩ := hz
      have : π (∏ j, e j ^ β (Fin.natAdd a j)) = 0 := by
        rw [map_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [map_pow, heI j hj, zero_pow hβj]
      rw [this, mul_zero]
      exact Ideal.zero_mem _
    · push Not at hz
      refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨fun j => β (Fin.castAdd s j), ?_, ?_⟩)
      · rw [Fin.sum_univ_add] at hβ
        simp only [Fin.append_left, Fin.append_right] at hβ
        have h0 : ∑ j : Fin s, (if e j ∈ y then K else 0) * β (Fin.natAdd a j) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : e j ∈ y
          · rw [hz j hj, mul_zero]
          · rw [if_neg hj, zero_mul]
        show d ≤ ∑ i, nn i * β (Fin.castAdd s i)
        omega
      · rw [map_prod]
        simp only [map_pow]
  | zero => simp
  | add g g' _ _ hg hg' => rw [map_add]; exact Ideal.add_mem _ hg hg'
  | smul c g _ hg =>
    rw [smul_eq_mul, map_mul]
    exact Ideal.mul_mem_left _ _ hg

private theorem logSpecialStepNc_level_of_omega [IsNoetherianRing D] (hred : IsReduced D)
    {m a : ℕ} {x : Fin m → D} {Y : Fin a → D} {w : Fin a → ℚ} (hw : ∀ j, 0 ≤ w j)
    (y : Ideal D) (M : ℕ)
    (hM : (fun j => if e j ∈ y then (M : ℝ) else 0) ∈ logOmega (e := e) x Y w) (i : Fin m) :
    Ideal.Quotient.mk (logSpecialIdeal e y) (x i) ∈
      valuativeLevel (fun j => Ideal.Quotient.mk (logSpecialIdeal e y) (Y j))
        (fun j => (w j : ℝ)) 1 := by
  set I := logSpecialIdeal e y with hIdef
  have : IsReduced (D ⧸ I) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  set N : ℕ := ∏ j, (w j).den with hNdef
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := Finset.prod_pos fun j _ => (w j).den_pos
    exact_mod_cast this
  have hnn : ∀ j, ∃ n : ℕ, (n : ℝ) = (N : ℝ) * (w j : ℝ) := fun j =>
    logSpecialStepNc_natWeight (w j) (hw j) (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  choose nn hnn using hnn
  set n' : Fin (a + s) → ℕ := Fin.append nn (fun j => if e j ∈ y then N * M else 0) with hn'
  have h1 : x i ∈ valuativeLevel (Fin.append Y e) (fun k => (n' k : ℝ)) N := by
    have e1 : (fun k => (n' k : ℝ)) = (N : ℝ) • Fin.append (fun j => (w j : ℝ))
        (fun j => if e j ∈ y then (M : ℝ) else 0) := by
      funext k
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · simp [n', hnn j]
      · by_cases hj : e j ∈ y <;> simp [n', hj]
    rw [e1, valuativeLevel_smul_weights _ _ _ hNpos, div_self hNpos.ne']
    exact hM.2 i
  obtain ⟨k, c, hk, hc, heq⟩ := (valuativeLevel_iff_equation _ n' N _).1 h1
  have h2 : Ideal.Quotient.mk I (x i) ∈ valuativeLevel (fun j => Ideal.Quotient.mk I (Y j))
      (fun j => (nn j : ℝ)) N := by
    refine (valuativeLevel_iff_equation _ nn N _).2
      ⟨k, fun l => Ideal.Quotient.mk I (c l), hk,
        fun l => logSpecialStepNc_monomial_quot Y nn y (N * M) (l * N) (hc l), ?_⟩
    have := congrArg (Ideal.Quotient.mk I) heq
    simpa [map_add, map_sum, map_mul, map_pow] using this
  have e2 : (fun j => (nn j : ℝ)) = (N : ℝ) • (fun j => (w j : ℝ)) := by
    funext j
    rw [hnn j, Pi.smul_apply, smul_eq_mul]
  rw [e2, valuativeLevel_smul_weights _ _ _ hNpos, div_self hNpos.ne'] at h2
  exact h2

theorem logSpecialStep_centre_dimOne [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1)
    (hμ : logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y) = logMu D e)
    (hc : logInv1 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g = logInv1 D e g)
    {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w)
    (hopt : ∀ (m' a' f' : ℕ) (x' : Fin m' → D) (Y' : Fin a' → D) (u' : Fin f' → D)
      (w' : Fin a' → ℚ), IsLogGermLift (e := e) g x' Y' u' w' →
        logOmega (e := e) x' Y' w' ⊆ logOmega (e := e) x Y w) :
    (∀ j, Y j ∈ y) ∧ ∃ M : ℕ, 0 < M ∧
      (fun j => if e j ∈ y then (M : ℝ) else 0) ∈ logOmega (e := e) x Y w := by
  have hμ' : logMu (logCompletion (Localization.AtPrime y))
      (fun k => algebraMap D (logCompletion (Localization.AtPrime y))
        (e ((Finset.univ.filter fun j => e j ∈ y).orderEmbOfFin rfl k))) = logMu D e := hμ
  set p := ringChar (ResidueField D) with hp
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
  obtain ⟨φ, hφ, -, hφY, hφu, hφe, -⟩ := logSpecialProj_exists hD y hJ g hL
  obtain ⟨-, hmu⟩ := logSpecialProj_reduction hD y hJ hμ' g hL hφ hφY hφu hφe
  obtain ⟨hle, hiff, -⟩ := LocalInvariant.sc1_inv_of_mu_eq hDD g (hg p hD.le_residueChar)
    hdimlt (logSpecialPrime e y) hyJ hinf hι hmu
  have hinvy : ClassDD.inv (logSpecialCompletion e y) g = logInv1 D e g := by
    rw [← logSpecialProj_inv1_eq hD y hJ g]
    exact hc
  have heq : ClassDD.inv (logSpecialQuot e y) g = logInv1 D e g :=
    le_antisymm (hle.trans hinvy.le) (logSpecialProj_inv1_le g hg hD y hJ hμ')
  have hP : ClassDD.pStar (logSpecialQuot e y) g ≤ logSpecialPrime e y :=
    hiff.mp (hinvy.trans heq.symm)
  obtain ⟨m', a', f', x', Y', u', w', hL', hlev'⟩ :=
    logSpecialProj_lift_of_eq g hg hD y hJ hy hμ' heq
  obtain ⟨M, hM, hMmem⟩ := logSpecialStepNc_omega_of_level (e := e)
    (fun j => (hL'.2.2.1 j).1.le) y hlev'
  have hMΩ := hopt _ _ _ x' Y' u' w' hL' hMmem
  refine ⟨fun j => ?_, M, hM, hMΩ⟩
  have hlev := logSpecialStepNc_level_of_omega hD.isReduced (fun j => (hL.2.2.1 j).1.le) y M hMΩ
  have hYj := hP (logSpecialProj_mem_pStar g hg hD y hJ hy hμ' heq hL hlev j)
  obtain ⟨z, hz, hzY⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hYj
  have hdiff : Y j - z ∈ y := logSpecialIdeal_le e y
    (Ideal.Quotient.eq.1 hzY.symm)
  simpa using y.add_mem hdiff hz

theorem logSpecialStep_centre_pStar [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀)
    {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w)
    (hopt : ∀ (m' a' f' : ℕ) (x' : Fin m' → D) (Y' : Fin a' → D) (u' : Fin f' → D)
      (w' : Fin a' → ℚ), IsLogGermLift (e := e) g x' Y' u' w' →
        logOmega (e := e) x' Y' w' ⊆ logOmega (e := e) x Y w) :
    (∀ j, Y j ∈ logPStar D e g g) ∧ ∃ M : ℕ, 0 < M ∧
      (fun j => if e j ∈ logPStar D e g g then (M : ℝ) else 0) ∈ logOmega (e := e) x Y w := by
  have hgD : g.Good (ringChar (ResidueField D)) := hg _ hD.le_residueChar
  obtain ⟨hstar, -, -⟩ := logEpStar_spec g hgD hD
  obtain ⟨m₁, a₁, f₁, x₁, Y₁, u₁, w₁, hL₁, hmem₁⟩ := hstar
  have hεL : (fun j => (logEpStar D e g g j : ℝ)) ∈ logOmega (e := e) x Y w :=
    hopt _ _ _ _ _ _ _ hL₁ hmem₁
  obtain ⟨-, hP⟩ := logDIdeal_eq g hgD hD hL hεL
  have hY : ∀ j, Y j ∈ logPStar D e g g := fun j => by
    rw [hP]
    exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
  have he : ∀ j, 0 < logEpStar D e g g j → e j ∈ logPStar D e g g := fun j hj => by
    rw [hP]
    exact Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩)
  refine ⟨hY, ∑ j, ⌈logEpStar D e g g j⌉₊ + 1, Nat.succ_pos _, ?_⟩
  set M : ℕ := ∑ j, ⌈logEpStar D e g g j⌉₊ + 1 with hM
  have hle : ∀ j, (logEpStar D e g g j : ℝ) ≤ M := fun j => by
    have h1 : (logEpStar D e g g j : ℝ) ≤ (⌈logEpStar D e g g j⌉₊ : ℝ) := by
      exact_mod_cast Nat.le_ceil (logEpStar D e g g j)
    have h2 : ⌈logEpStar D e g g j⌉₊ ≤ M := by
      rw [hM]
      exact le_trans (Finset.single_le_sum (f := fun j => ⌈logEpStar D e g g j⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (Nat.le_succ _)
    exact h1.trans (by exact_mod_cast h2)
  have hδ : ∀ j, 0 ≤ (fun j => if e j ∈ logPStar D e g g then (M : ℝ) else 0) j -
      (logEpStar D e g g j : ℝ) := fun j => by
    dsimp only
    split_ifs with h
    · exact sub_nonneg.2 (hle j)
    · have h0 : (logEpStar D e g g j : ℝ) = 0 := by
        have hnn : (0 : ℝ) ≤ (logEpStar D e g g j : ℝ) := hεL.1 j
        rcases hnn.lt_or_eq with hlt | heq
        · exact absurd (he j (by exact_mod_cast hlt)) h
        · exact heq.symm
      rw [h0, sub_zero]
  have := logOmega_add_nonneg (e := e) hεL hδ
  convert this using 1
  funext j
  simp

private theorem logSpecialStepSpst3c_flat [IsNoetherianRing D] (y : Ideal D) [y.IsPrime] :
    Module.Flat D (logCompletion (Localization.AtPrime y)) :=
  Module.Flat.trans D (Localization.AtPrime y) (logCompletion (Localization.AtPrime y))

private theorem logSpecialStepSpst3c_comap_minimal {R S : Type*} [CommRing R] [CommRing S]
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

private theorem logSpecialStepSpst3c_ext_emb (y : Ideal D) (ε : Fin (logSupportIn e y).card → ℝ)
    (k : Fin (logSupportIn e y).card) :
    logExtendByZero e y ε ((logSupportIn e y).orderEmbOfFin rfl k) = ε k := by
  have h : (logSupportIn e y).orderEmbOfFin rfl k ∈ logSupportIn e y :=
    Finset.orderEmbOfFin_mem _ _ _
  rw [logExtendByZero, dif_pos h]
  congr 1
  rw [OrderIso.symm_apply_eq]
  ext
  simp [Finset.coe_orderIsoOfFin_apply]

private theorem logSpecialStepSpst3c_emb_symm (y : Ideal D) (j : Fin s)
    (h : j ∈ logSupportIn e y) :
    (logSupportIn e y).orderEmbOfFin rfl (((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, h⟩) =
      j := by
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

private theorem logSpecialStepSpst3c_extNat_cast (y : Ideal D)
    (n : Fin (logSupportIn e y).card → ℕ) :
    (fun j => ((logExtendByZeroNat e y n j : ℕ) : ℝ)) =
      logExtendByZero e y (fun k => (n k : ℝ)) := by
  funext j
  by_cases hj : j ∈ logSupportIn e y
  · simp only [logExtendByZeroNat, logExtendByZero, dif_pos hj]
  · simp only [logExtendByZeroNat, logExtendByZero, dif_neg hj, Nat.cast_zero]

private theorem logSpecialStepSpst3c_level_map [IsNoetherianRing D] (y : Ideal D) [y.IsPrime]
    {a : ℕ} (Y : Fin a → D) (ωY : Fin a → ℝ) (ε : Fin (logSupportIn e y).card → ℝ) (r : ℝ)
    {z : D} (hz : z ∈ valuativeLevel (Fin.append Y e) (Fin.append ωY (logExtendByZero e y ε)) r) :
    algebraMap D (logCompletion (Localization.AtPrime y)) z ∈ valuativeLevel
      (Fin.append (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j))
        (logSubFamily e y)) (Fin.append ωY ε) r := by
  have := logSpecialStepSpst3c_flat (D := D) y
  set φ := algebraMap D (logCompletion (Localization.AtPrime y)) with hφ
  intro v hv h0 t ht hzv
  have hv' : (v.comap φ).supp ∈ minimalPrimes D := by
    have hsupp : (v.comap φ).supp = v.supp.comap φ := Ideal.ext fun z => by
      simp only [AddValuation.mem_supp_iff, Ideal.mem_comap]
      rfl
    rw [hsupp]
    exact logSpecialStepSpst3c_comap_minimal hv
  have h0' : ∀ h : D, 0 ≤ v.comap φ h := fun h => h0 (φ h)
  have key := hz (v.comap φ) hv' h0' t ht (fun k => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · have := hzv (Fin.castAdd _ j)
      simp only [Fin.append_left] at this ⊢
      exact this
    · simp only [Fin.append_right]
      by_cases hj : j ∈ logSupportIn e y
      · have hk := hzv (Fin.natAdd a (((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, hj⟩))
        simp only [Fin.append_right, logSubFamily, logSpecialStepSpst3c_emb_symm] at hk
        rw [logExtendByZero, dif_pos hj]
        exact hk
      · rw [logExtendByZero, dif_neg hj, zero_mul]
        exact h0' (e j))
  exact key

theorem logSpecialStep_omega_rat [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1 ∨ (y = logPStar D e g g ∧ logEpStar D e g g ≠ 0))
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
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) u' w)
    (ε : Fin (logSupportIn e y).card → ℚ) (hε : ∀ k, 0 < ε k)
    (hmem : (fun k => (ε k : ℝ)) ∈ logOmega (e := logSubFamily e y)
      (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) w) :
    logExtendByZero e y (fun k => (ε k : ℝ)) ∈ logOmega (e := e) x Y w := by
  classical
  have hred : IsReduced D := hD.isReduced
  have hcompl := hD.isAdicComplete
  have hDy := logSpecial_isLogGerm hD y hJ
  obtain ⟨-, M, hM, hMΩ⟩ : (∀ j, Y j ∈ y) ∧ ∃ M : ℕ, 0 < M ∧
      (fun j => if e j ∈ y then (M : ℝ) else 0) ∈ logOmega (e := e) x Y w := by
    rcases hy with h1 | ⟨rfl, -⟩
    · exact logSpecialStep_centre_dimOne g hg hD y hJ h1 hμ hc hL hopt
    · exact logSpecialStep_centre_pStar g hg hD hL hopt

  set K : ℕ := (∏ j, (w j).den) * ∏ k, (ε k).den with hKdef
  have hKpos : 0 < K := Nat.mul_pos (Finset.prod_pos fun j _ => (w j).den_pos)
    (Finset.prod_pos fun k _ => (ε k).den_pos)
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hwpos : ∀ j, 0 < w j := fun j => (hL.2.2.1 j).1
  have hnY : ∀ j, ∃ n : ℕ, (n : ℝ) = (K : ℝ) * (w j : ℝ) := fun j =>
    logSpecialStepNc_natWeight (w j) (hwpos j).le
      (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  have hnJ : ∀ k, ∃ n : ℕ, (n : ℝ) = (K : ℝ) * (ε k : ℝ) := fun k =>
    logSpecialStepNc_natWeight (ε k) (hε k).le
      (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)) _)
  choose nY hnY using hnY
  choose nJ hnJ using hnJ
  have hnYpos : ∀ j, 0 < nY j := fun j => by
    have : (0 : ℝ) < nY j := by rw [hnY j]; exact mul_pos hKR (by exact_mod_cast hwpos j)
    exact_mod_cast this
  have hnJpos : ∀ k, 0 < nJ k := fun k => by
    have : (0 : ℝ) < nJ k := by rw [hnJ k]; exact mul_pos hKR (by exact_mod_cast hε k)
    exact_mod_cast this

  have hωD : Fin.append (fun j => (nY j : ℝ)) (fun j => (logExtendByZeroNat e y nJ j : ℝ)) =
      (K : ℝ) • Fin.append (fun j => (w j : ℝ)) (logExtendByZero e y (fun k => (ε k : ℝ))) := by
    funext idx
    refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
    · simp [hnY j]
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j ∈ logSupportIn e y
      · simp only [logExtendByZeroNat, logExtendByZero, dif_pos hj, hnJ]
      · simp only [logExtendByZeroNat, logExtendByZero, dif_neg hj, Nat.cast_zero, mul_zero]
  have hωY : Fin.append (fun j => (nY j : ℝ)) (fun k => (nJ k : ℝ)) =
      (K : ℝ) • Fin.append (fun j => (w j : ℝ)) (fun k => (ε k : ℝ)) := by
    funext idx
    refine Fin.addCases (fun j => ?_) (fun k => ?_) idx
    · simp [hnY j]
    · simp [hnJ k]
  refine ⟨fun j => ?_, fun i => ?_⟩
  · by_cases hj : j ∈ logSupportIn e y
    · rw [logExtendByZero, dif_pos hj]
      exact_mod_cast (hε _).le
    · rw [logExtendByZero, dif_neg hj]
  set nn : Fin (a + s) → ℕ := Fin.append nY (logExtendByZeroNat e y nJ) with hnn
  have hnnR : (fun idx => (nn idx : ℝ)) =
      Fin.append (fun j => (nY j : ℝ)) (fun j => (logExtendByZeroNat e y nJ j : ℝ)) := by
    funext idx
    refine Fin.addCases (fun j => ?_) (fun j => ?_) idx <;> simp [hnn]
  have hlev : ∀ (z : D) (r : ℝ),
      z ∈ valuativeLevel (Fin.append Y e) (fun idx => (nn idx : ℝ)) (K * r) ↔
      z ∈ valuativeLevel (Fin.append Y e)
        (Fin.append (fun j => (w j : ℝ)) (logExtendByZero e y (fun k => (ε k : ℝ)))) r := by
    intro z r
    rw [hnnR, hωD, valuativeLevel_smul_weights _ _ _ hKR, mul_div_cancel_left₀ _ hKR.ne']
  rw [← hlev, mul_one]
  by_contra hxi
  have hzm : ∀ k, Fin.append Y e k ∈ maximalIdeal D := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left, ← hL.1]
      exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · rw [Fin.append_right]
      exact hD.mem_maximalIdeal j
  have hzmin := logPoint_not_mem_minimal g hD hL
  have hdisc : ∀ i', x i' ≠ 0 → ∃ q : ℚ, 0 ≤ q ∧ ∀ r : ℝ,
      x i' ∈ valuativeLevel (Fin.append Y e) (fun idx => (nn idx : ℝ)) r ↔ r ≤ q :=
    fun i' h => logLevel_discrete (Fin.append Y e) hzm hzmin nn h
  let aq : Fin m → ℚ := fun i' => if h : x i' = 0 then (K : ℚ) else (hdisc i' h).choose
  have haq : ∀ i' (h : x i' ≠ 0) (r : ℝ),
      x i' ∈ valuativeLevel (Fin.append Y e) (fun idx => (nn idx : ℝ)) r ↔ r ≤ aq i' := by
    intro i' h r
    simp only [aq, dif_neg h]
    exact (hdisc i' h).choose_spec.2 r
  have hxi0 : x i ≠ 0 := fun h => hxi (by rw [h]; exact Ideal.zero_mem _)
  have haqi : (aq i : ℝ) < K := by
    by_contra hge
    push Not at hge
    exact hxi ((haq i hxi0 K).2 hge)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ aq ⟨i, Finset.mem_univ _⟩
  have hamin_lt : (aq i₀ : ℝ) < K :=
    lt_of_le_of_lt (by exact_mod_cast hi₀ i (Finset.mem_univ _)) haqi
  have hx₀ : x i₀ ≠ 0 := by
    intro h
    have h' : aq i₀ = K := by simp [aq, h]
    rw [h'] at hamin_lt
    push_cast at hamin_lt
    exact lt_irrefl _ hamin_lt
  have hall : ∀ i', x i' ∈ valuativeLevel (Fin.append Y e) (fun idx => (nn idx : ℝ)) (aq i₀) := by
    intro i'
    by_cases h : x i' = 0
    · rw [h]
      exact Ideal.zero_mem _
    · exact (haq i' h _).2 (by exact_mod_cast hi₀ i' (Finset.mem_univ _))
  have hJne : 0 < (logSupportIn e y).card := by
    obtain ⟨j₀, hj₀⟩ := hJ
    exact Finset.card_pos.2 ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀⟩⟩
  have hne : (Finset.univ : Finset (Fin (logSupportIn e y).card)).Nonempty :=
    ⟨⟨0, hJne⟩, Finset.mem_univ _⟩
  set m0 : ℝ := Finset.univ.inf' hne (fun k => (ε k : ℝ)) with hm0
  have hm0pos : 0 < m0 := by
    rw [hm0, Finset.lt_inf'_iff]
    intro k _
    exact_mod_cast hε k
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set δ : ℝ := min 1 (m0 / M) with hδ
  have hδpos : 0 < δ := lt_min one_pos (div_pos hm0pos hMR)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδM : ∀ k, δ * M ≤ (ε k : ℝ) := fun k => by
    have h1 : δ ≤ m0 / M := min_le_right _ _
    have h2 : m0 ≤ ε k := Finset.inf'_le _ (Finset.mem_univ k)
    calc δ * M ≤ m0 / M * M := mul_le_mul_of_nonneg_right h1 hMR.le
      _ = m0 := div_mul_cancel₀ _ hMR.ne'
      _ ≤ ε k := h2
  have hδlev : x i₀ ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) (logExtendByZero e y (fun k => (ε k : ℝ)))) δ := by
    have h2 : x i₀ ∈ valuativeLevel (Fin.append Y e)
        (δ • Fin.append (fun j => (w j : ℝ)) (fun j => if e j ∈ y then (M : ℝ) else 0)) δ := by
      rw [valuativeLevel_smul_weights _ _ _ hδpos, div_self hδpos.ne']
      exact hMΩ.2 i₀
    intro v hv h0 t ht hzv
    refine h2 v hv h0 t ht fun k => le_trans ?_ (hzv k)
    refine WithTop.coe_le_coe.2 ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Pi.smul_apply, Fin.append_left, smul_eq_mul]
      have hw0 : (0 : ℝ) ≤ w j := by exact_mod_cast (hwpos j).le
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hw0 hδ1) ht
    · simp only [Pi.smul_apply, Fin.append_right, smul_eq_mul]
      by_cases hj : e j ∈ y
      · have hjJ : j ∈ logSupportIn e y := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
        rw [if_pos hj, logExtendByZero, dif_pos hjJ]
        exact mul_le_mul_of_nonneg_right (hδM _) ht
      · have hjJ : j ∉ logSupportIn e y := fun h => hj (Finset.mem_filter.1 h).2
        rw [if_neg hj, logExtendByZero, dif_neg hjJ]
        simp
  have hamin_pos : (0 : ℝ) < aq i₀ := by
    have h3 := (hlev (x i₀) δ).2 hδlev
    have h4 := (haq i₀ hx₀ _).1 h3
    exact lt_of_lt_of_le (mul_pos hKR hδpos) h4
  set amin : ℚ := aq i₀ with hamin
  have hamin_posQ : 0 < amin := by exact_mod_cast hamin_pos
  set q : ℕ := amin.den with hq
  set p : ℕ := amin.num.toNat with hp
  have hqpos : 0 < q := amin.den_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hpq : (p : ℝ) = q * amin := by
    have h1 : ((amin.num.toNat : ℤ) : ℚ) = (amin.num : ℚ) := by
      rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hamin_posQ.le)]
    have h2 : (p : ℚ) = q * amin := by
      rw [hp, show ((amin.num.toNat : ℕ) : ℚ) = ((amin.num.toNat : ℤ) : ℚ) by norm_cast, h1, hq,
        Rat.den_mul_eq_num]
    exact_mod_cast h2
  have hppos : 0 < p := by
    have : (0 : ℝ) < p := by
      rw [hpq]
      exact mul_pos hqR (by exact_mod_cast hamin_posQ)
    exact_mod_cast this
  set nYq : Fin a → ℕ := fun j => q * nY j with hnYq
  set nJq : Fin (logSupportIn e y).card → ℕ := fun k => q * nJ k with hnJq
  set nE : Fin s → ℕ := logExtendByZeroNat e y nJq with hnE
  have hcast : Fin.append (fun j => (nYq j : ℝ)) (fun j => (nE j : ℝ)) =
      (q : ℝ) • (fun idx => (nn idx : ℝ)) := by
    funext idx
    refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
    · simp [hnYq, hnn]
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, hnn, hnE]
      by_cases hj : j ∈ logSupportIn e y
      · simp [logExtendByZeroNat, dif_pos hj, hnJq]
      · simp [logExtendByZeroNat, dif_neg hj]
  have hlevq : ∀ (z : D) (r : ℝ), z ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nYq j : ℝ)) (fun j => (nE j : ℝ))) r ↔
      z ∈ valuativeLevel (Fin.append Y e) (fun idx => (nn idx : ℝ)) (r / q) := by
    intro z r
    rw [hcast, valuativeLevel_smul_weights _ _ _ hqR]
  have hmemD : ∀ i', x i' ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nYq j : ℝ)) (fun j => (nE j : ℝ))) (p : ℕ) := by
    intro i'
    rw [hlevq, hpq, mul_div_cancel_left₀ _ hqR.ne']
    exact hall i'
  obtain ⟨j₀, hj₀⟩ := hJ
  have hj₀J : j₀ ∈ logSupportIn e y := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀⟩
  have hS : IsLogConeData (e := e) p₀ N₀ x Y u p nYq nE :=
    { germ := hD
      preLift := IsLogGermLift.isLogPreLift g hD hL
      N_pos := hppos
      nY_pos := fun j => Nat.mul_pos hqpos (hnYpos j)
      mem := hmemD
      allowed := Or.inl ⟨j₀, by
        simp only [hnE, logExtendByZeroNat, dif_pos hj₀J]
        exact Nat.mul_pos hqpos (hnJpos _)⟩ }
  have hSy : IsLogConeData (e := logSubFamily e y) p₀ N₀
      (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) u' p nYq nJq :=
    { germ := hDy
      preLift := IsLogGermLift.isLogPreLift g hDy hLy
      N_pos := hppos
      nY_pos := fun j => Nat.mul_pos hqpos (hnYpos j)
      mem := fun i' => by
        have h := hmemD i'
        rw [hnE, logSpecialStepSpst3c_extNat_cast y nJq] at h
        exact logSpecialStepSpst3c_level_map y Y _ _ _ h
      allowed := Or.inl ⟨⟨0, hJne⟩, Nat.mul_pos hqpos (hnJpos _)⟩ }
  obtain ⟨-, κ₁, hκ₁, ⟨φ₁⟩⟩ := logConeBase_equiv hS
  obtain ⟨-, κ₂, hκ₂, ⟨φ₂⟩⟩ := logConeBase_equiv hSy
  have : IsDomain (logConeBase x Y e p nYq nE) :=
    Function.Injective.isDomain φ₁.toRingHom φ₁.injective
  have : IsDomain (logConeBase (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (logSubFamily e y) p
      nYq nJq) :=
    Function.Injective.isDomain φ₂.toRingHom φ₂.injective
  obtain ⟨F, hF, -, -, hFX⟩ := logCone_exists_system hS
  obtain ⟨Fy, hFy, -, -, hFyX⟩ := logCone_exists_system hSy
  obtain ⟨β, ρ, -, -, -, -, hmap⟩ := logSpecialCone_map hD y ⟨j₀, hj₀⟩ u' nYq nJq
    (fun k => Nat.mul_pos hqpos (hnJpos k)) hS hSy
  have hiff := (hmap F Fy hF hFy).2 i₀
  have hF0 : F.f i₀ ≠ Polynomial.X ^ F.deg := by
    intro h
    obtain ⟨N', hN', hN'mem⟩ := (hFX i₀).1 h
    have h1 := (hlevq _ _).1 hN'mem
    have h2 := (haq i₀ hx₀ _).1 h1
    rw [div_le_iff₀ hqR] at h2
    have : N' ≤ p := by
      rw [hpq]
      linarith
    linarith
  have hFy0 : Fy.f i₀ ≠ Polynomial.X ^ Fy.deg := fun h => hF0 (hiff.2 h)
  apply hFy0
  refine (hFyX i₀).2 ⟨(q : ℝ) * K, ?_, ?_⟩
  · rw [hpq]
    exact mul_lt_mul_of_pos_left hamin_lt hqR
  · have h := hmem.2 i₀
    have hw' : Fin.append (fun j => (nYq j : ℝ)) (fun k => (nJq k : ℝ)) =
        ((q : ℝ) * K) • Fin.append (fun j => (w j : ℝ)) (fun k => (ε k : ℝ)) := by
      funext idx
      refine Fin.addCases (fun j => ?_) (fun k => ?_) idx
      · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, hnYq, Nat.cast_mul, hnY j]
        ring
      · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, hnJq, Nat.cast_mul, hnJ k]
        ring
    rw [hw', valuativeLevel_smul_weights _ _ _ (mul_pos hqR hKR),
      div_self (mul_pos hqR hKR).ne']
    exact h

private theorem logSpecialStepC2_level {R : Type u} [CommRing R] [IsLocalRing R] {t m a : ℕ}
    {e' : Fin t → R} {x : Fin m → R} {Y : Fin a → R} {w : Fin a → ℚ} {E : Fin t → ℝ} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin t → ℕ} (hN : 0 < N) (hw : ∀ j, w j = (nY j : ℚ) / N)
    (hE : ∀ j, E j = (nE j : ℝ) / N) (hmem : E ∈ logOmega (e := e') x Y w) (i : Fin m) :
    x i ∈ valuativeLevel (Fin.append Y e')
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hweights : Fin.append (fun j => (nY j : ℝ)) (fun j => (nE j : ℝ)) =
      fun k => (N : ℝ) * Fin.append (fun j => ((w j : ℚ) : ℝ)) E k := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, hw j, Rat.cast_div, Rat.cast_natCast]
      field_simp
    · simp only [Fin.append_right, hE j]
      field_simp
  have hlev : valuativeLevel (Fin.append Y e')
      (fun k => (N : ℝ) * Fin.append (fun j => ((w j : ℚ) : ℝ)) E k) ((N : ℝ) * 1) =
      valuativeLevel (Fin.append Y e') (Fin.append (fun j => ((w j : ℚ) : ℝ)) E) 1 := by
    ext z
    constructor
    · intro hz v hv h0 r hr hzr
      have h := hz v hv h0 (r / N) (div_nonneg hr hN'.le) fun k => by
        refine le_trans (le_of_eq ?_) (hzr k)
        field_simp
      refine le_trans (le_of_eq ?_) h
      field_simp
    · intro hz v hv h0 r hr hzr
      have h := hz v hv h0 (N * r) (mul_nonneg hN'.le hr) fun k => by
        refine le_trans (le_of_eq ?_) (hzr k)
        ring
      refine le_trans (le_of_eq ?_) h
      ring
  rw [mul_one] at hlev
  rw [hweights, hlev]
  exact hmem.2 i

private theorem logSpecialStepC2_nY_pos {a N : ℕ} {w : Fin a → ℚ} {nY : Fin a → ℕ} (hN : 0 < N)
    (hw : ∀ j, w j = (nY j : ℚ) / N) (hpos : ∀ j, 0 < w j) (j : Fin a) : 0 < nY j := by
  have h := hpos j
  rw [hw j] at h
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  exact_mod_cast (div_pos_iff_of_pos_right hNq).1 h

private theorem logSpecialStepC2_systemInv_rename {Ng : ℕ} (g : Gauge Ng) {A : Type u} [CommRing A]
    [Nontrivial A] {σ σ' ι : Type} (ρ : σ ≃ σ') (G : MonicSystem (MvPowerSeries σ A) ι) :
    logSystemInv g (G.map (MvPowerSeries.renameEquiv A ρ).toRingEquiv.toRingHom) =
      logSystemInv g G := by
  unfold logSystemInv
  set R := (MvPowerSeries.renameEquiv A ρ).toRingEquiv with hR
  apply le_antisymm
  · refine le_iInf fun κ => le_iInf fun hκ => le_iInf fun τ => le_iInf fun hτ => le_iInf fun Φ => ?_
    refine iInf_le_of_le κ (iInf_le_of_le hκ (iInf_le_of_le τ (iInf_le_of_le hτ
      (iInf_le_of_le (R.symm.trans Φ) (le_of_eq ?_)))))
    rw [MonicSystem.map_map, show (R.symm.trans Φ).toRingHom.comp R.toRingHom = Φ.toRingHom from
      RingHom.ext fun z => by simp]
  · refine le_iInf fun κ => le_iInf fun hκ => le_iInf fun τ => le_iInf fun hτ => le_iInf fun Φ => ?_
    refine iInf_le_of_le κ (iInf_le_of_le hκ (iInf_le_of_le τ (iInf_le_of_le hτ
      (iInf_le_of_le (R.trans Φ) (le_of_eq ?_)))))
    rw [MonicSystem.map_map]
    rfl

private theorem logSpecialStepC2_coe_comm {A B : Type u} [CommRing A] [CommRing B] {σ σ' : Type}
    (β : A →+* B) (ρ : σ ≃ σ') :
    ((MvPowerSeries.renameEquiv B ρ).toRingEquiv.toRingHom.comp
        (MvPowerSeries.map β)).comp MvPolynomial.coeToMvPowerSeries.ringHom =
      MvPolynomial.coeToMvPowerSeries.ringHom.comp
        ((MvPolynomial.rename ρ).toRingHom.comp (MvPolynomial.map β)) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
  · simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  · simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]

private theorem logSpecialStepC2_extNat_pos_iff (y : Ideal D) {n : Fin (logSupportIn e y).card → ℕ}
    (hn : ∀ k, 0 < n k) (j : Fin s) : 0 < logExtendByZeroNat e y n j ↔ e j ∈ y := by
  by_cases hj : j ∈ logSupportIn e y
  · simp only [logExtendByZeroNat, dif_pos hj, hn, true_iff]
    simpa [logSupportIn] using hj
  · simp only [logExtendByZeroNat, dif_neg hj, lt_irrefl, false_iff]
    simpa [logSupportIn] using hj

private theorem logSpecialStepC2_ext_div (y : Ideal D) {ε : Fin (logSupportIn e y).card → ℚ}
    {N : ℕ} {n : Fin (logSupportIn e y).card → ℕ} (hεN : ∀ k, (ε k : ℝ) = (n k : ℝ) / N)
    (j : Fin s) :
    logExtendByZero e y (fun k => (ε k : ℝ)) j = (logExtendByZeroNat e y n j : ℝ) / N := by
  simp only [logExtendByZero, logExtendByZeroNat]
  split_ifs
  · exact hεN _
  · simp

private theorem logSpecialStepC2_pStar_span [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1 ∨ (y = logPStar D e g g ∧ logEpStar D e g g ≠ 0))
    (hμ : logMu (logCompletion (Localization.AtPrime y)) (logSubFamily e y) = logMu D e)
    (hc : logInv1 (logCompletion (Localization.AtPrime y)) (logSubFamily e y) g = logInv1 D e g)
    {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w)
    (hopt : ∀ (m' a' f' : ℕ) (x' : Fin m' → D) (Y' : Fin a' → D) (u' : Fin f' → D)
      (w' : Fin a' → ℚ), IsLogGermLift (e := e) g x' Y' u' w' →
        logOmega (e := e) x' Y' w' ⊆ logOmega (e := e) x Y w)
    (hP : y = logPStar D e g g) :
    y = Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, e j ∈ y ∧ z = e j}) := by
  obtain ⟨hstar, -, -⟩ := logEpStar_spec g (hg _ hD.le_residueChar) hD
  obtain ⟨m', a', f', x', Y', u₁, w', hL', hmem'⟩ := hstar
  have hεL := hopt m' a' f' x' Y' u₁ w' hL' hmem'
  have hPeq := (logDIdeal_eq g (hg _ hD.le_residueChar) hD hL hεL).2
  rw [← hP] at hPeq
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [hPeq]
    refine Ideal.span_mono ?_
    rintro z ((hz | hz) | ⟨j, hj, rfl⟩)
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr hz)
    · refine Or.inr ⟨j, ?_, rfl⟩
      rw [hPeq]
      exact Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩)
  · refine Ideal.span_le.2 ?_
    rintro z ((hz | hz) | ⟨j, hj, rfl⟩)
    · rw [hPeq]; exact Ideal.subset_span (Or.inl (Or.inl hz))
    · rw [hPeq]; exact Ideal.subset_span (Or.inl (Or.inr hz))
    · exact hj

private theorem logSpecialStepC2_prod_X_pow {A : Type u} [CommRing A] {a : ℕ} (b : Fin a →₀ ℕ) :
    ∏ j, (MvPowerSeries.X j : MvPowerSeries (Fin a) A) ^ b j = MvPowerSeries.monomial b 1 := by
  rw [← MvPolynomial.coe_monomial, ← MvPolynomial.prod_X_pow_eq_monomial]
  rw [← Finsupp.prod, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [show ((∏ j, (MvPolynomial.X j) ^ b j : MvPolynomial (Fin a) A) : MvPowerSeries (Fin a) A) =
      MvPolynomial.coeToMvPowerSeries.ringHom (∏ j, (MvPolynomial.X j) ^ b j) from rfl, map_prod]
  simp only [map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]

private theorem logSpecialStepC2_restrict_mem {m a : ℕ} {w : Fin a → ℚ} {x : Fin m → D}
    {Y : Fin a → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hN : 0 < N)
    (hw : ∀ j, w j = (nY j : ℚ) / N) (l : ℕ)
    (P : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (hP : ∀ b ∈ P.support, ∑ j, b (Sum.inl j) * nY j +
      ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * nE j.1 = l * N) :
    logConeRestrict x Y e N nY nE P ∈ logSeriesIdeal w l := by
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun b hb => ?_
  have hb' := hP b hb
  simp only [logConeRestrict, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  by_cases hz : ∀ j, b (Sum.inr j) = 0
  · simp only [hz, pow_zero, Finset.prod_const_one, mul_one]
    apply Ideal.mul_mem_left
    apply Ideal.subset_span
    refine ⟨Finsupp.equivFunOnFinite.symm fun j => b (Sum.inl j), ?_, ?_⟩
    · have hsum : ∑ j, b (Sum.inl j) * nY j = l * N := by simpa [hz] using hb'
      have hsumR : ∑ j, ((b (Sum.inl j) : ℕ) : ℝ) * (nY j : ℝ) = (l : ℝ) * N := by
        exact_mod_cast hsum
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have key : ∑ j, (((Finsupp.equivFunOnFinite.symm fun j => b (Sum.inl j)) j : ℕ) : ℝ) *
          ((w j : ℚ) : ℝ) = l := by
        simp only [Finsupp.coe_equivFunOnFinite_symm, hw, Rat.cast_div, Rat.cast_natCast]
        simp_rw [mul_div_assoc']
        rw [← Finset.sum_div, hsumR, mul_div_assoc, div_self hN'.ne', mul_one]
      exact key.ge
    · rw [← logSpecialStepC2_prod_X_pow]
      rfl
  · push Not at hz
    obtain ⟨j, hj⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj]), mul_zero, mul_zero]
    exact Ideal.zero_mem _

theorem logSpecialStep_solvable [IsNoetherianRing D] [NeZero N₀] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y)
    (hy : ringKrullDim (D ⧸ y) = 1 ∨ (y = logPStar D e g g ∧ logEpStar D e g g ≠ 0))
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
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) u' w)
    (ε : Fin (logSupportIn e y).card → ℚ) (hε : ∀ k, 0 < ε k)
    (hτ : logTau (logCompletion (Localization.AtPrime y)) (logSubFamily e y)
      (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) w (fun k => (ε k : ℝ)) = 1)
    (hexp : ∃ q, LogExposes (e := logSubFamily e y)
      (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) w (fun k => (ε k : ℝ)) q)
    (hsol : IsLogSolvableAt (e := logSubFamily e y) g
      (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) w (fun k => (ε k : ℝ))) :
    ∃ (m' a' f'' : ℕ) (x' : Fin m' → D) (Y' : Fin a' → D) (u'' : Fin f'' → D) (w' : Fin a' → ℚ)
      (t : ℝ), IsLogGermLift (e := e) g x' Y' u'' w' ∧ 1 < t ∧
        t⁻¹ • logExtendByZero e y (fun k => (ε k : ℝ)) ∈ logOmega (e := e) x' Y' w' := by
  have hgp := hg _ hD.le_residueChar
  have hDy := logSpecial_isLogGerm hD y hJ
  have hεpos : ∀ k, 0 < (ε k : ℝ) := fun k => by exact_mod_cast hε k

  have hmemY := (logTau_one_le_iff g hDy hLy hεpos).2 hτ.ge
  have hmemD := logSpecialStep_omega_rat g hg hD y hJ hy hμ hc hL hopt u' hLy ε hε hmemY

  obtain ⟨N, nY, n, hN, hwN, hεN, hDomY, Fy, hFy, hsolFy⟩ := hsol
  have hn : ∀ k, 0 < n k := fun k => by
    have h : (0 : ℝ) < (n k : ℝ) / N := by
      have h2 := hεN k
      simp only at h2
      rw [← h2]
      exact hεpos k
    exact_mod_cast (div_pos_iff_of_pos_right (by exact_mod_cast hN : (0 : ℝ) < N)).1 h
  have hnY := logSpecialStepC2_nY_pos hN hwN fun j => (hL.2.2.1 j).1
  set nE := logExtendByZeroNat e y n with hnE
  have hEN := logSpecialStepC2_ext_div y (ε := ε) hεN
  obtain ⟨j₀, hj₀⟩ := hJ
  have hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE :=
    { germ := hD
      preLift := hL.isLogPreLift g hD
      N_pos := hN
      nY_pos := hnY
      mem := logSpecialStepC2_level hN hwN hEN hmemD
      allowed := Or.inl ⟨j₀, (logSpecialStepC2_extNat_pos_iff y hn j₀).2 hj₀⟩
      lift := hL
      w_eq := hwN }
  have hcard : 0 < (logSupportIn e y).card :=
    Finset.card_pos.2 ⟨j₀, by simpa [logSupportIn] using hj₀⟩
  have hSy : IsLogConeData (e := logSubFamily e y) p₀ N₀ (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) u' N nY n :=
    { germ := hDy
      preLift := hLy.isLogPreLift g hDy
      N_pos := hN
      nY_pos := hnY
      mem := logSpecialStepC2_level hN hwN hεN hmemY
      allowed := Or.inl ⟨⟨0, hcard⟩, hn _⟩ }

  have : (RingHom.ker (algebraMap D (logGr x Y e N nY nE))).IsPrime :=
    (logConeBase_equiv hS.toIsLogConeData).1
  obtain ⟨F, hF, -, hhom, -⟩ := logCone_exists_system hS.toIsLogConeData
  obtain ⟨β, ρ, -, hβ, -, -, hmap⟩ :=
    logSpecialCone_map hD y ⟨j₀, hj₀⟩ u' nY n hn hS.toIsLogConeData hSy
  have hFy := (hmap F Fy hF hFy).1

  have hy' : ringKrullDim (D ⧸ y) = 1 ∨
      y = Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, e j ∈ y ∧ z = e j}) := by
    rcases id hy with h1 | ⟨hP, -⟩
    · exact Or.inl h1
    · exact Or.inr (logSpecialStepC2_pStar_span g hg hD y ⟨j₀, hj₀⟩ hy hμ hc hL hopt hP)
  have hcardσ : Fintype.card (LogConeVar a nE) ≤ a + (logSupportIn e y).card := by
    have hset : (Finset.univ.filter fun j => 0 < nE j) = logSupportIn e y := by
      ext j
      simp only [logSupportIn, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (logSpecialStepC2_extNat_pos_iff y hn j : 0 < nE j ↔ e j ∈ y)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype, hset]
  have hT := logSpecialCone_transfer g hg hD y ⟨j₀, hj₀⟩ u' nY n hn hS.toIsLogConeData hSy hy' β hβ
    hcardσ (F.map MvPolynomial.coeToMvPowerSeries.ringHom)
  have hcomm : ((F.map MvPolynomial.coeToMvPowerSeries.ringHom).map (MvPowerSeries.map β)).map
      (MvPowerSeries.renameEquiv _ ρ).toRingEquiv.toRingHom =
      Fy.map MvPolynomial.coeToMvPowerSeries.ringHom := by
    have e1 : ((F.map MvPolynomial.coeToMvPowerSeries.ringHom).map (MvPowerSeries.map β)).map
        (MvPowerSeries.renameEquiv _ ρ).toRingEquiv.toRingHom =
        F.map (((MvPowerSeries.renameEquiv _ ρ).toRingEquiv.toRingHom.comp (MvPowerSeries.map β)).comp
          MvPolynomial.coeToMvPowerSeries.ringHom) := by
      rw [MonicSystem.map_map, MonicSystem.map_map]
    have e2 := congrArg F.map (logSpecialStepC2_coe_comm β ρ)
    have e3 := (MonicSystem.map_map F ((MvPolynomial.rename ρ).toRingHom.comp (MvPolynomial.map β))
      MvPolynomial.coeToMvPowerSeries.ringHom).symm
    have e4 := congrArg (fun G => MonicSystem.map G MvPolynomial.coeToMvPowerSeries.ringHom) hFy.symm
    exact e1.trans (e2.trans (e3.trans e4))
  have hsolF : logSystemInv g (F.map MvPolynomial.coeToMvPowerSeries.ringHom) ≤ logInv1 D e g := by
    refine hT.trans ?_
    calc logSystemInv g ((F.map MvPolynomial.coeToMvPowerSeries.ringHom).map (MvPowerSeries.map β))
        = logSystemInv g (((F.map MvPolynomial.coeToMvPowerSeries.ringHom).map
            (MvPowerSeries.map β)).map (MvPowerSeries.renameEquiv _ ρ).toRingEquiv.toRingHom) :=
          (logSpecialStepC2_systemInv_rename g ρ _).symm
      _ = logSystemInv g (Fy.map MvPolynomial.coeToMvPowerSeries.ringHom) := congrArg (logSystemInv g) hcomm
      _ ≤ _ := hsolFy
      _ = logInv1 D e g := hc

  have hoptF : logSystemInv g (F.map (logConeRestrict x Y e N nY nE)) =
      ENNReal.ofReal (g.psi fun j => (w j : ℝ)) := by
    refine logCone_restrict_inv_of_supp g hS rfl hgp hF ?_
    have hfam : (fun j => if 0 < nE j then e j else 0) = fun j => if e j ∈ y then e j else 0 :=
      funext fun j => by simp only [hnE, logSpecialStepC2_extNat_pos_iff y hn j]
    rw [hfam, logSpecial_inv1J_eq g hg hD y ⟨j₀, hj₀⟩ hy hμ hc]
    exact hL.2.2.2.1.symm
  have hadm : ∀ i l, 1 ≤ l → l ≤ F.deg →
      ((F.map (logConeRestrict x Y e N nY nE)).f i).coeff (F.deg - l) ∈ logSeriesIdeal w l := by
    intro i l _ hl
    rw [MonicSystem.map_f, Polynomial.coeff_map]
    exact logSpecialStepC2_restrict_mem hN hwN l _ fun b hb => hhom i l b hl hb
  obtain ⟨c, h, -, -, hLift, ⟨t, ht, htmem⟩, -⟩ :=
    logSolve g hS rfl hgp F hF hsolF hoptF hadm
  refine ⟨m, a, f, x - c, Y + h, u, w, t, hLift, ht, ?_⟩
  convert htmem using 1
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, hEN j]
  ring

private theorem logSpecialStepSpst3c_height_add_dim_le {R : Type*} [CommRing R] (q : Ideal R)
    [q.IsPrime] : (q.height : WithBot ℕ∞) + ringKrullDim (R ⧸ q) ≤ ringKrullDim R := by
  let P : PrimeSpectrum R := ⟨q, inferInstance⟩
  have h1 : q.height = Order.height P := PrimeSpectrum.height_eq_orderHeight P
  have hZ : PrimeSpectrum.zeroLocus (q : Set R) = Set.Ici P := by
    ext Q
    simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici, ← PrimeSpectrum.asIdeal_le_asIdeal,
      SetLike.coe_subset_coe]
    rfl
  have h2 : ringKrullDim (R ⧸ q) = Order.coheight P := by
    rw [ringKrullDim_quotient, hZ, Order.coheight_eq_krullDim_Ici]
  rw [h1, h2]
  have : Nonempty (PrimeSpectrum R) := ⟨P⟩
  rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact_mod_cast le_iSup (fun a => Order.height a + Order.coheight a) P

private theorem logSpecialStepSpst3c_quot_regular {R : Type*} [CommRing R] {P y : Ideal R}
    [P.IsPrime] [y.IsPrime] (hPy : P ≤ y) [IsRegularRing (R ⧸ P)] :
    IsRegularLocalRing (Localization.AtPrime y ⧸ P.map (algebraMap R (Localization.AtPrime y))) := by
  set yb : Ideal (R ⧸ P) := y.map (Ideal.Quotient.mk P) with hyb
  have hker : RingHom.ker (Ideal.Quotient.mk P) ≤ y := by rw [Ideal.mk_ker]; exact hPy
  have hyb' : yb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hmem : ∀ a : R, Ideal.Quotient.mk P a ∈ yb ↔ a ∈ y := fun a => by
    rw [hyb, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨b, hb, hba⟩
      have : b - a ∈ P := Ideal.Quotient.eq.1 hba
      have := hPy this
      have hab : a = b - (b - a) := by ring
      rw [hab]
      exact y.sub_mem hb this
    · intro ha
      exact ⟨a, ha, rfl⟩
  have hM : Algebra.algebraMapSubmonoid (R ⧸ P) y.primeCompl = yb.primeCompl := by
    ext z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    constructor
    · rintro ⟨b, hb, hba⟩
      change Ideal.Quotient.mk P a ∉ yb
      rw [← hba]
      change Ideal.Quotient.mk P b ∉ yb
      rw [hmem]
      exact hb
    · intro ha
      have ha' : a ∉ y := fun h => ha ((hmem a).2 h)
      exact ⟨a, ha', rfl⟩
  have hloc : IsLocalization yb.primeCompl
      (Localization.AtPrime y ⧸ P.map (algebraMap R (Localization.AtPrime y))) := by
    rw [← hM]
    infer_instance
  let φ := IsLocalization.algEquiv yb.primeCompl
    (Localization.AtPrime y ⧸ P.map (algebraMap R (Localization.AtPrime y)))
    (Localization.AtPrime yb)
  exact IsRegularLocalRing.of_ringEquiv φ.symm.toRingEquiv

private theorem logSpecialStepSpst3c_isRegularRing_quot (hD : IsLogGerm D e p₀ N₀) (P : Ideal D)
    [P.IsPrime] [hreg : IsRegularLocalRing (D ⧸ P)]
    (hp : ((ringChar (ResidueField D) : ℕ) : D) ∈ P) : IsRegularRing (D ⧸ P) := by
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  set p := ringChar (ResidueField D) with hpdef
  have hpp : p.Prime := hD.prime_residueChar
  have : Fact p.Prime := ⟨hpp⟩
  have hP : P ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
  have : IsAdicComplete (maximalIdeal (D ⧸ P)) (D ⧸ P) := sepFinite_quotient_isAdicComplete P hP
  have h0 : ((p : ℕ) : D ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  have : CharP (D ⧸ P) p := (CharP.charP_iff_prime_eq_zero hpp).2 h0
  have : CharP (ResidueField (D ⧸ P)) p := by
    refine (CharP.charP_iff_prime_eq_zero hpp).2 ?_
    rw [← map_natCast (residue (D ⧸ P)), h0, map_zero]
  obtain ⟨n, -, ⟨φ⟩⟩ := exists_ringEquiv_mvPowerSeries_of_isRegularLocalRing (p := p) (D ⧸ P)
  have : IsRegularRing (MvPowerSeries (Fin n) (ResidueField (D ⧸ P))) :=
    mvPowerSeries_isRegularRing (Fin n)
  exact IsRegularRing.of_ringEquiv φ

private theorem logSpecialStepSpst3c_dim_quot_eq {R : Type*} [CommRing R] {I J : Ideal R}
    (hIJ : I ≤ J) (hJ : J ≤ I.radical) : ringKrullDim (R ⧸ I) = ringKrullDim (R ⧸ J) := by
  have hZ : PrimeSpectrum.zeroLocus (I : Set R) = PrimeSpectrum.zeroLocus (J : Set R) := by
    ext Q
    simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    constructor
    · intro h
      exact hJ.trans ((Ideal.IsPrime.radical_le_iff Q.isPrime).2 h)
    · intro h
      exact hIJ.trans h
  rw [ringKrullDim_quotient, ringKrullDim_quotient, hZ]

private theorem logSpecialStepSpst3c_height_map_le {R : Type*} [CommRing R] {P₀ P : Ideal R}
    [P.IsPrime] (h : P₀ ≤ P) : (P.map (Ideal.Quotient.mk P₀)).height ≤ P.height := by
  have hker : RingHom.ker (Ideal.Quotient.mk P₀) ≤ P := by rw [Ideal.mk_ker]; exact h
  have hp : (P.map (Ideal.Quotient.mk P₀)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  let f : PrimeSpectrum (R ⧸ P₀) → PrimeSpectrum R := PrimeSpectrum.comap (Ideal.Quotient.mk P₀)
  have hf : StrictMono f :=
    Monotone.strictMono_of_injective (fun A B hAB => Ideal.comap_mono hAB)
      (PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective)
  have hfP : f ⟨P.map (Ideal.Quotient.mk P₀), hp⟩ = ⟨P, inferInstance⟩ := by
    apply PrimeSpectrum.ext
    change (P.map (Ideal.Quotient.mk P₀)).comap (Ideal.Quotient.mk P₀) = P
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 hker]
  have e1 := PrimeSpectrum.height_eq_orderHeight (⟨P, inferInstance⟩ : PrimeSpectrum R)
  have e2 := PrimeSpectrum.height_eq_orderHeight
    (⟨P.map (Ideal.Quotient.mk P₀), hp⟩ : PrimeSpectrum (R ⧸ P₀))
  have key := Order.height_le_height_apply_of_strictMono f hf ⟨P.map (Ideal.Quotient.mk P₀), hp⟩
  rw [hfP, ← e1, ← e2] at key
  exact key

private theorem logSpecialStepSpst3c_image_e (y : Ideal D) [y.IsPrime] :
    algebraMap D (logCompletion (Localization.AtPrime y)) '' {z | ∃ j, e j ∈ y ∧ z = e j} =
      Set.range (logSubFamily e y) := by
  ext z
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    have hjJ : j ∈ logSupportIn e y := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
    refine ⟨((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, hjJ⟩, ?_⟩
    simp only [logSubFamily]
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  · rintro ⟨k, rfl⟩
    refine ⟨e ((logSupportIn e y).orderEmbOfFin rfl k), ⟨_, ?_, rfl⟩, rfl⟩
    exact (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (logSupportIn e y) rfl k)).2

theorem logSpecialStep_preLift [IsNoetherianRing D] {N : ℕ} (g : Gauge N)
    (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime] (hJ : ∃ j, e j ∈ y)
    {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e) g x Y u w) (hY : ∀ j, Y j ∈ y) {M : ℕ} (hM : 0 < M)
    (hMΩ : (fun j => if e j ∈ y then (M : ℝ) else 0) ∈ logOmega (e := e) x Y w) :
    (∀ i, x i ∈ y) ∧ ∃ (f' : ℕ) (u' : Fin f' → logCompletion (Localization.AtPrime y)),
      Ideal.span (Set.range (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) ∪
          Set.range (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) ∪
          Set.range u' ∪ Set.range (logSubFamily e y)) =
        maximalIdeal (logCompletion (Localization.AtPrime y)) ∧
      ringKrullDim (logCompletion (Localization.AtPrime y)) =
        ((a + f' + (logSupportIn e y).card : ℕ) : WithBot ℕ∞) := by
  classical
  set εM : Fin s → ℝ := fun j => if e j ∈ y then (M : ℝ) else 0 with hεM
  have hsel : ∀ j, 0 < εM j ↔ e j ∈ y := fun j => by
    by_cases h : e j ∈ y
    · simp only [hεM, if_pos h, h, iff_true]
      exact_mod_cast hM
    · simp [hεM, h]
  have hE : {z | ∃ j, 0 < εM j ∧ z = e j} = {z | ∃ j, e j ∈ y ∧ z = e j} := by
    ext z
    simp only [Set.mem_ofPred_eq, hsel]
  obtain ⟨hrad, hprime, hreg, -, hheight⟩ := logOmega_centre_isPrime g hD hL hMΩ
  rw [hE] at hrad hprime hreg hheight
  set E : Set D := {z | ∃ j, e j ∈ y ∧ z = e j} with hEdef
  set P : Ideal D := Ideal.span (Set.range x ∪ Set.range Y ∪ E) with hPdef
  have hYE : Ideal.span (Set.range Y ∪ E) ≤ y := by
    rw [Ideal.span_le]
    rintro z (⟨j, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact hY j
    · exact hj
  have hPy : P ≤ y := by
    rw [hrad]
    exact (Ideal.IsPrime.radical_le_iff inferInstance).2 hYE
  have hx : ∀ i, x i ∈ y := fun i => hPy (Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
  refine ⟨hx, ?_⟩

  have hp : ((ringChar (ResidueField D) : ℕ) : D) ∈ P := by
    obtain ⟨j₀, hj₀⟩ := hJ
    have hej : e j₀ ∈ P := Ideal.subset_span (Or.inr ⟨j₀, hj₀, rfl⟩)
    rcases hD.vertical with h0 | ⟨-, hv⟩
    · rw [h0]
      exact P.zero_mem
    · exact (Ideal.span_singleton_le_iff_mem P).2 hej (hv j₀)
  have : P.IsPrime := hprime
  have : IsRegularLocalRing (D ⧸ P) := hreg
  have : IsRegularRing (D ⧸ P) := logSpecialStepSpst3c_isRegularRing_quot hD P hp
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  set L := Localization.AtPrime y with hLdef
  set φL := algebraMap D L with hφL
  set PL : Ideal L := P.map φL with hPL
  have hdisj : Disjoint (y.primeCompl : Set D) (P : Set D) := by
    rw [Set.disjoint_left]
    intro z hz hzP
    exact hz (hPy hzP)
  have hPLp : PL.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint y.primeCompl L P hprime hdisj
  have hregq : IsRegularLocalRing (L ⧸ PL) := logSpecialStepSpst3c_quot_regular hPy
  obtain ⟨n, tb, hdimq, hspanq⟩ :=
    LargeCharacteristic.IsRegularLocalRing.exists_span_eq_maximalIdeal (L ⧸ PL)
  choose t ht using fun i => Ideal.Quotient.mk_surjective (I := PL) (tb i)
  have hPLm : PL ≤ maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hPy
  have hmaxq : maximalIdeal (L ⧸ PL) = (maximalIdeal L).map (Ideal.Quotient.mk PL) :=
    (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have h1 : (maximalIdeal L).map (Ideal.Quotient.mk PL) =
      (Ideal.span (Set.range t)).map (Ideal.Quotient.mk PL) := by
    rw [← hmaxq, ← hspanq, Ideal.map_span, ← Set.range_comp]
    congr 1
    ext z
    simp only [Set.mem_range, Function.comp_apply, ht]
  have hmL : maximalIdeal L = Ideal.span (Set.range t) ⊔ PL := by
    have h2 := congrArg (Ideal.comap (Ideal.Quotient.mk PL)) h1
    rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.2 hPLm] at h2

  set Dy := logCompletion L with hDy
  set ι := algebraMap L Dy with hι
  set g' := algebraMap D Dy with hg'
  have hgcomp : g' = ι.comp φL := IsScalarTower.algebraMap_eq D L Dy
  have hmD : maximalIdeal Dy = (maximalIdeal L).map ι := AdicCompletion.maximalIdeal_eq_map
  refine ⟨n, fun i => ι (t i), ?_, ?_⟩
  · have hset : g' '' (Set.range x ∪ Set.range Y ∪ E) =
        Set.range (fun i => g' (x i)) ∪ Set.range (fun j => g' (Y j)) ∪
          Set.range (logSubFamily e y) := by
      rw [Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp,
        logSpecialStepSpst3c_image_e]
      rfl
    have hmap : (maximalIdeal L).map ι = (Ideal.span (Set.range t) ⊔ PL).map ι :=
      congrArg (Ideal.map ι) hmL
    rw [hmD, hmap, Ideal.map_sup, Ideal.map_span, hPL, Ideal.map_map, ← hgcomp, hPdef,
      Ideal.map_span, hset, Set.union_right_comm _ (Set.range fun i => ι (t i)),
      Ideal.span_union _ (Set.range fun i => ι (t i)), sup_comm, ← Set.range_comp]
    rfl
  · have hdimDy : ringKrullDim Dy = ringKrullDim L :=
      LargeCharacteristic.Excellent.completionFacts_ringKrullDim L
    rw [hdimDy]
    set k := (logSupportIn e y).card with hk

    have hPLh : PL.height = P.height := IsLocalization.height_map_of_disjoint y.primeCompl P hdisj
    obtain ⟨P₀, hP₀, hP₀P⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal D)) (J := P) bot_le
    have hhP₀ := hheight P₀ hP₀
    have hcard : (Finset.univ.filter fun j => 0 < εM j).card = k := by
      rw [hk]
      congr 1
      ext j
      simp only [logSupportIn, Finset.mem_filter, Finset.mem_univ, true_and, hsel]
    rw [hcard] at hhP₀
    have hPh : ((a + k : ℕ) : ℕ∞) ≤ P.height := by
      rw [← hhP₀]
      exact logSpecialStepSpst3c_height_map_le hP₀P
    have hlow := logSpecialStepSpst3c_height_add_dim_le PL
    rw [hPLh, hdimq] at hlow
    have hlow' : (((a + k : ℕ) : ℕ∞) : WithBot ℕ∞) + (n : WithBot ℕ∞) ≤ ringKrullDim L :=
      le_trans (add_le_add (WithBot.coe_le_coe.2 hPh) le_rfl) hlow

    set I : Ideal L := Ideal.span (φL '' (Set.range Y ∪ E)) with hIdef
    have hIPL : I ≤ PL := by
      rw [hIdef, hPL, hPdef, Ideal.map_span]
      refine Ideal.span_mono (Set.image_mono ?_)
      rintro z (hz | hz)
      · exact Or.inl (Or.inr hz)
      · exact Or.inr hz
    have hPLrad : PL ≤ I.radical := by
      rw [hPL, hrad, hIdef, ← Ideal.map_span]
      exact Ideal.map_radical_le _
    have hdimI : ringKrullDim (L ⧸ I) = ringKrullDim (L ⧸ PL) :=
      logSpecialStepSpst3c_dim_quot_eq hIPL hPLrad
    have hup := height_le_ringKrullDim_quotient_add_spanFinrank (p := maximalIdeal L)
      (hIPL.trans hPLm)
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hdimI, hdimq] at hup
    have hEfin : E = e '' ((logSupportIn e y : Finset (Fin s)) : Set (Fin s)) := by
      ext z
      simp only [hEdef, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, logSupportIn,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
    have hfin : (Set.range Y ∪ E).Finite := by
      rw [hEfin]
      exact (Set.finite_range Y).union ((Finset.finite_toSet _).image e)
    have hncard : (φL '' (Set.range Y ∪ E)).ncard ≤ a + k := by
      refine (Set.ncard_image_le hfin).trans ((Set.ncard_union_le _ _).trans ?_)
      refine add_le_add ?_ ?_
      · rw [← Set.image_univ]
        refine (Set.ncard_image_le Set.finite_univ).trans ?_
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      · rw [hEfin, hk]
        refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
        rw [Set.ncard_coe_finset]
    have hsf : I.spanFinrank ≤ a + k :=
      (Submodule.spanFinrank_span_le_ncard_of_finite (hfin.image _)).trans hncard
    have hup' : ringKrullDim L ≤ (n : WithBot ℕ∞) + ((a + k : ℕ) : WithBot ℕ∞) :=
      hup.trans (add_le_add le_rfl (by exact_mod_cast hsf))
    apply le_antisymm
    · rw [show a + n + k = n + (a + k) by omega]
      push_cast at hup' ⊢
      exact hup'
    · rw [show a + n + k = (a + k) + n by omega]
      push_cast at hlow' ⊢
      exact hlow'

theorem logSpecialStep_stratumLevel [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D)
    [y.IsPrime] (hJ : ∃ j, e j ∈ y) {m a : ℕ} {x : Fin m → D} {Y : Fin a → D} {w : Fin a → ℚ}
    (hw : ∀ j, 0 ≤ w j) {M : ℕ}
    (hMΩ : (fun j => if e j ∈ y then (M : ℝ) else 0) ∈ logOmega (e := e) x Y w) (i : Fin m) :
    logStratumMk (logCompletion (Localization.AtPrime y)) (logSubFamily e y)
        (algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) ∈
      valuativeLevel (fun j => logStratumMk (logCompletion (Localization.AtPrime y))
        (logSubFamily e y) (algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)))
        (fun j => (w j : ℝ)) 1 := by
  have hred : IsReduced D := hD.isReduced
  have h1 := logSpecialStepNc_level_of_omega hred hw y M hMΩ i
  have hDy := logSpecial_isLogGerm hD y hJ
  have := hDy.isNoetherianRing
  set Dy := logCompletion (Localization.AtPrime y) with hDydef
  set S := logStratum Dy (logSubFamily e y) with hSdef
  have hSred : IsReduced S :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  set I := logSpecialIdeal e y with hIdef
  set ψ : D →+* S := (logStratumMk Dy (logSubFamily e y)).comp (algebraMap D Dy) with hψ
  have hψe : ∀ j, e j ∈ y → ψ (e j) = 0 := by
    intro j hj
    show Ideal.Quotient.mk _ (algebraMap D Dy (e j)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.le_radical (Ideal.subset_span ?_)
    rw [← logSpecialStepSpst3c_image_e (e := e) y]
    exact ⟨e j, ⟨j, hj, rfl⟩, rfl⟩
  have hI : ∀ z ∈ I, ψ z = 0 := by
    intro z hz
    obtain ⟨k, hk⟩ := hz
    have hspan : Ideal.span (e '' {j | e j ∈ y}) ≤ RingHom.ker ψ := by
      rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact hψe j hj
    have h0 : ψ (z ^ k) = 0 := hspan hk
    rw [map_pow] at h0
    exact IsReduced.eq_zero _ ⟨k, h0⟩
  set ρ : D ⧸ I →+* S := Ideal.Quotient.lift I ψ hI with hρ
  have hIred : IsReduced (D ⧸ I) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  set N : ℕ := ∏ j, (w j).den with hNdef
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := Finset.prod_pos fun j _ => (w j).den_pos
    exact_mod_cast this
  have hnn : ∀ j, ∃ n : ℕ, (n : ℝ) = (N : ℝ) * (w j : ℝ) := fun j =>
    logSpecialStepNc_natWeight (w j) (hw j) (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  choose nn hnn using hnn
  have e2 : (fun j => (nn j : ℝ)) = (N : ℝ) • (fun j => (w j : ℝ)) := by
    funext j
    rw [hnn j, Pi.smul_apply, smul_eq_mul]
  have h1' : Ideal.Quotient.mk I (x i) ∈ valuativeLevel (fun j => Ideal.Quotient.mk I (Y j))
      (fun j => (nn j : ℝ)) (N : ℕ) := by
    rw [e2, valuativeLevel_smul_weights _ _ _ hNpos, div_self hNpos.ne']
    exact h1
  obtain ⟨k, c, hk, hc, heq⟩ := (valuativeLevel_iff_equation _ nn N _).1 h1'
  have h2 : ψ (x i) ∈ valuativeLevel (fun j => ψ (Y j)) (fun j => (nn j : ℝ)) (N : ℕ) := by
    refine (valuativeLevel_iff_equation _ nn N _).2 ⟨k, fun l => ρ (c l), hk, fun l => ?_, ?_⟩
    · have hm := logSpecialStepNc_monomial_map ρ (fun j => Ideal.Quotient.mk I (Y j)) nn (l * N)
      have hfun : (fun j => ψ (Y j)) = (fun j => ρ (Ideal.Quotient.mk I (Y j))) := rfl
      rw [hfun, hm]
      exact Ideal.mem_map_of_mem _ (hc l)
    · have := congrArg ρ heq
      simpa [hρ, map_add, map_sum, map_mul, map_pow, Ideal.Quotient.lift_mk] using this
  rw [e2, valuativeLevel_smul_weights _ _ _ hNpos, div_self hNpos.ne'] at h2
  exact h2

end SpecialStepsCore

end LargeCharacteristic.Mixed

end
