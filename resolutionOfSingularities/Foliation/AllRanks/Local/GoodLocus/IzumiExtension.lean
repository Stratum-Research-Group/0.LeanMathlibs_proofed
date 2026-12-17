import Mathlib
import Foliation.AllRanks.Local.GoodLocus.CoefficientBoundFromChart
import Foliation.AllRanks.Local.TerminalCase.SaturationPowerSeries

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing MvPowerSeries CodimOne.PowerSeries

def CohenChartWithKernelExists : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (p : Ideal B) [p.IsMaximal], IsRegularLocalRing (Localization.AtPrime p) →
    ∃ (n : ℕ) (x : Fin n → Localization.AtPrime p)
      (ι : Localization.AtPrime p →ₐ[k] MvPowerSeries (Fin n) k),
      Function.Injective ι ∧ (∀ i, ι (x i) = MvPowerSeries.X i) ∧
      Ideal.span (Set.range x) = maximalIdeal (Localization.AtPrime p) ∧
      ∀ (N : ℕ) (z : Localization.AtPrime p), ι z ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ N →
        z ∈ maximalIdeal (Localization.AtPrime p) ^ N

def IzumiLinearBound : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra k L] [IsScalarTower k B L]
    (p : Ideal B) [p.IsMaximal], IsRegularLocalRing (Localization.AtPrime p) →
    ∀ μ : AddValuation L (WithTop ℤ), Statement.CompleteModels.IsDivisorial k μ → IsCentredAt μ p →
    ∃ C : ℕ, ∀ (b : B) (d : ℕ), algebraMap B (Localization.AtPrime p) b ∉ maximalIdeal (Localization.AtPrime p) ^ (d + 1) →
      μ (algebraMap B L b) ≤ (((C * (d + 1) : ℕ) : ℤ) : WithTop ℤ)

section Abs

variable {k O : Type*} [Field k] [CommRing O] [IsLocalRing O] [Algebra k O] {n : ℕ}

theorem le_addValuation_of_mem_maximalIdeal_pow (ν : AddValuation O (WithTop ℤ)) (h0 : ∀ z, 0 ≤ ν z) (h1 : ∀ z ∈ maximalIdeal O, 0 < ν z)
    (N : ℕ) : ∀ z ∈ maximalIdeal O ^ N, ((N : ℤ) : WithTop ℤ) ≤ ν z := by
  induction N with
  | zero => intro z _; simpa using h0 z
  | succ N ih =>
    intro z hz
    rw [pow_succ'] at hz
    refine Submodule.mul_induction_on hz (fun r hr s hs => ?_) (fun a b ha hb => ?_)
    · rw [AddValuation.map_mul]
      have e : (((N + 1 : ℕ) : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) + ((N : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_add]; congr 1; push_cast; ring
      rw [e]; exact add_le_add (withTopInt_one_le_of_pos (h1 r hr)) (ih s hs)
    · exact le_trans (le_min ha hb) (AddValuation.map_add _ _ _)

theorem exists_not_mem_maximalIdeal_pow_succ (f : MvPowerSeries (Fin n) k) (hf : f ≠ 0) :
    ∃ d : ℕ, f ∉ maximalIdeal (MvPowerSeries (Fin n) k) ^ (d + 1) := by
  by_contra h
  push Not at h
  apply hf
  refine CodimOne.Local.eq_of_forall_sub_mem_varsIdeal_pow fun N => ?_
  rw [sub_zero, CodimOne.Local.varsIdeal_eq_maximalIdeal]
  exact Ideal.pow_le_pow_right (Nat.le_succ N) (h N)

variable (ι : O →ₐ[k] MvPowerSeries (Fin n) k) (x : Fin n → O) (hx : ∀ i, ι (x i) = X i)
  (hspan : Ideal.span (Set.range x) = maximalIdeal O)

include hx hspan in
theorem chartMap_mem_maximalIdeal_pow {z : O} {N : ℕ} (hz : z ∈ maximalIdeal O ^ N) :
    ι z ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ N := by
  have hm : Ideal.map ι.toRingHom (maximalIdeal O) ≤ maximalIdeal (MvPowerSeries (Fin n) k) := by
    rw [← hspan, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    show ι (x i) ∈ _
    rw [hx]; exact (TerminalCase.mem_maximalIdeal_iff_constantCoeff_eq_zero _).2 (constantCoeff_X i)
  have h1 : ι.toRingHom z ∈ Ideal.map ι.toRingHom (maximalIdeal O ^ N) := Ideal.mem_map_of_mem _ hz
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono hm N h1

end Abs

section Muh

variable {k O : Type*} [Field k] [CommRing O] [IsLocalRing O] [Algebra k O] {n : ℕ}
  (ι : O →ₐ[k] MvPowerSeries (Fin n) k) (x : Fin n → O) (hx : ∀ i, ι (x i) = X i)
  (hspan : Ideal.span (Set.range x) = maximalIdeal O) (hinj : Function.Injective ι)
  (hker : ∀ (N : ℕ) (z : O), ι z ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ N → z ∈ maximalIdeal O ^ N)
  (ν : AddValuation O (WithTop ℤ)) (h0 : ∀ z, 0 ≤ ν z) (h1 : ∀ z ∈ maximalIdeal O, 0 < ν z)
  (C : ℕ) (hC1 : 1 ≤ C)
  (hC : ∀ (z : O) (d : ℕ), z ∉ maximalIdeal O ^ (d + 1) → ν z ≤ (((C * (d + 1) : ℕ) : ℤ) : WithTop ℤ))

include hx hspan in
theorem not_mem_pow_succ_of_approx (f : MvPowerSeries (Fin n) k) (d : ℕ)
    (hf : f ∉ maximalIdeal (MvPowerSeries (Fin n) k) ^ (d + 1)) (N : ℕ) (z : O) (hN : d + 1 ≤ N)
    (hz : f - ι z ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ N) : z ∉ maximalIdeal O ^ (d + 1) := by
  intro hm
  apply hf
  have h1' := chartMap_mem_maximalIdeal_pow ι x hx hspan hm
  have h2 := Ideal.pow_le_pow_right hN hz
  have := add_mem h2 h1'
  simpa using this

include hx hspan hker h0 h1 hC1 hC in
theorem addValuation_eq_of_approx (f : MvPowerSeries (Fin n) k) (d : ℕ) (hf : f ∉ maximalIdeal (MvPowerSeries (Fin n) k) ^ (d + 1))
    (N N' : ℕ) (z z' : O) (hN : C * (d + 1) < N) (hN' : C * (d + 1) < N')
    (hz : f - ι z ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ N)
    (hz' : f - ι z' ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ N') : ν z = ν z' := by
  have hCd : d + 1 ≤ C * (d + 1) := Nat.le_mul_of_pos_left _ hC1
  have hb := hC z' d (not_mem_pow_succ_of_approx ι x hx hspan f d hf N' z' (by omega) hz')
  have hdiff : z - z' ∈ maximalIdeal O ^ (min N N') := by
    apply hker
    have e : ι (z - z') = (f - ι z') - (f - ι z) := by rw [map_sub]; ring
    rw [e]
    exact sub_mem (Ideal.pow_le_pow_right (min_le_right _ _) hz') (Ideal.pow_le_pow_right (min_le_left _ _) hz)
  have hv := le_addValuation_of_mem_maximalIdeal_pow ν h0 h1 _ _ hdiff
  have hlt : ν z' < ν (z - z') := by
    refine lt_of_le_of_lt hb (lt_of_lt_of_le (WithTop.coe_lt_coe.2 ?_) hv)
    exact_mod_cast (lt_min hN hN')
  have e : z = z' + (z - z') := by ring
  rw [e, AddValuation.map_add_eq_of_lt_left ν hlt]

open Classical in

noncomputable def izumiStableValue (f : MvPowerSeries (Fin n) k) : WithTop ℤ :=
  if hf : f = 0 then ⊤ else
    ν (Classical.choose (exists_chartMap_approx ι x hx f (C * (Classical.choose (exists_not_mem_maximalIdeal_pow_succ f hf) + 1) + 1)))

theorem izumiStableValue_zero : izumiStableValue ι x hx ν C 0 = ⊤ := by simp [izumiStableValue]

include hspan hker h0 h1 hC1 hC in
theorem izumiStableValue_eq_of_approx (f : MvPowerSeries (Fin n) k) (hf : f ≠ 0) (d : ℕ)
    (hd : f ∉ maximalIdeal (MvPowerSeries (Fin n) k) ^ (d + 1)) (N : ℕ) (z : O) (hN : C * (d + 1) < N)
    (hz : f - ι z ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ N) : izumiStableValue ι x hx ν C f = ν z := by
  rw [izumiStableValue, dif_neg hf]
  have hd0 := Classical.choose_spec (exists_not_mem_maximalIdeal_pow_succ f hf)
  set d0 := Classical.choose (exists_not_mem_maximalIdeal_pow_succ f hf)
  have hm : f ∉ maximalIdeal (MvPowerSeries (Fin n) k) ^ (min d0 d + 1) := by
    rcases min_choice d0 d with h | h <;> rw [h] <;> assumption
  have hle1 : C * (min d0 d + 1) ≤ C * (d0 + 1) := Nat.mul_le_mul_left _ (by omega)
  have hle2 : C * (min d0 d + 1) ≤ C * (d + 1) := Nat.mul_le_mul_left _ (by omega)
  exact addValuation_eq_of_approx ι x hx hspan hker ν h0 h1 C hC1 hC f _ hm _ N _ z (by omega) (by omega)
    (Classical.choose_spec (exists_chartMap_approx ι x hx f (C * (d0 + 1) + 1))) hz

include hspan hinj hker h0 h1 hC1 hC in
theorem izumiStableValue_chartMap (z : O) : izumiStableValue ι x hx ν C (ι z) = ν z := by
  by_cases h : ι z = 0
  · have hz : z = 0 := hinj (by rw [h, map_zero])
    rw [h, hz, izumiStableValue_zero, AddValuation.map_zero]
  obtain ⟨d, hd⟩ := exists_not_mem_maximalIdeal_pow_succ _ h
  exact izumiStableValue_eq_of_approx ι x hx hspan hker ν h0 h1 C hC1 hC _ h d hd _ z (Nat.lt_succ_self _) (by simp)

include hspan hker h0 h1 hC1 hC in
theorem izumiStableValue_mul (f g : MvPowerSeries (Fin n) k) :
    izumiStableValue ι x hx ν C (f * g) = izumiStableValue ι x hx ν C f + izumiStableValue ι x hx ν C g := by
  by_cases hf : f = 0
  · rw [hf, MulZeroClass.zero_mul, izumiStableValue_zero, top_add]
  by_cases hg : g = 0
  · rw [hg, MulZeroClass.mul_zero, izumiStableValue_zero, add_top]
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  obtain ⟨d1, hd1⟩ := exists_not_mem_maximalIdeal_pow_succ f hf
  obtain ⟨d2, hd2⟩ := exists_not_mem_maximalIdeal_pow_succ g hg
  obtain ⟨d3, hd3⟩ := exists_not_mem_maximalIdeal_pow_succ (f * g) hfg
  set N := C * (d1 + d2 + d3 + 1) + 1
  obtain ⟨z, hz⟩ := exists_chartMap_approx ι x hx f N
  obtain ⟨w, hw⟩ := exists_chartMap_approx ι x hx g N
  have hzw : f * g - ι (z * w) ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ N := by
    have e : f * g - ι (z * w) = f * (g - ι w) + ι w * (f - ι z) := by rw [map_mul]; ring
    rw [e]; exact add_mem (Ideal.mul_mem_left _ _ hw) (Ideal.mul_mem_left _ _ hz)
  have b1 : C * (d1 + 1) < N := Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))
  have b2 : C * (d2 + 1) < N := Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))
  have b3 : C * (d3 + 1) < N := Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))
  rw [izumiStableValue_eq_of_approx ι x hx hspan hker ν h0 h1 C hC1 hC _ hfg d3 hd3 N _ b3 hzw,
    izumiStableValue_eq_of_approx ι x hx hspan hker ν h0 h1 C hC1 hC _ hf d1 hd1 N _ b1 hz,
    izumiStableValue_eq_of_approx ι x hx hspan hker ν h0 h1 C hC1 hC _ hg d2 hd2 N _ b2 hw, AddValuation.map_mul]

include hspan hker h0 h1 hC1 hC in
theorem izumiStableValue_min_le_add (f g : MvPowerSeries (Fin n) k) :
    min (izumiStableValue ι x hx ν C f) (izumiStableValue ι x hx ν C g) ≤ izumiStableValue ι x hx ν C (f + g) := by
  by_cases hf : f = 0
  · rw [hf, zero_add, izumiStableValue_zero]; exact min_le_right _ _
  by_cases hg : g = 0
  · rw [hg, add_zero, izumiStableValue_zero]; exact min_le_left _ _
  by_cases hfg : f + g = 0
  · rw [hfg, izumiStableValue_zero]; exact le_top
  obtain ⟨d1, hd1⟩ := exists_not_mem_maximalIdeal_pow_succ f hf
  obtain ⟨d2, hd2⟩ := exists_not_mem_maximalIdeal_pow_succ g hg
  obtain ⟨d3, hd3⟩ := exists_not_mem_maximalIdeal_pow_succ (f + g) hfg
  set N := C * (d1 + d2 + d3 + 1) + 1
  obtain ⟨z, hz⟩ := exists_chartMap_approx ι x hx f N
  obtain ⟨w, hw⟩ := exists_chartMap_approx ι x hx g N
  have hzw : (f + g) - ι (z + w) ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ N := by
    have e : (f + g) - ι (z + w) = (f - ι z) + (g - ι w) := by rw [map_add]; ring
    rw [e]; exact add_mem hz hw
  have b1 : C * (d1 + 1) < N := Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))
  have b2 : C * (d2 + 1) < N := Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))
  have b3 : C * (d3 + 1) < N := Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))
  rw [izumiStableValue_eq_of_approx ι x hx hspan hker ν h0 h1 C hC1 hC _ hfg d3 hd3 N _ b3 hzw,
    izumiStableValue_eq_of_approx ι x hx hspan hker ν h0 h1 C hC1 hC _ hf d1 hd1 N _ b1 hz,
    izumiStableValue_eq_of_approx ι x hx hspan hker ν h0 h1 C hC1 hC _ hg d2 hd2 N _ b2 hw]
  exact AddValuation.map_add _ _ _

include hspan hker h0 h1 hC1 hC in
theorem izumiStableValue_nonneg (f : MvPowerSeries (Fin n) k) : 0 ≤ izumiStableValue ι x hx ν C f := by
  by_cases hf : f = 0
  · rw [hf, izumiStableValue_zero]; exact le_top
  obtain ⟨d, hd⟩ := exists_not_mem_maximalIdeal_pow_succ f hf
  obtain ⟨z, hz⟩ := exists_chartMap_approx ι x hx f (C * (d + 1) + 1)
  rw [izumiStableValue_eq_of_approx ι x hx hspan hker ν h0 h1 C hC1 hC _ hf d hd _ z (Nat.lt_succ_self _) hz]
  exact h0 z

include hspan hker h0 h1 hC1 hC in
theorem izumiStableValue_ne_top (f : MvPowerSeries (Fin n) k) (hf : f ≠ 0) : izumiStableValue ι x hx ν C f ≠ ⊤ := by
  obtain ⟨d, hd⟩ := exists_not_mem_maximalIdeal_pow_succ f hf
  have hCd : d + 1 ≤ C * (d + 1) := Nat.le_mul_of_pos_left _ hC1
  obtain ⟨z, hz⟩ := exists_chartMap_approx ι x hx f (C * (d + 1) + 1)
  rw [izumiStableValue_eq_of_approx ι x hx hspan hker ν h0 h1 C hC1 hC _ hf d hd _ z (Nat.lt_succ_self _) hz]
  exact ne_top_of_le_ne_top WithTop.coe_ne_top (hC z d (not_mem_pow_succ_of_approx ι x hx hspan f d hd _ z (by omega) hz))

include hspan hker h0 h1 hC1 hC in
theorem izumiStableValue_pos (f : MvPowerSeries (Fin n) k) (hf : f ∈ maximalIdeal (MvPowerSeries (Fin n) k)) :
    0 < izumiStableValue ι x hx ν C f := by
  by_cases hf0 : f = 0
  · rw [hf0, izumiStableValue_zero]; exact WithTop.coe_lt_top 0
  obtain ⟨d, hd⟩ := exists_not_mem_maximalIdeal_pow_succ f hf0
  obtain ⟨z, hz⟩ := exists_chartMap_approx ι x hx f (C * (d + 1) + 1)
  rw [izumiStableValue_eq_of_approx ι x hx hspan hker ν h0 h1 C hC1 hC _ hf0 d hd _ z (Nat.lt_succ_self _) hz]
  refine h1 z ?_
  have h1z := hker 1 z (by
    rw [pow_one]
    have e : ι z = f - (f - ι z) := by ring
    rw [e]
    exact sub_mem hf (by simpa using Ideal.pow_le_pow_right (Nat.le_add_left 1 _) hz))
  simpa using h1z

include hspan hinj hker h0 h1 hC1 hC in

noncomputable def izumiValuation : AddValuation (MvPowerSeries (Fin n) k) (WithTop ℤ) :=
  AddValuation.of (izumiStableValue ι x hx ν C) (izumiStableValue_zero ι x hx ν C)
    (by rw [← map_one ι, izumiStableValue_chartMap ι x hx hspan hinj hker ν h0 h1 C hC1 hC, AddValuation.map_one])
    (izumiStableValue_min_le_add ι x hx hspan hker ν h0 h1 C hC1 hC) (izumiStableValue_mul ι x hx hspan hker ν h0 h1 C hC1 hC)

end Muh

section Ext

variable {k O : Type*} [Field k] [CommRing O] [IsLocalRing O] [Algebra k O] {n : ℕ}
  (ι : O →ₐ[k] MvPowerSeries (Fin n) k) (x : Fin n → O) (hx : ∀ i, ι (x i) = X i)
  (hspan : Ideal.span (Set.range x) = maximalIdeal O) (hinj : Function.Injective ι)
  (hker : ∀ (N : ℕ) (z : O), ι z ∈ maximalIdeal (MvPowerSeries (Fin n) k) ^ N → z ∈ maximalIdeal O ^ N)
  (ν : AddValuation O (WithTop ℤ)) (h0 : ∀ z, 0 ≤ ν z) (h1 : ∀ z ∈ maximalIdeal O, 0 < ν z)
  (C : ℕ) (hC1 : 1 ≤ C)
  (hC : ∀ (z : O) (d : ℕ), z ∉ maximalIdeal O ^ (d + 1) → ν z ≤ (((C * (d + 1) : ℕ) : ℤ) : WithTop ℤ))

include hx hspan hinj hker h0 h1 hC1 hC in

theorem exists_izumiExtension : ∃ μh : AddValuation (FormalMeromorphic k (Fin n)) (WithTop ℤ),
    (∀ f, 0 ≤ μh (algebraMap (MvPowerSeries (Fin n) k) (FormalMeromorphic k (Fin n)) f)) ∧
    (∀ f ∈ maximalIdeal (MvPowerSeries (Fin n) k), 0 < μh (algebraMap (MvPowerSeries (Fin n) k) (FormalMeromorphic k (Fin n)) f)) ∧
    ∀ z, μh (algebraMap (MvPowerSeries (Fin n) k) (FormalMeromorphic k (Fin n)) (ι z)) = ν z := by
  let v : AddValuation (MvPowerSeries (Fin n) k) (WithTop ℤ) := izumiValuation ι x hx hspan hinj hker ν h0 h1 C hC1 hC
  have hv : ∀ f, v f = izumiStableValue ι x hx ν C f := fun f => rfl
  have hle : nonZeroDivisors (MvPowerSeries (Fin n) k) ≤
      (show Valuation (MvPowerSeries (Fin n) k) (Multiplicative (WithTop ℤ)ᵒᵈ) from v).supp.primeCompl := by
    intro s hs hsupp
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    have : v s = ⊤ := (AddValuation.mem_supp_iff _ s).1 hsupp
    exact izumiStableValue_ne_top ι x hx hspan hker ν h0 h1 C hC1 hC s hs0 this
  let μv : Valuation (FormalMeromorphic k (Fin n)) (Multiplicative (WithTop ℤ)ᵒᵈ) :=
    (show Valuation (MvPowerSeries (Fin n) k) (Multiplicative (WithTop ℤ)ᵒᵈ) from v).extendToLocalization hle
      (FormalMeromorphic k (Fin n))
  let μh : AddValuation (FormalMeromorphic k (Fin n)) (WithTop ℤ) := μv
  have hμh : ∀ f, μh (algebraMap (MvPowerSeries (Fin n) k) (FormalMeromorphic k (Fin n)) f) = izumiStableValue ι x hx ν C f := fun f =>
    Valuation.extendToLocalization_apply_map_apply
      (show Valuation (MvPowerSeries (Fin n) k) (Multiplicative (WithTop ℤ)ᵒᵈ) from v) hle (FormalMeromorphic k (Fin n)) f
  refine ⟨μh, fun f => ?_, fun f hf => ?_, fun z => ?_⟩
  · rw [hμh]; exact izumiStableValue_nonneg ι x hx hspan hker ν h0 h1 C hC1 hC f
  · rw [hμh]; exact izumiStableValue_pos ι x hx hspan hker ν h0 h1 C hC1 hC f hf
  · rw [hμh]; exact izumiStableValue_chartMap ι x hx hspan hinj hker ν h0 h1 C hC1 hC z

end Ext

section Concrete

theorem preservingDerivationsInValuationSpan_of_cohenChartWithKernelExists_izumiLinearBound (hC : CohenChartWithKernelExists.{u}) (hI : IzumiLinearBound.{u}) : StronglyGoodImpliesValuationSpan.{u} := by
  intro k _ _ _ B _ _ _ _ L _ _ _ _ _ p _ hreg TT hfree hfin hinv hSG μ hdiv hcen
  obtain ⟨n, x, ι, hinj, hx, hspan, hker⟩ := hC k B p hreg
  obtain ⟨C0, hC0⟩ := hI k B L p hreg μ hdiv hcen
  have hunit : ∀ s : p.primeCompl, IsUnit (algebraMap B L s) := fun s =>
    isUnit_iff_ne_zero.2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := B) (K := L)
      (Ideal.primeCompl_le_nonZeroDivisors p s.2))
  let ψ : Localization.AtPrime p →+* L := IsLocalization.lift (M := p.primeCompl) (g := algebraMap B L) hunit
  have hψB : ∀ b, ψ (algebraMap B (Localization.AtPrime p) b) = algebraMap B L b := fun b =>
    IsLocalization.lift_eq hunit b
  let ν : AddValuation (Localization.AtPrime p) (WithTop ℤ) := μ.comap ψ
  have hν : ∀ z, ν z = μ (ψ z) := fun z => rfl
  have hs0 : ∀ s : p.primeCompl, μ (algebraMap B L s) = 0 := by
    intro s
    have h := hcen s
    exact le_antisymm (not_lt.1 fun hlt => s.2 (h.2.1 hlt)) h.1
  have hνmk : ∀ (b : B) (s : p.primeCompl),
      ν (IsLocalization.mk' (Localization.AtPrime p) b s) = μ (algebraMap B L b) := by
    intro b s
    have e : ψ (IsLocalization.mk' (Localization.AtPrime p) b s) * algebraMap B L s = algebraMap B L b := by
      rw [← hψB, ← hψB, ← map_mul, IsLocalization.mk'_spec]
    rw [hν, ← e, AddValuation.map_mul, hs0, add_zero]
  have hνB : ∀ b, ν (algebraMap B (Localization.AtPrime p) b) = μ (algebraMap B L b) := fun b => by
    rw [hν, hψB]
  have h0 : ∀ z, 0 ≤ ν z := by
    intro z
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
    rw [hνmk]; exact (hcen b).1
  have hmemp : ∀ (b : B) (s : p.primeCompl),
      IsLocalization.mk' (Localization.AtPrime p) b s ∈ maximalIdeal (Localization.AtPrime p) → b ∈ p := by
    intro b s hm
    have e : algebraMap B (Localization.AtPrime p) b =
        IsLocalization.mk' (Localization.AtPrime p) b s * algebraMap B _ s :=
      (IsLocalization.mk'_spec _ b s).symm
    have hb : algebraMap B (Localization.AtPrime p) b ∈ maximalIdeal (Localization.AtPrime p) := by
      rw [e]; exact Ideal.mul_mem_right _ _ hm
    have hc := IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime p) p
    rw [← hc]; exact hb
  have h1 : ∀ z ∈ maximalIdeal (Localization.AtPrime p), 0 < ν z := by
    intro z hz
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
    rw [hνmk]; exact (hcen b).2.2 (hmemp b s hz)
  have hCb : ∀ (z : Localization.AtPrime p) (d : ℕ), z ∉ maximalIdeal (Localization.AtPrime p) ^ (d + 1) →
      ν z ≤ ((((C0 + 1) * (d + 1) : ℕ) : ℤ) : WithTop ℤ) := by
    intro z d hz
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
    have hb : algebraMap B (Localization.AtPrime p) b ∉ maximalIdeal (Localization.AtPrime p) ^ (d + 1) := by
      intro hb
      apply hz
      show IsLocalization.mk' (Localization.AtPrime p) b s ∈ _
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ hb
    rw [hνmk]
    refine le_trans (hC0 b d hb) (WithTop.coe_le_coe.2 ?_)
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ C0)
  obtain ⟨μh, hμ0, hμ1, hμι⟩ :=
    exists_izumiExtension ι x hx hspan hinj hker ν h0 h1 (C0 + 1) (Nat.succ_pos _) hCb
  exact preservingDerivationsInValuationSpan_of_chart_izumiExtension p hreg TT hinv hSG μ x ι hinj hx hspan μh hμ0 hμ1 (fun b => by rw [hμι, hνB])

end Concrete

end Foliation.AllRanks.Local.GoodLocus

namespace Foliation.AllRanks.Local.GoodLocus

theorem preservingDerivationsInValuationSpan_of_isStronglyGood_of_cohenChartWithKernelExists_izumiLinearBound (hC : CohenChartWithKernelExists.{u}) (hI : IzumiLinearBound.{u}) :
    StronglyGoodImpliesValuationSpan.{u} :=
  preservingDerivationsInValuationSpan_of_cohenChartWithKernelExists_izumiLinearBound hC hI

end Foliation.AllRanks.Local.GoodLocus
