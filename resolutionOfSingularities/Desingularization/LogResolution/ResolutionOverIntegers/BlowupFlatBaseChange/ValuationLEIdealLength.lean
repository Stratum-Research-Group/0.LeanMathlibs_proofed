import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.LengthQuotientPowers

open scoped NNReal

namespace Desingularization.LogResolution.ExistenceOfResolution.AbhyankarInequality

variable {R : Type*} [CommRing R]

def valuationLEIdeal (u : Valuation R ℝ≥0) (hu : ∀ r, u r ≤ 1) (γ : ℝ≥0) : Ideal R where
  carrier := {r | u r ≤ γ}
  add_mem' := fun {a b} ha hb => (u.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    change u (c * x) ≤ γ
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (hu c)).trans hx

theorem mem_valuationLEIdeal (u : Valuation R ℝ≥0) (hu : ∀ r, u r ≤ 1) (γ : ℝ≥0) (r : R) :
    r ∈ valuationLEIdeal u hu γ ↔ u r ≤ γ := Iff.rfl

theorem card_le_length_quotient_valuationLEIdeal (u : Valuation R ℝ≥0) (hu : ∀ r, u r ≤ 1) (Q : Ideal R)
    (hQ : Module.length R (R ⧸ Q) ≠ ⊤) (S : Finset R) :
    ∀ γ : ℝ≥0, Set.InjOn u (S : Set R) → (∀ x ∈ S, γ < u x) → Q ≤ valuationLEIdeal u hu γ →
      (S.card : ℕ∞) ≤ Module.length R (R ⧸ valuationLEIdeal u hu γ) := by
  classical
  induction S using Finset.induction_on_min_value (f := fun x => u x) with
  | empty => intros; simp
  | insert a S haS hmin ih =>
    intro γ hinj hγ hQγ
    have hinj' : Set.InjOn u (S : Set R) :=
      hinj.mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
    have hlt : ∀ x ∈ S, u a < u x := by
      intro x hx
      refine lt_of_le_of_ne (hmin x hx) ?_
      intro h
      apply haS
      have := hinj (by simp) (by simp [hx]) h
      rw [this]; exact hx
    have hγa : γ < u a := hγ a (by simp)
    have hsub : valuationLEIdeal u hu γ < valuationLEIdeal u hu (u a) := by
      refine lt_of_le_of_ne (fun r hr => (mem_valuationLEIdeal u hu _ r).mpr
        (le_trans ((mem_valuationLEIdeal u hu _ r).mp hr) hγa.le)) ?_
      intro h
      have : a ∈ valuationLEIdeal u hu γ := by rw [h]; exact (mem_valuationLEIdeal u hu _ a).mpr le_rfl
      exact absurd ((mem_valuationLEIdeal u hu _ a).mp this) (not_le.mpr hγa)
    have hfin : Module.length R (R ⧸ valuationLEIdeal u hu γ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hQ ?_
      exact Module.length_le_of_surjective (Submodule.factor hQγ) (Submodule.factor_surjective hQγ)
    have h1 := ih (u a) hinj' hlt (hQγ.trans hsub.le)
    have h2 := Desingularization.LogResolution.ExistenceOfResolution.AbhyankarInequality.length_quotient_lt_of_lt hsub hfin
    rw [Finset.card_insert_of_notMem haS, Nat.cast_add, Nat.cast_one]
    exact (Order.add_one_le_of_lt (lt_of_le_of_lt h1 h2))

theorem card_le_card_of_linearIndependent_log (u : Valuation R ℝ≥0) (hu : ∀ r, u r ≤ 1) (s : Finset R)
    (hs : ∀ y ∈ s, u y < 1) (hfin : Module.length R (R ⧸ Ideal.span (s : Set R)) ≠ ⊤)
    {ι : Type*} [Fintype ι] (x : ι → R) (hx : ∀ i, u (x i) ≠ 0)
    (hind : LinearIndependent ℚ (fun i => Real.log (u (x i) : ℝ))) :
    Fintype.card ι ≤ s.card := by
  classical
  set d := s.card with hd
  set ρ : ℝ≥0 := s.sup (fun y => u y) with hρdef
  have hρ : ρ < 1 := (Finset.sup_lt_iff (show (⊥ : ℝ≥0) < 1 by rw [bot_eq_zero]; exact one_pos)).2 hs
  set P : ℝ≥0 := ∏ i, u (x i) with hPdef
  have hP : 0 < P := Finset.prod_pos (fun i _ => pos_iff_ne_zero.mpr (hx i))
  obtain ⟨K, hK⟩ := NNReal.exists_pow_lt_of_lt_one hP hρ
  set L := (Module.length R (R ⧸ Ideal.span (s : Set R))).toNat with hLdef
  have hL : Module.length R (R ⧸ Ideal.span (s : Set R)) = (L : ℕ∞) := (ENat.natCast_toNat hfin).symm
  set N := L * K ^ d + 1 with hNdef
  have hN : N ≠ 0 := by omega
  set n := K * N with hndef
  let mon : (ι → Fin N) → R := fun a => ∏ i, x i ^ (a i : ℕ)
  have hmon : ∀ a, u (mon a) = ∏ i, u (x i) ^ (a i : ℕ) := by
    intro a; simp [mon, map_prod, map_pow]
  have hinj : Function.Injective (fun a => u (mon a)) := by
    intro a b hab
    simp only [hmon] at hab
    have hne : ∀ i, (u (x i) : ℝ) ≠ 0 := fun i => by exact_mod_cast hx i
    have hlog := congrArg (fun t : ℝ≥0 => Real.log (t : ℝ)) hab
    simp only [NNReal.coe_prod, NNReal.coe_pow] at hlog
    rw [Real.log_prod (fun i _ => pow_ne_zero _ (hne i)),
      Real.log_prod (fun i _ => pow_ne_zero _ (hne i))] at hlog
    simp only [Real.log_pow] at hlog
    have h0 := (Fintype.linearIndependent_iff.mp hind) (fun i => ((a i : ℕ) : ℚ) - ((b i : ℕ) : ℚ))
      (by
        simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib]
        rw [hlog, sub_self])
    funext i
    have := h0 i
    rw [sub_eq_zero, Nat.cast_inj] at this
    exact Fin.ext this
  have hlow : ∀ a, P ^ N ≤ u (mon a) := by
    intro a
    rw [hmon, hPdef, ← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun i _ => zero_le) (fun i _ =>
      pow_le_pow_of_le_one zero_le (hu _) (a i).isLt.le)
  have hγ : ρ ^ n < P ^ N := by
    rw [hndef, pow_mul]; exact pow_lt_pow_left₀ hK zero_le hN
  set Q : Ideal R := Ideal.span ((fun y => y ^ n) '' (s : Set R)) with hQdef
  have hQ : Q ≤ valuationLEIdeal u hu (ρ ^ n) := by
    rw [hQdef, Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    change u (y ^ n) ≤ ρ ^ n
    rw [map_pow]
    exact pow_le_pow_left₀ zero_le (Finset.le_sup (f := fun y => u y) hy) n
  have hQlen : Module.length R (R ⧸ Q) ≤ (n : ℕ∞) ^ d * L := by
    have := length_quotient_sup_span_pow_le s n ⊥
    rw [bot_sup_eq, bot_sup_eq, hL] at this
    exact this
  have hQfin : Module.length R (R ⧸ Q) ≠ ⊤ :=
    ne_top_of_le_ne_top (by exact_mod_cast (ENat.natCast_ne_top (n ^ d * L))) hQlen
  have hmoninj : Function.Injective mon := fun a b h => hinj (by simp only [h])
  set S := Finset.univ.image mon with hSdef
  have hScard : S.card = N ^ Fintype.card ι := by
    rw [hSdef, Finset.card_image_of_injective _ hmoninj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hinjS : Set.InjOn u (S : Set R) := by
    intro y hy z hz h
    rw [hSdef, Finset.coe_image] at hy hz
    obtain ⟨a, _, rfl⟩ := hy
    obtain ⟨b, _, rfl⟩ := hz
    rw [hinj h]
  have hγS : ∀ y ∈ S, ρ ^ n < u y := by
    intro y hy
    rw [hSdef, Finset.mem_image] at hy
    obtain ⟨a, _, rfl⟩ := hy
    exact lt_of_lt_of_le hγ (hlow a)
  have key := card_le_length_quotient_valuationLEIdeal u hu Q hQfin S (ρ ^ n) hinjS hγS hQ
  have key2 : (S.card : ℕ∞) ≤ (n : ℕ∞) ^ d * L :=
    (key.trans (Module.length_le_of_surjective (Submodule.factor hQ)
      (Submodule.factor_surjective hQ))).trans hQlen
  rw [hScard] at key2
  have key3 : N ^ Fintype.card ι ≤ n ^ d * L := by exact_mod_cast key2
  by_contra hc
  replace hc := not_le.mp hc
  have e1 : n ^ d * L = N ^ d * (L * K ^ d) := by rw [hndef, mul_pow]; ring
  have e2 : N ^ d * (L * K ^ d) < N ^ d * N :=
    Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) d)
  have e3 : N ^ d * N ≤ N ^ Fintype.card ι := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) hc
  omega

end Desingularization.LogResolution.ExistenceOfResolution.AbhyankarInequality
