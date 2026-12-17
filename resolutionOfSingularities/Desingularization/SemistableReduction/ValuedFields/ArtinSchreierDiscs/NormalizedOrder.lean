import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ExtensionHypotheses
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives
namespace NormalizedOrder

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isIntegral_mul {f g : series j P} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : IntegralityCondition (f * g) := fun I => by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun x _ => ?_)
  rw [norm_mul]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma isIntegral_add {f g : series j P} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : IntegralityCondition (f + g) := fun I => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma isIntegral_neg {f : series j P} (hf : IntegralityCondition f) : IntegralityCondition (-f) := fun I => by
  rw [map_neg, norm_neg]; exact hf I

lemma isIntegral_zero : IntegralityCondition (0 : series j P) := fun I => by simp

lemma isIntegral_one : IntegralityCondition (1 : series j P) := by simpa using isIntegral_C (j := j) (a := (1 : P)) (by simp)

lemma isIntegral_pow {f : series j P} (hf : IntegralityCondition f) (n : ℕ) : IntegralityCondition (f ^ n) := by
  induction n with
  | zero => simpa using isIntegral_one
  | succ n ih => rw [pow_succ]; exact isIntegral_mul ih hf

lemma isIntegral_sum {ι : Type*} (s : Finset ι) (g : ι → series j P) (h : ∀ x ∈ s, IntegralityCondition (g x)) :
    IntegralityCondition (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isIntegral_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isIntegral_add (h _ (Finset.mem_insert_self _ _)) (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

lemma isIntegral_div {G : series j P} (hG : IntegralityCondition G) (m : Fin j) : IntegralityCondition (quotientMap G m) := fun I => by
  rw [coeff_quotient]; split_ifs
  · exact hG _
  · simp

lemma subst_C {c : Fin j → series j P} (ha : HasSubst c) (a : P) :
    subst c (C a : series j P) = C a := by
  have := (substAlgHom ha).commutes a
  rw [coe_substAlgHom] at this
  simpa [MvPowerSeries.algebraMap_apply] using this

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)} {i : Fin j} {p : ℕ} {ord : series j P → ℕ∞}
  (hord : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IsOrdinary p T i ord)
include hord

lemma order_one : ord 1 = 0 := (hord.2.1 1 isIntegral_one).2 (by simp)

lemma order_mul {f g : series j P} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : ord (f * g) = ord f + ord g :=
  (hord.1 f g hf hg).1

lemma order_pow {f : series j P} (hf : IntegralityCondition f) (n : ℕ) : ord (f ^ n) = n * ord f := by
  induction n with
  | zero => simp [order_one hord]
  | succ n ih => rw [pow_succ, order_mul hord (isIntegral_pow hf n) hf, ih]; push_cast; ring

lemma order_zero : ord 0 = ⊤ := hord.2.2.1 0 isIntegral_zero (fun I => by simp)

lemma order_C {a : P} (ha : ‖a‖ < 1) : ord (C a) = ⊤ :=
  hord.2.2.1 _ (isIntegral_C ha.le) (fun I => by rw [coeff_C]; split_ifs <;> simp [ha])

lemma le_order_sum {ι : Type*} (s : Finset ι) (g : ι → series j P) (c : ℕ∞)
    (h : ∀ x ∈ s, IntegralityCondition (g x) ∧ c ≤ ord (g x)) : c ≤ ord (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, order_zero hord]; exact le_top
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 : ∀ x ∈ s, IntegralityCondition (g x) ∧ c ≤ ord (g x) := fun x hx => h x (Finset.mem_insert_of_mem hx)
    exact (le_min h1.2 (ih h2)).trans
      (hord.1 _ _ h1.1 (isIntegral_sum s g fun x hx => (h2 x hx).1)).2

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)} {i : Fin j} {p : ℕ} {ord : series j P → ℕ∞}

noncomputable def orderBound (ord : series j P → ℕ∞) (lev : ∀ N, LevelData T i p N) (N : ℕ) : ℕ∞ :=
  Finset.univ.inf fun m => ord ((lev N).e m)

variable (hord : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IsOrdinary p T i ord) (lev : ∀ N, LevelData T i p N)

omit [IsUltrametricDist P] in
lemma exists_normalizedOrder_eq (N : ℕ) : ∃ m, orderBound ord lev N = ord ((lev N).e m) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf Finset.univ ⟨i, Finset.mem_univ _⟩
    (fun m => ord ((lev N).e m))
  exact ⟨m, hm⟩

omit [IsUltrametricDist P] in
lemma false_of_exponent (N : ℕ) (m : Fin j) : IntegralityCondition ((lev N).e m) ∧ constantCoeff ((lev N).e m) = 0 :=
  (lev N).crd.1.1 m

include hord

lemma normalizedOrder_le (N : ℕ) (f : series j P) (hf : orderIdeal T i p N f) (h1 : ‖constantCoeff f‖ < 1) :
    orderBound ord lev N ≤ ord f := by
  have hc := (lev N).crd
  have he := hc.1.1
  have hS := hasSubst_of_constantCoeff _ he
  obtain ⟨G, hG, rfl⟩ := hc.2.2 f hf
  set g0 := constantCoeff G with hg0d
  have hg0 : ‖g0‖ < 1 := by rwa [constantCoeff_subst (fun m => (he m).2)] at h1
  have hGq : IntegralityCondition (G - C g0) := by
    rw [sub_eq_add_neg]; exact isIntegral_add hG (isIntegral_neg (isIntegral_C hg0.le))
  have hdec : G = C g0 + ∑ m, X m * quotientMap (G - C g0) m := by
    rw [← eq_sum_X_mul_quotient (G - C g0) (by simp [g0])]; ring
  have hsub : subst (lev N).e G = C g0 + ∑ m, (lev N).e m * subst (lev N).e (quotientMap (G - C g0) m) := by
    conv_lhs => rw [hdec]
    rw [← coe_substAlgHom hS, map_add, map_sum, coe_substAlgHom hS, subst_C hS]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← coe_substAlgHom hS, map_mul, coe_substAlgHom hS, subst_X hS]
  have hq : ∀ m, IntegralityCondition ((lev N).e m * subst (lev N).e (quotientMap (G - C g0) m)) := fun m =>
    isIntegral_mul (he m).1 (isIntegral_subst _ he _ (isIntegral_div hGq m))
  have hsum : orderBound ord lev N ≤ ord (∑ m, (lev N).e m * subst (lev N).e (quotientMap (G - C g0) m)) := by
    refine le_order_sum hord _ _ _ fun m _ => ⟨hq m, ?_⟩
    rw [order_mul hord (he m).1 (isIntegral_subst _ he _ (isIntegral_div hGq m))]
    exact le_add_right (Finset.inf_le (Finset.mem_univ m))
  rw [hsub]
  have := (hord.1 (C g0) _ (isIntegral_C hg0.le) (isIntegral_sum Finset.univ _ fun m _ => hq m)).2
  rw [order_C hord hg0, min_eq_right le_top] at this
  exact hsum.trans this

lemma normalizedOrder_ne_top [Fact p.Prime] [CharP P p] (N : ℕ) : orderBound ord lev N ≠ ⊤ := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨m, hm⟩ := hord.2.2.2.2
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hm
  have hf : orderIdeal T i p N ((X m : series j P) ^ p ^ N) := ⟨isIntegral_pow (isIntegral_X m) _, mem_ker_pow_self i N _⟩
  have h1 : ‖constantCoeff ((X m : series j P) ^ p ^ N)‖ < 1 := by
    rw [map_pow, constantCoeff_X, zero_pow (pow_pos hp.pos N).ne']; simp
  have := normalizedOrder_le hord lev N _ hf h1
  rw [order_pow hord (isIntegral_X m), ← hk, ← Nat.cast_mul] at this
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) this

lemma normalizedOrder_ne_zero (N : ℕ) : orderBound ord lev N ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_normalizedOrder_eq (ord := ord) lev N
  rw [hm]
  intro h
  have := (hord.2.1 _ (false_of_exponent lev N m).1).1 h
  rw [(false_of_exponent lev N m).2, norm_zero] at this
  exact zero_ne_one this

lemma normalizedOrder_dvd [Fact p.Prime] [CharP P p] (N : ℕ) : p ^ N ∣ (orderBound ord lev N).toNat := by
  obtain ⟨m, hm⟩ := exists_normalizedOrder_eq (ord := ord) lev N
  refine hord.2.2.2.1 N _ (false_of_exponent lev N m).1 (coordinate_eq_zero_of_vanishing (lev N).crd m).2 _ ?_
  rw [← hm, ENat.natCast_toNat (normalizedOrder_ne_top hord lev N)]

lemma normalizedOrder_succ_le [Fact p.Prime] [CharP P p] (N : ℕ) : orderBound ord lev (N + 1) ≤ p * orderBound ord lev N := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨m, hm⟩ := exists_normalizedOrder_eq (ord := ord) lev N
  have hb := false_of_exponent lev N m
  have hf : orderIdeal T i p (N + 1) ((lev N).e m ^ p) :=
    ⟨isIntegral_pow hb.1 _, mem_ker_pow_char i N _ (coordinate_eq_zero_of_vanishing (lev N).crd m).2⟩
  have h1 : ‖constantCoeff ((lev N).e m ^ p)‖ < 1 := by
    rw [map_pow, hb.2, zero_pow hp.ne_zero]; simp
  have := normalizedOrder_le hord lev (N + 1) _ hf h1
  rwa [order_pow hord hb.1, ← hm] at this

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)} {i : Fin j} {p : ℕ} [Fact p.Prime] [CharP P p]
  [Infinite P] {β : Fin j → series j P} {ord : series j P → ℕ∞}

variable (T i p) in
def stableRing (q : ℕ) : Subring (series j P) where
  carrier := {x | orderIdeal T i p q x}
  mul_mem' ha hb := ⟨isIntegral_mul ha.1 hb.1, mem_ker_mul i _ ha.2 hb.2⟩
  one_mem' := ⟨isIntegral_one, mem_ker_one i _⟩
  add_mem' ha hb := ⟨isIntegral_add ha.1 hb.1, mem_ker_add i _ ha.2 hb.2⟩
  zero_mem' := ⟨isIntegral_zero, by simpa using mem_ker_C (T := T) i (p ^ q) (0 : P)⟩
  neg_mem' := fun {x} ha => ⟨isIntegral_neg ha.1, fun n h0 hn => by
    show divisor T i n (-x) = 0
    rw [show divisor T i n (-x) = -divisor T i n x from hasseDeriv_neg _ _, mem_ker_of_partialDeriv ha.2 h0 hn, neg_zero]⟩

omit [Fact p.Prime] [CharP P p] [Infinite P] in
lemma mem_subring (q : ℕ) (x : series j P) : x ∈ stableRing T i p q ↔ orderIdeal T i p q x := Iff.rfl

variable (T i) in
noncomputable def denominator (q : ℕ) (κ : P) : series j P →+ series j P where
  toFun x := κ⁻¹ • divisor T i q x
  map_zero' := by simp [partialDeriv_zero]
  map_add' x y := by simp [partialDeriv_add, smul_add]

omit [IsUltrametricDist P] [Fact p.Prime] [CharP P p] [Infinite P] in
lemma iterateDerivative_apply (q : ℕ) (κ : P) (x : series j P) : denominator T i q κ x = κ⁻¹ • divisor T i q x := rfl

omit [IsUltrametricDist P] [Fact p.Prime] [CharP P p] [Infinite P] in
lemma iterateDerivative_iterate (q : ℕ) (κ : P) (k : ℕ) (x : series j P) :
    (⇑(denominator T i q κ))^[k] x = (κ⁻¹) ^ k • (divisor T i q)^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, iterateDerivative_apply, partialDeriv_smul, smul_smul,
      ← pow_succ']

theorem kappa_succ (H : ExtensionHypotheses β T p) (hord : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IsOrdinary p T i ord) (lev : ∀ N, LevelData T i p N)
    (N n : ℕ) (hn : 1 ≤ n) (h0 : orderBound ord lev N = n) (h1 : orderBound ord lev (N + 1) = (p * n : ℕ))
    (h2 : orderBound ord lev (N + 1 + 1) = (p * (p * n) : ℕ)) :
    ‖(lev (N + 1)).κ‖ = ‖(lev N).κ‖ ^ p := by
  classical
  have hp := (Fact.out : p.Prime)
  haveI : CharP (series j P) p := charP_mvPowerSeries p
  have hpn : 1 ≤ p * n := Nat.mul_pos hp.pos hn
  have hH0 : ord ((lev N).e (lev N).m₀) = n := by
    obtain ⟨m, hm⟩ := exists_normalizedOrder_eq (ord := ord) lev N
    by_cases hmm : m = (lev N).m₀
    · rw [← hmm, ← hm, h0]
    · exfalso
      have hb := false_of_exponent lev N m
      have hf : orderIdeal T i p (N + 1) ((lev N).e m) := ⟨hb.1, (lev N).hW m hmm⟩
      have := normalizedOrder_le hord lev (N + 1) _ hf (by rw [hb.2, norm_zero]; exact zero_lt_one)
      rw [h1, ← hm, h0, Nat.cast_le] at this
      nlinarith [hp.two_le]
  have hpos : 0 < p ^ (N + 1) := pow_pos hp.pos _
  have hκ' := (lev (N + 1)).hκ
  have hd : ∀ x ∈ stableRing T i p (N + 1), denominator T i (p ^ (N + 1)) (lev (N + 1)).κ x ∈ stableRing T i p (N + 1) := by
    intro x hx
    rw [mem_subring] at hx ⊢
    refine ⟨fun I => ?_, mem_ker_smul i _ _ (mem_ker_partialDeriv H.taylor_expansion H.uniq i (N + 1) x hx.2)⟩
    rw [iterateDerivative_apply, coeff_smul, norm_mul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.2 hκ'), mul_one]
    exact (lev (N + 1)).hbd x hx I
  have hleib : ∀ x ∈ stableRing T i p (N + 1), ∀ y ∈ stableRing T i p (N + 1),
      denominator T i (p ^ (N + 1)) (lev (N + 1)).κ (x * y) =
        denominator T i (p ^ (N + 1)) (lev (N + 1)).κ x * y + x * denominator T i (p ^ (N + 1)) (lev (N + 1)).κ y := by
    intro x hx y hy
    rw [mem_subring] at hx hy
    rw [iterateDerivative_apply, iterateDerivative_apply, iterateDerivative_apply, partialDeriv_leibniz H.taylor_expansion.1 i _ hpos hx.2 hy.2, smul_add, smul_mul_assoc,
      mul_smul_comm]
  have hpp : ∀ x ∈ stableRing T i p (N + 1), (⇑(denominator T i (p ^ (N + 1)) (lev (N + 1)).κ))^[p] x = 0 := by
    intro x _
    rw [iterateDerivative_iterate, partialDeriv_iterate_char H.taylor_expansion H.uniq i (N + 1) x, smul_zero]
  have hH1S : (lev (N + 1)).e (lev (N + 1)).m₀ ∈ stableRing T i p (N + 1) := coordinate_eq_zero_of_vanishing (lev (N + 1)).crd _
  have hH1c : constantCoeff ((lev (N + 1)).e (lev (N + 1)).m₀) = 0 := (false_of_exponent lev (N + 1) _).2
  have hdH1 : denominator T i (p ^ (N + 1)) (lev (N + 1)).κ ((lev (N + 1)).e (lev (N + 1)).m₀) = 1 := by
    rw [iterateDerivative_apply, (lev (N + 1)).hH, smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hκ', map_one]
  have hH0S : (lev N).e (lev N).m₀ ^ p ∈ stableRing T i p (N + 1) :=
    ⟨isIntegral_pow (false_of_exponent lev N _).1 _, mem_ker_pow_char i N _ (coordinate_eq_zero_of_vanishing (lev N).crd _).2⟩
  obtain ⟨c, hc, hdec⟩ := exists_decomposition (stableRing T i p (N + 1)) (denominator T i (p ^ (N + 1)) (lev (N + 1)).κ)
    hd hleib hpp _ hH1S hdH1 _ hH0S
  have hc2 : ∀ a, orderIdeal T i p (N + 1 + 1) (c a) := by
    intro a
    have hm := (mem_subring _ _).1 (hc a).1
    refine ⟨hm.1, mem_ker_succ H.taylor_expansion H.uniq i (N + 1) _ hm.2 ?_⟩
    have : (lev (N + 1)).κ⁻¹ • divisor T i (p ^ (N + 1)) (c a) = 0 := (hc a).2
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hκ')
  have hc0 : constantCoeff (c ⟨0, hp.pos⟩) = 0 := by
    have := congrArg constantCoeff hdec
    rw [map_pow, (false_of_exponent lev N _).2, zero_pow hp.ne_zero, map_sum,
      Finset.sum_eq_single ⟨0, hp.pos⟩] at this
    · simpa using this.symm
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      rw [map_mul, map_pow, hH1c, zero_pow this, mul_zero]
    · simp
  have hH1o : ((p * n : ℕ) : ℕ∞) ≤ ord ((lev (N + 1)).e (lev (N + 1)).m₀) := by
    rw [← h1]
    exact normalizedOrder_le hord lev (N + 1) _ hH1S (by rw [hH1c, norm_zero]; exact zero_lt_one)
  have hunit : ‖constantCoeff (c ⟨1, hp.one_lt⟩)‖ = 1 := by
    refine le_antisymm ?_ ?_
    · have := (hc2 ⟨1, hp.one_lt⟩).1 0
      rwa [coeff_zero_eq_constantCoeff_apply] at this
    by_contra hlt
    push_neg at hlt
    have hbig : ((p * n + 1 : ℕ) : ℕ∞) ≤
        ord (∑ a, c a * (lev (N + 1)).e (lev (N + 1)).m₀ ^ (a : ℕ)) := by
      refine le_order_sum hord _ _ _ fun a _ => ⟨isIntegral_mul (hc2 a).1 (isIntegral_pow hH1S.1 _), ?_⟩
      rw [order_mul hord (hc2 a).1 (isIntegral_pow hH1S.1 _), order_pow hord hH1S.1]
      by_cases ha : (a : ℕ) ≤ 1
      · have hca : ‖constantCoeff (c a)‖ < 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with h | h
          · rw [show a = ⟨0, hp.pos⟩ from Fin.ext h, hc0, norm_zero]; exact zero_lt_one
          · rw [show a = ⟨1, hp.one_lt⟩ from Fin.ext h]; exact hlt
        have := normalizedOrder_le hord lev (N + 1 + 1) _ (hc2 a) hca
        rw [h2] at this
        refine le_trans ?_ (le_add_right this)
        rw [Nat.cast_le]; nlinarith [hp.two_le]
      · have h2a : ((2 : ℕ) : ℕ∞) ≤ ((a : ℕ) : ℕ∞) := Nat.cast_le.2 (by omega)
        calc ((p * n + 1 : ℕ) : ℕ∞) ≤ ((2 * (p * n) : ℕ) : ℕ∞) := Nat.cast_le.2 (by linarith)
          _ = ((2 : ℕ) : ℕ∞) * ((p * n : ℕ) : ℕ∞) := Nat.cast_mul _ _
          _ ≤ ((a : ℕ) : ℕ∞) * ord ((lev (N + 1)).e (lev (N + 1)).m₀) := mul_le_mul' h2a hH1o
          _ ≤ _ := le_add_left le_rfl
    rw [← hdec, order_pow hord (false_of_exponent lev N _).1, hH0, ← Nat.cast_mul, Nat.cast_le] at hbig
    linarith
  have hLHS : denominator T i (p ^ (N + 1)) (lev (N + 1)).κ ((lev N).e (lev N).m₀ ^ p) =
      C ((lev (N + 1)).κ⁻¹ * (lev N).κ ^ p) := by
    have h := partialDeriv_pow_pow (T := T) i 1 (p ^ N) ((lev N).e (lev N).m₀)
    rw [pow_one, ← pow_succ', (lev N).hH] at h
    rw [iterateDerivative_apply, h, smul_eq_C_mul, ← map_pow, ← map_mul]
  have hRHS : constantCoeff (denominator T i (p ^ (N + 1)) (lev (N + 1)).κ
      (∑ a, c a * (lev (N + 1)).e (lev (N + 1)).m₀ ^ (a : ℕ))) = constantCoeff (c ⟨1, hp.one_lt⟩) := by
    rw [map_sum, map_sum, Finset.sum_eq_single ⟨1, hp.one_lt⟩]
    · have := derivation_const_mul_pow_succ (stableRing T i p (N + 1)) (denominator T i (p ^ (N + 1)) (lev (N + 1)).κ) hleib hH1S hdH1
        (hc ⟨1, hp.one_lt⟩).1 (hc _).2 0
      simp only [zero_add, pow_one, pow_zero, Nat.cast_one, one_mul, mul_one] at this
      simp only [pow_one]
      rw [this]
    · intro b _ hb
      cases hbk : (b : ℕ) with
      | zero =>
        rw [pow_zero, mul_one, (hc b).2, map_zero]
      | succ k =>
        rw [derivation_const_mul_pow_succ (stableRing T i p (N + 1)) (denominator T i (p ^ (N + 1)) (lev (N + 1)).κ) hleib hH1S hdH1
          (hc b).1 (hc b).2 k]
        have hk : k ≠ 0 := by
          intro h; apply hb; ext; simp [hbk, h]
        rw [map_mul, map_pow, hH1c, zero_pow hk, mul_zero]
    · simp
  have key := congrArg (fun x => constantCoeff (denominator T i (p ^ (N + 1)) (lev (N + 1)).κ x)) hdec
  rw [hLHS, constantCoeff_C, hRHS] at key
  have := congrArg norm key
  rw [hunit, norm_mul, norm_inv, norm_pow, inv_mul_eq_one₀ (norm_ne_zero_iff.2 hκ')] at this
  exact this

end

end NormalizedOrder

open Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives.NormalizedOrder in
theorem order_invariant {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime]
    [CharP P p] [Infinite P] {β : Fin j → series j P} {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)}
    (H : ExtensionHypotheses β T p) (i : Fin j) (ord : series j P → ℕ∞) (hord : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IsOrdinary p T i ord)
    (lev : ∀ N, LevelData T i p N) :
    ∃ N₀, ∀ l, ∀ f, orderIdeal T i p (N₀ + l) f → ∀ I, ‖coeff I (divisor T i (p ^ (N₀ + l)) f)‖ ≤ ‖(lev N₀).κ‖ ^ (p ^ l) := by
  classical
  have hp := (Fact.out : p.Prime)
  let n : ℕ → ℕ := fun N => (orderBound ord lev N).toNat
  have hn : ∀ N, orderBound ord lev N = n N := fun N => (ENat.natCast_toNat (normalizedOrder_ne_top hord lev N)).symm
  have hn1 : ∀ N, 1 ≤ n N := by
    intro N
    rcases Nat.eq_zero_or_pos (n N) with h | h
    · exact absurd (by rw [hn N, h, Nat.cast_zero]) (normalizedOrder_ne_zero hord lev N)
    · exact h
  have hdvd : ∀ N, p ^ N ∣ n N := normalizedOrder_dvd hord lev
  have hsucc : ∀ N, n (N + 1) ≤ p * n N := by
    intro N
    have := normalizedOrder_succ_le hord lev N
    rw [hn, hn, ← Nat.cast_mul, Nat.cast_le] at this
    exact this
  let a : ℕ → ℕ := fun N => n N / p ^ N
  have ha : ∀ N, n N = p ^ N * a N := fun N => (Nat.mul_div_cancel' (hdvd N)).symm
  have hanti : Antitone a := by
    refine antitone_nat_of_succ_le fun N => ?_
    have h := hsucc N
    rw [ha, ha N, ← mul_assoc, ← pow_succ'] at h
    exact Nat.le_of_mul_le_mul_left h (pow_pos hp.pos _)
  have hex : ∃ k, ∃ N, a N = k := ⟨a 0, 0, rfl⟩
  obtain ⟨N₀, hN₀⟩ := Nat.find_spec hex
  have hmin : ∀ N, a N₀ ≤ a N := fun N => hN₀ ▸ Nat.find_min' hex ⟨N, rfl⟩
  have hconst : ∀ N, N₀ ≤ N → a N = a N₀ := fun N hN => le_antisymm (hanti hN) (hmin N)
  have hstab : ∀ N, N₀ ≤ N → n (N + 1) = p * n N := by
    intro N hN
    rw [ha, ha N, hconst N hN, hconst (N + 1) (by omega), pow_succ']; ring
  have hk : ∀ N, N₀ ≤ N → ‖(lev (N + 1)).κ‖ = ‖(lev N).κ‖ ^ p := fun N hN =>
    kappa_succ H hord lev N (n N) (hn1 N) (hn N) (by rw [hn, hstab N hN])
      (by rw [hn, hstab (N + 1) (by omega), hstab N hN])
  have hpow : ∀ l, ‖(lev (N₀ + l)).κ‖ = ‖(lev N₀).κ‖ ^ p ^ l := by
    intro l
    induction l with
    | zero => simp
    | succ l ih => rw [← add_assoc, hk _ (by omega), ih, ← pow_mul, pow_succ]
  refine ⟨N₀, fun l f hf I => ?_⟩
  rw [← hpow l]
  exact (lev (N₀ + l)).hbd f hf I

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives
