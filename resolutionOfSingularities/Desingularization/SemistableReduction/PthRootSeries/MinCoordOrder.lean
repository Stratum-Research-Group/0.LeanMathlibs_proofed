import Desingularization.SemistableReduction.PthRootSeries.TaylorMapHypotheses
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
namespace MinCoordinateOrder

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeffsNormLeOne_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f * g) := fun I => by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma coeffsNormLeOne_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma coeffsNormLeOne_neg {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffsNormLeOne f) : CoeffsNormLeOne (-f) := fun I => by
  rw [map_neg, norm_neg]
  exact hf I

lemma coeffsNormLeOne_zero : CoeffsNormLeOne (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by simp

lemma coeffsNormLeOne_one : CoeffsNormLeOne (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by simpa using coeffsNormLeOne_C (j := j) (a := (1 : P)) (by simp)

lemma coeffsNormLeOne_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffsNormLeOne f) (n : ℕ) : CoeffsNormLeOne (f ^ n) := by
  induction n with
  | zero => simpa using coeffsNormLeOne_one
  | succ n ih => rw [pow_succ]; exact coeffsNormLeOne_mul ih hf

lemma coeffsNormLeOne_sum {ι : Type*} (s : Finset ι) (g : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : ∀ x ∈ s, CoeffsNormLeOne (g x)) :
    CoeffsNormLeOne (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffsNormLeOne_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact coeffsNormLeOne_add (h _ (Finset.mem_insert_self _ _))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

lemma coeffsNormLeOne_leadingVarQuotient {G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : CoeffsNormLeOne G) (m : Fin j) : CoeffsNormLeOne (leadingVarQuotient G m) := fun I => by
  rw [coeff_leadingVarQuotient]
  split_ifs
  · exact hG _
  · simp

lemma subst_C {c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ha : HasSubst c) (a : P) :
    subst c (C a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C a := by
  have := (substAlgHom ha).commutes a
  rw [coe_substAlgHom] at this
  simpa [MvPowerSeries.algebraMap_apply] using this

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {i : Fin j} {p : ℕ} {ord : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P → ℕ∞}
  (hord : Desingularization.SemistableReduction.ArtinSchreierDiscs.IsOrderFunction p T i ord)
include hord

lemma order_one : ord 1 = 0 := (hord.2.1 1 coeffsNormLeOne_one).2 (by simp)

lemma order_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : ord (f * g) = ord f + ord g :=
  (hord.1 f g hf hg).1

lemma order_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffsNormLeOne f) (n : ℕ) : ord (f ^ n) = n * ord f := by
  induction n with
  | zero => simp [order_one hord]
  | succ n ih => rw [pow_succ, order_mul hord (coeffsNormLeOne_pow hf n) hf, ih]; push_cast; ring

lemma order_zero : ord 0 = ⊤ := hord.2.2.1 0 coeffsNormLeOne_zero (fun I => by simp)

lemma order_C_of_norm_lt_one {a : P} (ha : ‖a‖ < 1) : ord (C a) = ⊤ :=
  hord.2.2.1 _ (coeffsNormLeOne_C ha.le) (fun I => by rw [coeff_C]; split_ifs <;> simp [ha])

lemma le_order_sum {ι : Type*} (s : Finset ι) (g : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (c : ℕ∞)
    (h : ∀ x ∈ s, CoeffsNormLeOne (g x) ∧ c ≤ ord (g x)) : c ≤ ord (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, order_zero hord]; exact le_top
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 : ∀ x ∈ s, CoeffsNormLeOne (g x) ∧ c ≤ ord (g x) := fun x hx => h x (Finset.mem_insert_of_mem hx)
    exact (le_min h1.2 (ih h2)).trans
      (hord.1 _ _ h1.1 (coeffsNormLeOne_sum s g fun x hx => (h2 x hx).1)).2

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {i : Fin j} {p : ℕ} {ord : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P → ℕ∞}

noncomputable def minCoordOrder (ord : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P → ℕ∞) (lev : ∀ N, LevelCoordinates T i p N) (N : ℕ) : ℕ∞ :=
  Finset.univ.inf fun m => ord ((lev N).e m)

variable (hord : Desingularization.SemistableReduction.ArtinSchreierDiscs.IsOrderFunction p T i ord) (lev : ∀ N, LevelCoordinates T i p N)

omit [IsUltrametricDist P] in
lemma exists_minCoordOrder_eq_order_coords (N : ℕ) : ∃ m, minCoordOrder ord lev N = ord ((lev N).e m) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf Finset.univ ⟨i, Finset.mem_univ _⟩
    (fun m => ord ((lev N).e m))
  exact ⟨m, hm⟩

omit [IsUltrametricDist P] in
lemma coeffsNormLeOne_coords_and_constantCoeff_eq_zero (N : ℕ) (m : Fin j) : CoeffsNormLeOne ((lev N).e m) ∧ constantCoeff ((lev N).e m) = 0 :=
  (lev N).crd.1.1 m

include hord

lemma minCoordOrder_le_order_of_norm_constantCoeff_lt_one (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : IsIntegralInLevel T i p N f) (h1 : ‖constantCoeff f‖ < 1) :
    minCoordOrder ord lev N ≤ ord f := by
  have hc := (lev N).crd
  have he := hc.1.1
  have hS := hasSubst_of_coeffsNormLeOne_of_constantCoeff_eq_zero _ he
  obtain ⟨G, hG, rfl⟩ := hc.2.2 f hf
  set g0 := constantCoeff G with hg0d
  have hg0 : ‖g0‖ < 1 := by rwa [constantCoeff_subst_of_constantCoeff_eq_zero (fun m => (he m).2)] at h1
  have hGq : CoeffsNormLeOne (G - C g0) := by
    rw [sub_eq_add_neg]; exact coeffsNormLeOne_add hG (coeffsNormLeOne_neg (coeffsNormLeOne_C hg0.le))
  have hdec : G = C g0 + ∑ m, X m * leadingVarQuotient (G - C g0) m := by
    rw [← eq_sum_X_mul_leadingVarQuotient (G - C g0) (by simp [g0])]; ring
  have hsub : subst (lev N).e G =
      C g0 + ∑ m, (lev N).e m * subst (lev N).e (leadingVarQuotient (G - C g0) m) := by
    conv_lhs => rw [hdec]
    rw [← coe_substAlgHom hS, map_add, map_sum, coe_substAlgHom hS, subst_C hS]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← coe_substAlgHom hS, map_mul, coe_substAlgHom hS, subst_X hS]
  have hq : ∀ m, CoeffsNormLeOne ((lev N).e m * subst (lev N).e (leadingVarQuotient (G - C g0) m)) := fun m =>
    coeffsNormLeOne_mul (he m).1 (coeffsNormLeOne_subst _ he _ (coeffsNormLeOne_leadingVarQuotient hGq m))
  have hsum : minCoordOrder ord lev N ≤ ord (∑ m, (lev N).e m * subst (lev N).e (leadingVarQuotient (G - C g0) m)) := by
    refine le_order_sum hord _ _ _ fun m _ => ⟨hq m, ?_⟩
    rw [order_mul hord (he m).1 (coeffsNormLeOne_subst _ he _ (coeffsNormLeOne_leadingVarQuotient hGq m))]
    exact le_add_right (Finset.inf_le (Finset.mem_univ m))
  rw [hsub]
  have := (hord.1 (C g0) _ (coeffsNormLeOne_C hg0.le) (coeffsNormLeOne_sum Finset.univ _ fun m _ => hq m)).2
  rw [order_C_of_norm_lt_one hord hg0, min_eq_right le_top] at this
  exact hsum.trans this

lemma minCoordOrder_ne_top [Fact p.Prime] [CharP P p] (N : ℕ) : minCoordOrder ord lev N ≠ ⊤ := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨m, hm⟩ := hord.2.2.2.2
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hm
  have hf : IsIntegralInLevel T i p N ((X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p ^ N) := ⟨coeffsNormLeOne_pow (coeffsNormLeOne_X m) _, isKilledByHasseDerivs_pow_char_pow i N _⟩
  have h1 : ‖constantCoeff ((X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p ^ N)‖ < 1 := by
    rw [map_pow, constantCoeff_X, zero_pow (pow_pos hp.pos N).ne']; simp
  have := minCoordOrder_le_order_of_norm_constantCoeff_lt_one hord lev N _ hf h1
  rw [order_pow hord (coeffsNormLeOne_X m), ← hk, ← Nat.cast_mul] at this
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) this

lemma minCoordOrder_ne_zero (N : ℕ) : minCoordOrder ord lev N ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_minCoordOrder_eq_order_coords (ord := ord) lev N
  rw [hm]
  intro h
  have := (hord.2.1 _ (coeffsNormLeOne_coords_and_constantCoeff_eq_zero lev N m).1).1 h
  rw [(coeffsNormLeOne_coords_and_constantCoeff_eq_zero lev N m).2, norm_zero] at this
  exact zero_ne_one this

lemma pow_dvd_minCoordOrder_toNat [Fact p.Prime] [CharP P p] (N : ℕ) : p ^ N ∣ (minCoordOrder ord lev N).toNat := by
  obtain ⟨m, hm⟩ := exists_minCoordOrder_eq_order_coords (ord := ord) lev N
  refine hord.2.2.2.1 N _ (coeffsNormLeOne_coords_and_constantCoeff_eq_zero lev N m).1 (isIntegralInLevel_of_isIntegralCoordinateSystem (lev N).crd m).2 _ ?_
  rw [← hm, ENat.natCast_toNat (minCoordOrder_ne_top hord lev N)]

lemma minCoordOrder_succ_le_mul [Fact p.Prime] [CharP P p] (N : ℕ) :
    minCoordOrder ord lev (N + 1) ≤ p * minCoordOrder ord lev N := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨m, hm⟩ := exists_minCoordOrder_eq_order_coords (ord := ord) lev N
  have hb := coeffsNormLeOne_coords_and_constantCoeff_eq_zero lev N m
  have hf : IsIntegralInLevel T i p (N + 1) ((lev N).e m ^ p) :=
    ⟨coeffsNormLeOne_pow hb.1 _, isKilledByHasseDerivs_pow_char i N _ (isIntegralInLevel_of_isIntegralCoordinateSystem (lev N).crd m).2⟩
  have h1 : ‖constantCoeff ((lev N).e m ^ p)‖ < 1 := by
    rw [map_pow, hb.2, zero_pow hp.ne_zero]; simp
  have := minCoordOrder_le_order_of_norm_constantCoeff_lt_one hord lev (N + 1) _ hf h1
  rwa [order_pow hord hb.1, ← hm] at this

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {i : Fin j} {p : ℕ} [Fact p.Prime] [CharP P p]
  [Infinite P] {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ord : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P → ℕ∞}

variable (T i p) in
def integralLevelSubring (q : ℕ) : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  carrier := {x | IsIntegralInLevel T i p q x}
  mul_mem' ha hb := ⟨coeffsNormLeOne_mul ha.1 hb.1, isKilledByHasseDerivs_mul i _ ha.2 hb.2⟩
  one_mem' := ⟨coeffsNormLeOne_one, isKilledByHasseDerivs_one i _⟩
  add_mem' ha hb := ⟨coeffsNormLeOne_add ha.1 hb.1, isKilledByHasseDerivs_add i _ ha.2 hb.2⟩
  zero_mem' := ⟨coeffsNormLeOne_zero, by simpa using isKilledByHasseDerivs_C (T := T) i (p ^ q) (0 : P)⟩
  neg_mem' := fun {x} ha => ⟨coeffsNormLeOne_neg ha.1, fun n h0 hn => by
    show hasseDerivAlong T i n (-x) = 0
    rw [show hasseDerivAlong T i n (-x) = -hasseDerivAlong T i n x from hasseDeriv_neg _ _, hasseDerivAlong_eq_zero_of_isKilledByHasseDerivs ha.2 h0 hn, neg_zero]⟩

omit [Fact p.Prime] [CharP P p] [Infinite P] in
lemma mem_integralLevelSubring_iff (q : ℕ) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : x ∈ integralLevelSubring T i p q ↔ IsIntegralInLevel T i p q x := Iff.rfl

variable (T i) in
noncomputable def normalizedIterDeriv (q : ℕ) (κ : P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+ Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P where
  toFun x := κ⁻¹ • hasseDerivAlong T i q x
  map_zero' := by simp [hasseDerivAlong_map_zero]
  map_add' x y := by simp [hasseDerivAlong_add, smul_add]

omit [IsUltrametricDist P] [Fact p.Prime] [CharP P p] [Infinite P] in
lemma normalizedIterDeriv_apply (q : ℕ) (κ : P) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : normalizedIterDeriv T i q κ x = κ⁻¹ • hasseDerivAlong T i q x := rfl

omit [IsUltrametricDist P] [Fact p.Prime] [CharP P p] [Infinite P] in
lemma iterate_normalizedIterDeriv (q : ℕ) (κ : P) (k : ℕ) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    (⇑(normalizedIterDeriv T i q κ))^[k] x = (κ⁻¹) ^ k • (hasseDerivAlong T i q)^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, normalizedIterDeriv_apply, hasseDerivAlong_smul,
      smul_smul, ← pow_succ']

theorem norm_normalizingConstant_succ_eq_pow (H : TaylorMapHypotheses β T p) (hord : Desingularization.SemistableReduction.ArtinSchreierDiscs.IsOrderFunction p T i ord) (lev : ∀ N, LevelCoordinates T i p N)
    (N n : ℕ) (hn : 1 ≤ n) (h0 : minCoordOrder ord lev N = n) (h1 : minCoordOrder ord lev (N + 1) = (p * n : ℕ))
    (h2 : minCoordOrder ord lev (N + 1 + 1) = (p * (p * n) : ℕ)) :
    ‖(lev (N + 1)).κ‖ = ‖(lev N).κ‖ ^ p := by
  classical
  have hp := (Fact.out : p.Prime)
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p := mvPowerSeries_charP p
  have hpn : 1 ≤ p * n := Nat.mul_pos hp.pos hn
  have hH0 : ord ((lev N).e (lev N).m₀) = n := by
    obtain ⟨m, hm⟩ := exists_minCoordOrder_eq_order_coords (ord := ord) lev N
    by_cases hmm : m = (lev N).m₀
    · rw [← hmm, ← hm, h0]
    · exfalso
      have hb := coeffsNormLeOne_coords_and_constantCoeff_eq_zero lev N m
      have hf : IsIntegralInLevel T i p (N + 1) ((lev N).e m) := ⟨hb.1, (lev N).hW m hmm⟩
      have := minCoordOrder_le_order_of_norm_constantCoeff_lt_one hord lev (N + 1) _ hf (by rw [hb.2, norm_zero]; exact zero_lt_one)
      rw [h1, ← hm, h0, Nat.cast_le] at this
      nlinarith [hp.two_le]
  have hpos : 0 < p ^ (N + 1) := pow_pos hp.pos _
  have hκ' := (lev (N + 1)).hκ
  have hd : ∀ x ∈ integralLevelSubring T i p (N + 1),
      normalizedIterDeriv T i (p ^ (N + 1)) (lev (N + 1)).κ x ∈ integralLevelSubring T i p (N + 1) := by
    intro x hx
    rw [mem_integralLevelSubring_iff] at hx ⊢
    refine ⟨fun I => ?_, isKilledByHasseDerivs_smul i _ _ (isKilledByHasseDerivs_hasseDerivAlong H.isTaylor H.uniq i (N + 1) x hx.2)⟩
    rw [normalizedIterDeriv_apply, coeff_smul, norm_mul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.2 hκ'), mul_one]
    exact (lev (N + 1)).hbd x hx I
  have hleib : ∀ x ∈ integralLevelSubring T i p (N + 1), ∀ y ∈ integralLevelSubring T i p (N + 1),
      normalizedIterDeriv T i (p ^ (N + 1)) (lev (N + 1)).κ (x * y) =
        normalizedIterDeriv T i (p ^ (N + 1)) (lev (N + 1)).κ x * y +
          x * normalizedIterDeriv T i (p ^ (N + 1)) (lev (N + 1)).κ y := by
    intro x hx y hy
    rw [mem_integralLevelSubring_iff] at hx hy
    rw [normalizedIterDeriv_apply, normalizedIterDeriv_apply, normalizedIterDeriv_apply, hasseDerivAlong_mul_of_isKilledByHasseDerivs H.isTaylor.1 i _ hpos hx.2 hy.2, smul_add,
      smul_mul_assoc, mul_smul_comm]
  have hpp : ∀ x ∈ integralLevelSubring T i p (N + 1),
      (⇑(normalizedIterDeriv T i (p ^ (N + 1)) (lev (N + 1)).κ))^[p] x = 0 := by
    intro x _
    rw [iterate_normalizedIterDeriv, iterate_char_hasseDerivAlong_char_pow_eq_zero H.isTaylor H.uniq i (N + 1) x, smul_zero]
  have hH1S : (lev (N + 1)).e (lev (N + 1)).m₀ ∈ integralLevelSubring T i p (N + 1) :=
    isIntegralInLevel_of_isIntegralCoordinateSystem (lev (N + 1)).crd _
  have hH1c : constantCoeff ((lev (N + 1)).e (lev (N + 1)).m₀) = 0 := (coeffsNormLeOne_coords_and_constantCoeff_eq_zero lev (N + 1) _).2
  have hdH1 : normalizedIterDeriv T i (p ^ (N + 1)) (lev (N + 1)).κ ((lev (N + 1)).e (lev (N + 1)).m₀) = 1 := by
    rw [normalizedIterDeriv_apply, (lev (N + 1)).hH, smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hκ', map_one]
  have hH0S : (lev N).e (lev N).m₀ ^ p ∈ integralLevelSubring T i p (N + 1) :=
    ⟨coeffsNormLeOne_pow (coeffsNormLeOne_coords_and_constantCoeff_eq_zero lev N _).1 _, isKilledByHasseDerivs_pow_char i N _ (isIntegralInLevel_of_isIntegralCoordinateSystem (lev N).crd _).2⟩
  obtain ⟨c, hc, hdec⟩ := exists_eq_sum_mul_pow_of_iterate_eq_zero (integralLevelSubring T i p (N + 1))
    (normalizedIterDeriv T i (p ^ (N + 1)) (lev (N + 1)).κ) hd hleib hpp _ hH1S hdH1 _ hH0S
  have hc2 : ∀ a, IsIntegralInLevel T i p (N + 1 + 1) (c a) := by
    intro a
    have hm := (mem_integralLevelSubring_iff _ _).1 (hc a).1
    refine ⟨hm.1, isKilledByHasseDerivs_succ_of_hasseDerivAlong_eq_zero H.isTaylor H.uniq i (N + 1) _ hm.2 ?_⟩
    have : (lev (N + 1)).κ⁻¹ • hasseDerivAlong T i (p ^ (N + 1)) (c a) = 0 := (hc a).2
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hκ')
  have hc0 : constantCoeff (c ⟨0, hp.pos⟩) = 0 := by
    have := congrArg constantCoeff hdec
    rw [map_pow, (coeffsNormLeOne_coords_and_constantCoeff_eq_zero lev N _).2, zero_pow hp.ne_zero, map_sum,
      Finset.sum_eq_single ⟨0, hp.pos⟩] at this
    · simpa using this.symm
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      rw [map_mul, map_pow, hH1c, zero_pow this, mul_zero]
    · simp
  have hH1o : ((p * n : ℕ) : ℕ∞) ≤ ord ((lev (N + 1)).e (lev (N + 1)).m₀) := by
    rw [← h1]
    exact minCoordOrder_le_order_of_norm_constantCoeff_lt_one hord lev (N + 1) _ hH1S (by rw [hH1c, norm_zero]; exact zero_lt_one)
  have hunit : ‖constantCoeff (c ⟨1, hp.one_lt⟩)‖ = 1 := by
    refine le_antisymm ?_ ?_
    · have := (hc2 ⟨1, hp.one_lt⟩).1 0
      rwa [coeff_zero_eq_constantCoeff_apply] at this
    by_contra hlt
    push_neg at hlt
    have hbig : ((p * n + 1 : ℕ) : ℕ∞) ≤
        ord (∑ a, c a * (lev (N + 1)).e (lev (N + 1)).m₀ ^ (a : ℕ)) := by
      refine le_order_sum hord _ _ _ fun a _ => ⟨coeffsNormLeOne_mul (hc2 a).1 (coeffsNormLeOne_pow hH1S.1 _), ?_⟩
      rw [order_mul hord (hc2 a).1 (coeffsNormLeOne_pow hH1S.1 _), order_pow hord hH1S.1]
      by_cases ha : (a : ℕ) ≤ 1
      · have hca : ‖constantCoeff (c a)‖ < 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with h | h
          · rw [show a = ⟨0, hp.pos⟩ from Fin.ext h, hc0, norm_zero]; exact zero_lt_one
          · rw [show a = ⟨1, hp.one_lt⟩ from Fin.ext h]; exact hlt
        have := minCoordOrder_le_order_of_norm_constantCoeff_lt_one hord lev (N + 1 + 1) _ (hc2 a) hca
        rw [h2] at this
        refine le_trans ?_ (le_add_right this)
        rw [Nat.cast_le]; nlinarith [hp.two_le]
      · have h2a : ((2 : ℕ) : ℕ∞) ≤ ((a : ℕ) : ℕ∞) := Nat.cast_le.2 (by omega)
        calc ((p * n + 1 : ℕ) : ℕ∞) ≤ ((2 * (p * n) : ℕ) : ℕ∞) := Nat.cast_le.2 (by linarith)
          _ = ((2 : ℕ) : ℕ∞) * ((p * n : ℕ) : ℕ∞) := Nat.cast_mul _ _
          _ ≤ ((a : ℕ) : ℕ∞) * ord ((lev (N + 1)).e (lev (N + 1)).m₀) := mul_le_mul' h2a hH1o
          _ ≤ _ := le_add_left le_rfl
    rw [← hdec, order_pow hord (coeffsNormLeOne_coords_and_constantCoeff_eq_zero lev N _).1, hH0, ← Nat.cast_mul, Nat.cast_le] at hbig
    linarith
  have hLHS : normalizedIterDeriv T i (p ^ (N + 1)) (lev (N + 1)).κ ((lev N).e (lev N).m₀ ^ p) =
      C ((lev (N + 1)).κ⁻¹ * (lev N).κ ^ p) := by
    have h := hasseDerivAlong_pow_char_pow (T := T) i 1 (p ^ N) ((lev N).e (lev N).m₀)
    rw [pow_one, ← pow_succ', (lev N).hH] at h
    rw [normalizedIterDeriv_apply, h, smul_eq_C_mul, ← map_pow, ← map_mul]
  have hRHS : constantCoeff (normalizedIterDeriv T i (p ^ (N + 1)) (lev (N + 1)).κ
      (∑ a, c a * (lev (N + 1)).e (lev (N + 1)).m₀ ^ (a : ℕ))) =
        constantCoeff (c ⟨1, hp.one_lt⟩) := by
    rw [map_sum, map_sum, Finset.sum_eq_single ⟨1, hp.one_lt⟩]
    · have := map_mul_pow_succ_of_map_eq_zero (integralLevelSubring T i p (N + 1)) (normalizedIterDeriv T i (p ^ (N + 1)) (lev (N + 1)).κ) hleib hH1S
        hdH1 (hc ⟨1, hp.one_lt⟩).1 (hc _).2 0
      simp only [zero_add, pow_one, pow_zero, Nat.cast_one, one_mul, mul_one] at this
      simp only [pow_one]
      rw [this]
    · intro b _ hb
      cases hbk : (b : ℕ) with
      | zero =>
        rw [pow_zero, mul_one, (hc b).2, map_zero]
      | succ k =>
        rw [map_mul_pow_succ_of_map_eq_zero (integralLevelSubring T i p (N + 1)) (normalizedIterDeriv T i (p ^ (N + 1)) (lev (N + 1)).κ) hleib hH1S
          hdH1 (hc b).1 (hc b).2 k]
        have hk : k ≠ 0 := by
          intro h; apply hb; ext; simp [hbk, h]
        rw [map_mul, map_pow, hH1c, zero_pow hk, mul_zero]
    · simp
  have key := congrArg (fun x => constantCoeff (normalizedIterDeriv T i (p ^ (N + 1)) (lev (N + 1)).κ x)) hdec
  rw [hLHS, constantCoeff_C, hRHS] at key
  have := congrArg norm key
  rw [hunit, norm_mul, norm_inv, norm_pow, inv_mul_eq_one₀ (norm_ne_zero_iff.2 hκ')] at this
  exact this

end

end MinCoordinateOrder

open Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong.MinCoordinateOrder in
theorem eventually_norm_coeff_hasseDerivAlong_le {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime]
    [CharP P p] [Infinite P] {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    (H : TaylorMapHypotheses β T p) (i : Fin j) (ord : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P → ℕ∞) (hord : Desingularization.SemistableReduction.ArtinSchreierDiscs.IsOrderFunction p T i ord)
    (lev : ∀ N, LevelCoordinates T i p N) :
    ∃ N₀, ∀ l, ∀ f, IsIntegralInLevel T i p (N₀ + l) f → ∀ I, ‖coeff I (hasseDerivAlong T i (p ^ (N₀ + l)) f)‖ ≤ ‖(lev N₀).κ‖ ^ (p ^ l) := by
  classical
  have hp := (Fact.out : p.Prime)
  let n : ℕ → ℕ := fun N => (minCoordOrder ord lev N).toNat
  have hn : ∀ N, minCoordOrder ord lev N = n N := fun N => (ENat.natCast_toNat (minCoordOrder_ne_top hord lev N)).symm
  have hn1 : ∀ N, 1 ≤ n N := by
    intro N
    rcases Nat.eq_zero_or_pos (n N) with h | h
    · exact absurd (by rw [hn N, h, Nat.cast_zero]) (minCoordOrder_ne_zero hord lev N)
    · exact h
  have hdvd : ∀ N, p ^ N ∣ n N := pow_dvd_minCoordOrder_toNat hord lev
  have hsucc : ∀ N, n (N + 1) ≤ p * n N := by
    intro N
    have := minCoordOrder_succ_le_mul hord lev N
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
    norm_normalizingConstant_succ_eq_pow H hord lev N (n N) (hn1 N) (hn N) (by rw [hn, hstab N hN])
      (by rw [hn, hstab (N + 1) (by omega), hstab N hN])
  have hpow : ∀ l, ‖(lev (N₀ + l)).κ‖ = ‖(lev N₀).κ‖ ^ p ^ l := by
    intro l
    induction l with
    | zero => simp
    | succ l ih => rw [← add_assoc, hk _ (by omega), ih, ← pow_mul, pow_succ]
  refine ⟨N₀, fun l f hf I => ?_⟩
  rw [← hpow l]
  exact (lev (N₀ + l)).hbd f hf I

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
