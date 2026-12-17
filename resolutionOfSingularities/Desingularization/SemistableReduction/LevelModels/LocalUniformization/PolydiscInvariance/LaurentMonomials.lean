import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_span_singleton (R : Subalgebra vk.integer K) (a x : K) :
    x ∈ span R {a} ↔ ∃ r ∈ R, x = r * a := by
  unfold span; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem radical_singleton_subset_of_pow_mem_span (R : Subalgebra vk.integer K) {a b : K} (N : ℕ) (h : a ^ N ∈ span R {b}) :
    radical R {a} ⊆ radical R {b} := by
  rintro f ⟨hf, n, hn⟩
  rw [mem_span_singleton] at h hn
  obtain ⟨s, hs, hsb⟩ := h
  obtain ⟨r, hr, hra⟩ := hn
  refine ⟨hf, n * N, (mem_span_singleton R _ _).2 ⟨r ^ N * s, R.mul_mem (R.pow_mem hr N) hs, ?_⟩⟩
  rw [pow_mul, hra, mul_pow, hsb]; ring

noncomputable def laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : K := ((∏ i, e i ^ a i : Kˣ) : K)

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : laurentMonomial e (Pi.single i 1) = e i := by
  classical
  unfold laurentMonomial
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem laurentMonomial_const {r : ℕ} (e : Fin r → Kˣ) (N : ℕ) : laurentMonomial e (fun _ => (N : ℤ)) = (∏ i, (e i : K)) ^ N := by
  simp [laurentMonomial, Finset.prod_pow]

theorem laurentMonomial_mem_of_nonneg (R : Subalgebra vk.integer K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ R)
    (a : Fin r → ℤ) (ha : ∀ i, 0 ≤ a i) : laurentMonomial e a ∈ R := by
  unfold laurentMonomial; rw [Units.coe_prod]; refine R.prod_mem fun i _ => ?_
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (ha i)
  rw [hn, zpow_natCast, Units.val_pow_eq_pow_val]; exact R.pow_mem (he i) n

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

def nonnegOrthant (r : ℕ) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | ∀ i, 0 ≤ a i}
  add_mem' := fun ha hb i => add_nonneg (ha i) (hb i)
  zero_mem' := fun _ => le_refl 0

theorem exists_nsmul_one_sub_mem_nonnegOrthant {r : ℕ} (a : Fin r → ℤ) : ∃ n : ℕ, n • (fun _ => (1 : ℤ)) - a ∈ nonnegOrthant r := by
  refine ⟨∑ i, (a i).toNat, fun i => ?_⟩
  have h1 : (a i).toNat ≤ ∑ j, (a j).toNat :=
    Finset.single_le_sum (f := fun j => (a j).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : a i ≤ ((a i).toNat : ℤ) := Int.self_le_toNat (a i)
  have h3 : ((a i).toNat : ℤ) ≤ ((∑ j, (a j).toNat : ℕ) : ℤ) := by exact_mod_cast h1
  rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, mul_one]
  omega

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem algebraMap_mem_of_le_one (R : Subalgebra vk.integer K) {a : k} (ha : vk a ≤ 1) : algebraMap k K a ∈ R :=
  R.algebraMap_mem (⟨a, ha⟩ : vk.integer)

theorem mul_mem_span_of_mem (R : Subalgebra vk.integer K) {S : Set K} {a g : K} (ha : a ∈ R) (hg : g ∈ S) :
    a * g ∈ Submodule.span R S :=
  Submodule.smul_mem _ (⟨a, ha⟩ : R) (Submodule.subset_span hg)

theorem not_inv_le_one_of_lt_one {c : k} (hc0 : c ≠ 0) (hc : vk c < 1) : ¬ vk c⁻¹ ≤ 1 := by
  rw [map_inv₀]; intro h
  exact absurd hc (not_lt.2 ((inv_le_one₀ (vk.pos_iff.2 hc0)).1 h))

theorem radical_algebraMap_subset_of_valuation_lt_one (R : Subalgebra vk.integer K) {a b : k} (ha : vk a < 1) (hb0 : b ≠ 0) :
    radical R {algebraMap k K a} ⊆ radical R {algebraMap k K b} := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (vk.pos_iff.2 hb0) ha
  apply radical_singleton_subset_of_pow_mem_span R N
  rw [mem_span_singleton]
  refine ⟨algebraMap k K (a ^ N / b), algebraMap_mem_of_le_one R ?_, ?_⟩
  · rw [map_div₀, map_pow]; exact (div_le_one₀ (vk.pos_iff.2 hb0)).2 hN.le
  · rw [← map_pow, ← map_mul, div_mul_cancel₀ _ hb0]

theorem laurentMonomial_neg_one {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e (fun _ => -1) = (∏ i, (e i : K))⁻¹ := by
  simp [laurentMonomial, Finset.prod_inv_distrib]

theorem exists_laurentMonomial_eq_mul_of_nonneg_ne_zero (R : Subalgebra vk.integer K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ R) (b : Fin r → ℤ)
    (hb : ∀ i, 0 ≤ b i) (hb0 : b ≠ 0) : ∃ i, ∃ g ∈ R, laurentMonomial e b = g * e i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hb0
  have hai : 1 ≤ b i := by have := hb i; have : b i ≠ 0 := hi; omega
  refine ⟨i, laurentMonomial e (b - Pi.single i 1), laurentMonomial_mem_of_nonneg R e he _ ?_, ?_⟩
  · intro l; by_cases hl : l = i
    · subst hl; simp; exact hai
    · simp [hl]; exact hb l
  · rw [← laurentMonomial_single e i, ← laurentMonomial_add]; simp

def standardSimplexVertices (r : ℕ) (ϖ : kˣ) : Fin (r + 1) → Fin r → kˣ := Fin.cons (fun _ => 1) fun i j => if j = i then ϖ else 1

theorem mem_polytopeMonoid_standardSimplexVertices {r : ℕ} (ϖ : k) (h0 : ϖ ≠ 0) (q : k × (Fin r → ℤ)) :
    q ∈ polytopeMonoid vk (standardSimplexVertices r (Units.mk0 ϖ h0)) ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * ϖ ^ q.2 i) ≤ 1 := by
  classical
  have e0 : ((∏ i, standardSimplexVertices r (Units.mk0 ϖ h0) 0 i ^ q.2 i : kˣ) : k) = 1 := by simp [standardSimplexVertices]
  have e1 : ∀ j : Fin r, ((∏ i, standardSimplexVertices r (Units.mk0 ϖ h0) j.succ i ^ q.2 i : kˣ) : k) = ϖ ^ q.2 j := by
    intro j
    rw [Finset.prod_eq_single j (fun i _ hi => by simp [standardSimplexVertices, hi]) (by simp)]
    simp [standardSimplexVertices]
  constructor
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · have := h 0; rw [e0, mul_one] at this; exact this
    · have := h j.succ; rw [e1] at this; exact this
  · rintro ⟨ha, hb⟩ s
    refine Fin.cases ?_ (fun j => ?_) s
    · rw [e0, mul_one]; exact ha
    · rw [e1]; exact hb j

theorem eq_zero_of_mem_simplexMonoid_of_inv_mem {r : ℕ} {ϖ : k} (h0 : ϖ ≠ 0) (h1 : vk ϖ < 1) (q : k × (Fin r → ℤ))
    (hq : vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * ϖ ^ q.2 i) ≤ 1) (hq0 : q.1 ≠ 0)
    (hq' : vk q.1⁻¹ ≤ 1 ∧ ∀ i, vk (q.1⁻¹ * ϖ ^ (-q.2) i) ≤ 1) : q.2 = 0 := by
  have hp : 0 < vk q.1 := vk.pos_iff.2 hq0
  have hv : vk q.1 = 1 :=
    le_antisymm hq.1 (by have := hq'.1; rw [map_inv₀] at this; exact (inv_le_one₀ hp).1 this)
  funext i
  have a := hq.2 i
  have b := hq'.2 i
  rw [map_mul, hv, one_mul, map_zpow₀] at a
  rw [map_mul, map_inv₀, hv, inv_one, one_mul, Pi.neg_apply, zpow_neg, map_inv₀, map_zpow₀] at b
  have hϖ : 0 < vk ϖ := vk.pos_iff.2 h0
  have e1 : vk ϖ ^ q.2 i = 1 := le_antisymm a ((inv_le_one₀ (zpow_pos hϖ _)).1 b)
  exact (zpow_eq_one_iff_right₀ hϖ.le h1.ne).1 e1

theorem exists_nat_valuation_le_one_and_add_nonneg {r : ℕ} (ϖ : k) (q : k × (Fin r → ℤ)) (hq : vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * ϖ ^ q.2 i) ≤ 1) :
    ∃ n : ℕ, vk (q.1 * ϖ ^ (-(n : ℤ))) ≤ 1 ∧ ∀ i, 0 ≤ (q.2 + (fun _ => (n : ℤ)) : Fin r → ℤ) i := by
  refine ⟨Finset.univ.sup fun i => (-q.2 i).toNat, ?_, fun i => ?_⟩
  · refine Finset.sup_induction (p := fun n : ℕ => vk (q.1 * ϖ ^ (-(n : ℤ))) ≤ 1) ?_ ?_ ?_
    · show vk (q.1 * ϖ ^ (-((0 : ℕ) : ℤ))) ≤ 1
      simpa using hq.1
    · intro a ha b hb
      rcases le_total a b with h | h
      · rw [sup_eq_right.2 h]; exact hb
      · rw [sup_eq_left.2 h]; exact ha
    · intro i _
      show vk (q.1 * ϖ ^ (-(((-q.2 i).toNat : ℕ) : ℤ))) ≤ 1
      rcases le_total 0 (q.2 i) with h | h
      · have h' : -(((-q.2 i).toNat : ℕ) : ℤ) = 0 := by omega
        rw [h']; simpa using hq.1
      · have h' : -(((-q.2 i).toNat : ℕ) : ℤ) = q.2 i := by omega
        rw [h']; exact hq.2 i
  · have h1 : (-q.2 i).toNat ≤ Finset.univ.sup fun i => (-q.2 i).toNat :=
      Finset.le_sup (f := fun i => (-q.2 i).toNat) (Finset.mem_univ i)
    have h2 : -q.2 i ≤ ((-q.2 i).toNat : ℤ) := Int.self_le_toNat _
    have h3 : ((-q.2 i).toNat : ℤ) ≤ ((Finset.univ.sup fun i => (-q.2 i).toNat : ℕ) : ℤ) := by
      exact_mod_cast h1
    rw [Pi.add_apply]
    linarith

theorem monomialTerm_eq_mul_pow_mul_laurentMonomial {r : ℕ} (e : Fin r → Kˣ) {ϖ : k} (h0 : ϖ ≠ 0) (q : k × (Fin r → ℤ)) (n : ℕ) :
    monomialTerm e q = algebraMap k K (q.1 * ϖ ^ (-(n : ℤ))) * (algebraMap k K ϖ / ∏ i, (e i : K)) ^ n *
      laurentMonomial e (q.2 + fun _ => (n : ℤ)) := by
  have hϖ : algebraMap k K ϖ ≠ 0 := (map_ne_zero _).2 h0
  have hP : (∏ i, (e i : K)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (e i).ne_zero
  rw [laurentMonomial_add, laurentMonomial_const, map_mul, map_zpow₀, zpow_neg, zpow_natCast, div_pow]
  show algebraMap k K q.1 * laurentMonomial e q.2 = _
  field_simp

section
variable {r : ℕ} (e : Fin r → Kˣ) {ϖ : k} (h0 : ϖ ≠ 0) (h1 : vk ϖ < 1) {Q : Set (k × (Fin r → ℤ))}
  (hQ : ∀ q : k × (Fin r → ℤ), q ∈ Q ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * ϖ ^ q.2 i) ≤ 1)
include hQ

theorem algebraMap_mem_nonunitTerms {c : k} (hc0 : c ≠ 0) (hc : vk c < 1) :
    algebraMap k K c ∈ {f | ∃ q ∈ Q, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ Q ∧ f = monomialTerm e q} := by
  refine ⟨(c, 0), (hQ _).2 ⟨hc.le, fun i => by simpa using hc.le⟩, hc0,
    fun h => not_inv_le_one_of_lt_one hc0 hc ((hQ _).1 h).1, ?_⟩
  simp [monomialTerm]

include h0 h1

theorem simplexConstant_div_prod_mem_nonunitTerms : algebraMap k K ϖ / ∏ i, (e i : K) ∈
    {f | ∃ q ∈ Q, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ Q ∧ f = monomialTerm e q} := by
  refine ⟨(ϖ, fun _ => -1), (hQ _).2 ⟨h1.le, fun i => by simp [h0]⟩, h0,
    fun h => not_inv_le_one_of_lt_one h0 h1 ((hQ _).1 h).1, ?_⟩
  show _ = algebraMap k K ϖ * laurentMonomial e (fun _ => -1)
  rw [laurentMonomial_neg_one, div_eq_mul_inv]

theorem coe_mem_nonunitTerms (i : Fin r) : (e i : K) ∈ {f | ∃ q ∈ Q, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ Q ∧ f = monomialTerm e q} := by
  refine ⟨(1, Pi.single i 1), (hQ _).2 ⟨by simp, fun j => ?_⟩, one_ne_zero, fun h => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj; simpa using h1.le
    · simp [hj]
  · have := ((hQ _).1 h).2 i
    simp only [inv_one, one_mul, Pi.neg_apply, Pi.single_eq_same, zpow_neg, zpow_one] at this
    exact not_inv_le_one_of_lt_one h0 h1 this
  · show _ = algebraMap k K 1 * laurentMonomial e (Pi.single i 1)
    rw [laurentMonomial_single, map_one, one_mul]

theorem span_nonunitMonomialTerms_union_eq_span (R : Subalgebra vk.integer K) {c : ℕ} (he : ∀ i, (e i : K) ∈ R)
    (hx0 : algebraMap k K ϖ / ∏ i, (e i : K) ∈ R) (y : Fin c → K) :
    span R ({f | ∃ q ∈ Q, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ Q ∧ f = monomialTerm e q} ∪ Set.range y) =
      span R ({f | ∃ c : k, vk c < 1 ∧ f = algebraMap k K c} ∪ {algebraMap k K ϖ / ∏ i, (e i : K)} ∪
        Set.range (fun i => (e i : K)) ∪ Set.range y) := by
  unfold span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f (⟨q, hq, hq0, hqi, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨n, hn1, hn2⟩ := exists_nat_valuation_le_one_and_add_nonneg ϖ q ((hQ q).1 hq)
      rw [SetLike.mem_coe, monomialTerm_eq_mul_pow_mul_laurentMonomial e h0 q n]
      have hcR := algebraMap_mem_of_le_one R (K := K) hn1
      have hMR := laurentMonomial_mem_of_nonneg R e he _ hn2
      rcases lt_or_eq_of_le hn1 with hlt | heq
      · rw [mul_assoc, mul_comm]
        exact mul_mem_span_of_mem R (R.mul_mem (R.pow_mem hx0 n) hMR) (Or.inl (Or.inl (Or.inl ⟨_, hlt, rfl⟩)))
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · by_cases hb0 : q.2 = 0
          · exfalso; apply hqi
            have hv : vk q.1 = 1 := by simpa using heq
            refine (hQ _).2 ⟨by simp [hv], fun i => by simp [hb0, hv]⟩
          · obtain ⟨i, g, hg, hgi⟩ := exists_laurentMonomial_eq_mul_of_nonneg_ne_zero R e he _ hn2
              (fun h => hb0 (funext fun i => by have := congrFun h i; simpa using this))
            rw [hgi, ← mul_assoc]
            exact mul_mem_span_of_mem R (R.mul_mem (R.mul_mem hcR (R.pow_mem hx0 _)) hg) (Or.inl (Or.inr ⟨i, rfl⟩))
        · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          rw [pow_succ, show ∀ a b c d : K, a * (b * c) * d = (a * b * d) * c from fun a b c d => by ring]
          exact mul_mem_span_of_mem R (R.mul_mem (R.mul_mem hcR (R.pow_mem hx0 _)) hMR)
            (Or.inl (Or.inl (Or.inr rfl)))
    · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro f (((⟨c, hc, rfl⟩ | rfl) | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · by_cases hc0 : c = 0
      · rw [hc0, map_zero]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Or.inl (algebraMap_mem_nonunitTerms e hQ hc0 hc))
    · exact Submodule.subset_span (Or.inl (simplexConstant_div_prod_mem_nonunitTerms e h0 h1 hQ))
    · exact Submodule.subset_span (Or.inl (coe_mem_nonunitTerms e h0 h1 hQ i))
    · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

end

theorem boundaryCoord_mem_nonunitsIn {η : SeminormPoint vk K} (C : FramedSemistableRing η) (i : Fin C.r) : C.x i ∈ nonunitsIn C.R := by
  rw [C.maxl]; exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

noncomputable def coordinateUnits {η : SeminormPoint vk K} (C : FramedSemistableRing η) : Fin C.r → Kˣ := fun i => Units.mk0 (C.x i) (C.x_ne i)

theorem laurentMonomial_coordinateUnits {η : SeminormPoint vk K} (C : FramedSemistableRing η) (a : Fin C.r → ℤ) : laurentMonomial (coordinateUnits C) a = ∏ i, C.x i ^ a i := by
  simp [laurentMonomial, coordinateUnits, Units.coe_prod, Units.val_zpow_eq_zpow_val]

theorem nonunitsIn_ring_eq_span_of_numFrame_eq_zero {η : SeminormPoint vk K} (C : FramedSemistableRing η) (hs : C.s = 0) :
    nonunitsIn C.R = span C.R ({f | ∃ c : k, vk c < 1 ∧ f = algebraMap k K c} ∪
      {algebraMap k K C.ϖ / ∏ i, (coordinateUnits C i : K)} ∪
      Set.range (fun i => (coordinateUnits C i : K)) ∪ Set.range C.y) := by
  haveI : IsEmpty (Fin C.s) := by rw [hs]; infer_instance
  rw [C.maxl, Set.range_eq_empty C.x', Set.union_empty]
  rfl

noncomputable def logCoordOfSemistable {η : SeminormPoint vk K} (C : FramedSemistableRing η) (πR : Set K) (hs : C.s = 0)
    (hrad : radical C.R πR = radical C.R {algebraMap k K C.ϖ * ∏ j, C.x' j}) : LogCoordinates C.R πR where
  r := C.r
  c := C.c
  d := C.d
  m := C.r + 1
  e := coordinateUnits C
  t := standardSimplexVertices C.r (Units.mk0 C.ϖ C.ϖne)
  y := C.y
  W := C.W
  hor := fun h => absurd h (Nat.succ_ne_zero _)
  sharp := fun q hq hq0 hq' => eq_zero_of_mem_simplexMonoid_of_inv_mem C.ϖne C.ϖlt q ((mem_polytopeMonoid_standardSimplexVertices C.ϖ C.ϖne q).1 hq) hq0 ((mem_polytopeMonoid_standardSimplexVertices C.ϖ C.ϖne _).1 hq')
  maxl := (nonunitsIn_ring_eq_span_of_numFrame_eq_zero C hs).trans (span_nonunitMonomialTerms_union_eq_span (coordinateUnits C) C.ϖne C.ϖlt (mem_polytopeMonoid_standardSimplexVertices C.ϖ C.ϖne) C.R (fun i => (boundaryCoord_mem_nonunitsIn C i).1) C.x0 C.y).symm
  res := C.res
  sep := C.sep
  dim := by have := C.dim; rw [hs] at this; exact this
  bdry := ⟨C.ϖ, C.ϖne, C.ϖlt, by
    haveI : IsEmpty (Fin C.s) := by rw [hs]; infer_instance
    rw [hrad, Finset.univ_eq_empty, Finset.prod_empty, mul_one]⟩

end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_logCoordinates_of_numFrame_eq_zero : ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) (πR : Set K), C.s = 0 →
    radical C.R πR = radical C.R {algebraMap k K C.ϖ * ∏ j, C.x' j} →
    ∃ (L : LogCoordinates C.R πR) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d),
      (∀ q, q ∈ L.monoid ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * C.ϖ ^ q.2 i) ≤ 1) ∧
      (∀ i, (L.e i : K) = C.x (Fin.cast hr i)) ∧ (∀ i, L.y i = C.y (Fin.cast hc i)) ∧
      ∀ i, L.W i = C.W (Fin.cast hd i) := by
  intro K _ _ η C πR hs hrad
  exact ⟨logCoordOfSemistable C πR hs hrad, rfl, rfl, rfl, mem_polytopeMonoid_standardSimplexVertices C.ϖ C.ϖne,
    fun i => Units.val_mk0 (C.x_ne i), fun i => rfl, fun i => rfl⟩

theorem exists_framedSemistableRing_of_isSemistable : ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} {R : Subalgebra vk.integer K} {πR : Set K}
    (L : LogCoordinates R πR), IsPoint R → η.HasCenter R →
    L.IsSemistable → L.m ≠ 0 → ∃ (C : FramedSemistableRing η) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d), C.R = R ∧
      radical R πR = radical R {algebraMap k K C.ϖ * ∏ j, C.x' j} ∧
      (∀ i, (L.e i : K) = C.x (Fin.cast hr i)) ∧ (∀ i, L.y i = C.y (Fin.cast hc i)) ∧
      (∀ i, L.W i = C.W (Fin.cast hd i)) ∧ C.s = 0 := by
  intro K _ _ η R πR L hpt hcen hSS hm
  obtain ⟨ϖ, h0, h1, hQ⟩ := hSS.resolve_left hm
  have hgen : ∀ f ∈ {f | ∃ q ∈ L.monoid, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ L.monoid ∧ f = monomialTerm L.e q}, f ∈ R := by
    intro f hf
    have : f ∈ nonunitsIn R := by rw [L.maxl]; exact Submodule.subset_span (Or.inl hf)
    exact this.1
  have heR : ∀ i, (L.e i : K) ∈ R := fun i => hgen _ (coe_mem_nonunitTerms L.e h0 h1 hQ i)
  have hx0 : algebraMap k K ϖ / ∏ i, (L.e i : K) ∈ R := hgen _ (simplexConstant_div_prod_mem_nonunitTerms L.e h0 h1 hQ)
  have hmaxl : nonunitsIn R = span R ({f | ∃ c : k, vk c < 1 ∧ f = algebraMap k K c} ∪
      {algebraMap k K ϖ / ∏ i, (L.e i : K)} ∪ Set.range (fun i => (L.e i : K)) ∪ Set.range L.y ∪
      Set.range (fun _ : Fin 0 => (1 : K))) := by
    rw [Set.range_eq_empty (fun _ : Fin 0 => (1 : K)), Set.union_empty,
      ← span_nonunitMonomialTerms_union_eq_span L.e h0 h1 hQ R heR hx0 L.y]
    exact L.maxl
  refine ⟨{
      r := L.r, c := L.c, d := L.d, R := R, x := fun i => L.e i, y := L.y, W := L.W, pt := hpt,
      cen := hcen, x_ne := fun i => (L.e i).ne_zero, ϖ := ϖ, ϖne := h0, ϖlt := h1, x0 := hx0,
      maxl := hmaxl, res := L.res, sep := L.sep, dim := L.dim },
    rfl, rfl, rfl, rfl, ?_, fun i => rfl, fun i => rfl, fun i => rfl, rfl⟩
  obtain ⟨ϖ', h0', h1', hrad⟩ := L.bdry
  show radical R πR = radical R {algebraMap k K ϖ * ∏ _j : Fin 0, (1 : K)}
  rw [hrad, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact Set.Subset.antisymm (radical_algebraMap_subset_of_valuation_lt_one R h1' h0) (radical_algebraMap_subset_of_valuation_lt_one R h1 h0')

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates
