import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.PowerMultipliers
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def powMulSubmodule (A O : Subalgebra vk.integer K) (hAO : A ≤ O) (b : K) (d : ℕ) : Submodule A K where
  carrier := {x | ∃ y ∈ O, x = b ^ d * y}
  add_mem' := by
    rintro x x' ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    exact ⟨y + y', O.add_mem hy hy', by ring⟩
  zero_mem' := ⟨0, O.zero_mem, by simp⟩
  smul_mem' := by
    rintro c x ⟨y, hy, rfl⟩
    refine ⟨(c : K) * y, O.mul_mem (hAO c.2) hy, ?_⟩
    show (c : K) • (b ^ d * y) = _
    rw [smul_eq_mul]; ring

lemma span_pow_le_powMulSubmodule {A O : Subalgebra vk.integer K} (hAO : A ≤ O) {S : Set K} {b : K}
    (hS : ∀ s ∈ S, ∃ y ∈ O, s = b * y) (d : ℕ) : Submodule.span A S ^ d ≤ powMulSubmodule A O hAO b d := by
  induction d with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact ⟨1, O.one_mem, by simp⟩
  | succ d ih =>
    rw [pow_succ]
    refine Submodule.mul_le.mpr fun m hm n hn => ?_
    obtain ⟨y, hy, rfl⟩ := ih hm
    have hn' : n ∈ powMulSubmodule A O hAO b 1 := by
      refine (Submodule.span_le.mpr fun s hs => ?_) hn
      obtain ⟨y', hy', rfl⟩ := hS s hs
      exact ⟨y', hy', by ring⟩
    obtain ⟨y', hy', rfl⟩ := hn'
    exact ⟨y * y', O.mul_mem hy hy', by ring⟩

lemma exists_eq_pow_mul_of_mem_span_pow {A O : Subalgebra vk.integer K} (hAO : A ≤ O) {S : Set K} {b : K}
    (hS : ∀ s ∈ S, ∃ y ∈ O, s = b * y) (d : ℕ) {x : K}
    (hx : x ∈ span O ((Submodule.span A S ^ d : Submodule A K) : Set K)) : ∃ y ∈ O, x = b ^ d * y := by
  unfold span at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact span_pow_le_powMulSubmodule hAO hS d hx
  | zero => exact ⟨0, O.zero_mem, by simp⟩
  | add x x' _ _ h h' =>
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨y', hy', rfl⟩ := h'
    exact ⟨y + y', O.add_mem hy hy', by ring⟩
  | smul c x _ h =>
    obtain ⟨y, hy, rfl⟩ := h
    refine ⟨(c : K) * y, O.mul_mem c.2 hy, ?_⟩
    show (c : K) • (b ^ d * y) = _
    rw [smul_eq_mul]; ring

lemma pow_mem_span_pow {A : Subalgebra vk.integer K} {S : Set K} {a : K} (ha : a ∈ S) (d : ℕ) :
    a ^ d ∈ (Submodule.span A S ^ d : Submodule A K) :=
  Submodule.pow_mem_pow _ (Submodule.subset_span ha) d

def powerMultiplierSet (A : Subalgebra vk.integer K) (S : Set K) (a : K) : Set K :=
  {c | ∃ e, ∀ d ≥ e, c * a ^ d ∈ (Submodule.span A S ^ d : Submodule A K)}

lemma mem_powerMultiplierSet_of_mem {A : Subalgebra vk.integer K} {S : Set K} {a : K} (ha : a ∈ S) {x : K} (hx : x ∈ A) : x ∈ powerMultiplierSet A S a := by
  refine ⟨0, fun d _ => ?_⟩
  have := Submodule.smul_mem _ (⟨x, hx⟩ : A) (pow_mem_span_pow (A := A) ha d)
  exact this

lemma add_mem_powerMultiplierSet {A : Subalgebra vk.integer K} {S : Set K} {a c c' : K} (hc : c ∈ powerMultiplierSet A S a) (hc' : c' ∈ powerMultiplierSet A S a) :
    c + c' ∈ powerMultiplierSet A S a := by
  obtain ⟨e, he⟩ := hc
  obtain ⟨e', he'⟩ := hc'
  refine ⟨max e e', fun d hd => ?_⟩
  rw [add_mul]
  exact Submodule.add_mem _ (he d (le_of_max_le_left hd)) (he' d (le_of_max_le_right hd))

lemma mul_mem_powerMultiplierSet {A : Subalgebra vk.integer K} {S : Set K} {a c c' : K} (hc : c ∈ powerMultiplierSet A S a) (hc' : c' ∈ powerMultiplierSet A S a) :
    c * c' ∈ powerMultiplierSet A S a := by
  obtain ⟨e, he⟩ := hc
  obtain ⟨e', he'⟩ := hc'
  refine ⟨e + e', fun d hd => ?_⟩
  have h := Submodule.mul_mem_mul (he e le_rfl) (he' (d - e) (by omega))
  rw [← pow_add, show e + (d - e) = d by omega] at h
  convert h using 1
  rw [show a ^ d = a ^ e * a ^ (d - e) by rw [← pow_add]; congr 1; omega]; ring

def powerMultiplierSubalgebra (A : Subalgebra vk.integer K) (S : Set K) (a : K) (ha : a ∈ S) : Subalgebra vk.integer K where
  carrier := powerMultiplierSet A S a
  mul_mem' := mul_mem_powerMultiplierSet
  add_mem' := add_mem_powerMultiplierSet
  algebraMap_mem' r := mem_powerMultiplierSet_of_mem ha (A.algebraMap_mem r)

lemma mem_powerMultiplierSet_of_mem_adjoin {A : Subalgebra vk.integer K} {S : Set K} {a : K} (ha : a ∈ S) (ha0 : a ≠ 0) {c : K}
    (hc : c ∈ Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / a) '' S)) : c ∈ powerMultiplierSet A S a := by
  have : Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / a) '' S) ≤ powerMultiplierSubalgebra A S a ha := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact mem_powerMultiplierSet_of_mem ha hx
    · refine ⟨1, fun d hd => ?_⟩
      have h := Submodule.mul_mem_mul (Submodule.subset_span hs : s ∈ Submodule.span A S)
        (pow_mem_span_pow (A := A) ha (d - 1))
      rw [← pow_succ', show d - 1 + 1 = d by omega] at h
      convert h using 1
      rw [show a ^ d = a * a ^ (d - 1) by rw [← pow_succ']; congr 1; omega]
      field_simp
  exact this hc

lemma exists_mul_pow_mem_integralClosureIdeal {A : Subalgebra vk.integer K} {S : Set K} {a z : K} (ha : a ∈ S) (ha0 : a ≠ 0)
    (hz : IsIntegral (Algebra.adjoin vk.integer ((A : Set K) ∪ (fun f => f / a) '' S)) z) :
    ∃ e, ∀ d ≥ e, z * a ^ d ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K) := by
  obtain ⟨p, hm, hp⟩ := hz
  have hc : ∀ i, ∃ e, ∀ d ≥ e, (p.coeff i : K) * a ^ d ∈ (Submodule.span A S ^ d : Submodule A K) :=
    fun i => mem_powerMultiplierSet_of_mem_adjoin ha ha0 (p.coeff i).2
  choose e he using hc
  refine ⟨(Finset.range p.natDegree).sup e, fun d hd => ?_⟩
  set n := p.natDegree with hn_def
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have h1 := (Polynomial.Monic.natDegree_eq_zero hm).mp h
      rw [h1] at hp
      simp at hp
    · exact h
  refine ⟨n, fun j => if 1 ≤ j ∧ j ≤ n then (p.coeff (n - j) : K) * a ^ (d * j) else 0, hn, ?_, ?_⟩
  · intro j
    rw [Submodule.span_eq]
    dsimp only
    split_ifs with hj
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have h1 : (p.coeff (n - (m + 1)) : K) * a ^ d ∈ (Submodule.span A S ^ d : Submodule A K) :=
        he _ d (le_trans (Finset.le_sup (Finset.mem_range.mpr (by omega))) hd)
      have h2 : (a ^ d) ^ m ∈ (Submodule.span A S ^ d : Submodule A K) ^ m :=
        Submodule.pow_mem_pow _ (pow_mem_span_pow ha d) m
      have h3 := Submodule.mul_mem_mul h1 h2
      rw [← pow_succ'] at h3
      convert h3 using 1
      rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
    · exact Submodule.zero_mem _
  · have h0 : Polynomial.eval₂ (algebraMap _ K) z p = 0 := hp
    rw [hm.as_sum] at h0
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at h0
    have hterm : ∀ i ∈ Finset.range n,
        (if 1 ≤ n - i ∧ n - i ≤ n then (p.coeff (n - (n - i)) : K) * a ^ (d * (n - i)) else 0) *
          (z * a ^ d) ^ i = a ^ (d * n) * (algebraMap _ K (p.coeff i) * z ^ i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [if_pos (by omega), show n - (n - i) = i by omega]
      rw [show d * n = d * (n - i) + d * i by rw [← mul_add]; congr 1; omega, pow_add, mul_pow, ← pow_mul]
      have hc : algebraMap _ K (p.coeff i) = (p.coeff i : K) := rfl
      rw [hc]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_pow, ← pow_mul,
      show d * n = n * d from mul_comm _ _]
    rw [← hn_def] at h0
    linear_combination (a ^ (n * d)) * h0
