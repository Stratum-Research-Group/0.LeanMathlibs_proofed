import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdjoinSeparableRootInvariant
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.CompletionPBasis
open scoped NNReal
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace JacobianPBasis
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def pPowerSpan (R : Subring Ω) {N : ℕ} (τ : Fin N → Ω) : Set Ω :=
  {g | ∃ a : (Fin N → Fin p) → Ω, (∀ I, a I ∈ adicCompletion w R) ∧ g = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p}

variable {p w}

theorem zero_mem_pPowerSpan (R : Subring Ω) {N : ℕ} (τ : Fin N → Ω) : (0 : Ω) ∈ pPowerSpan p w R τ :=
  ⟨fun _ => 0, fun _ => mem_adicCompletion_of_mem w R R.zero_mem, by
    simp [zero_pow (Nat.Prime.ne_zero (Fact.out : p.Prime))]⟩

theorem add_mem_pPowerSpan (R : Subring Ω) {N : ℕ} (τ : Fin N → Ω) {f g : Ω} (hf : f ∈ pPowerSpan p w R τ)
    (hg : g ∈ pPowerSpan p w R τ) : f + g ∈ pPowerSpan p w R τ := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  refine ⟨fun I => a I + b I, fun I => add_mem_adicCompletion w R (ha I) (hb I), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [add_pow_char, mul_add]

theorem frobenius_mul_mem_pPowerSpan (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {N : ℕ} (τ : Fin N → Ω) {f c : Ω}
    (hf : f ∈ pPowerSpan p w R τ) (hc : c ∈ adicCompletion w R) : c ^ p * f ∈ pPowerSpan p w R τ := by
  obtain ⟨a, ha, rfl⟩ := hf
  refine ⟨fun I => c * a I, fun I => mul_mem_adicCompletion w R hw hc (ha I), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow]; ring

theorem sum_mem_pPowerSpan (R : Subring Ω) {N : ℕ} (τ : Fin N → Ω) {ι : Type*} (s : Finset ι) (F : ι → Ω)
    (hF : ∀ i ∈ s, F i ∈ pPowerSpan p w R τ) : ∑ i ∈ s, F i ∈ pPowerSpan p w R τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_pPowerSpan R τ
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact add_mem_pPowerSpan R τ (hF j (Finset.mem_insert_self _ _)) (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem isPBasisAfterInvertingBoundary_of_pSpansWithin (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω)
    (hx : ∀ i, x i ∈ adicCompletion w R) {N : ℕ} (τ : Fin N → Ω) {n : ℕ} (t : Fin n → Ω)
    (hspan : PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w R) t)
    (hmon : ∀ I : Fin n → Fin p, ∃ m : ℕ, (∏ i, x i) ^ (p * m) * PBasisAndFrobeniusFiniteness.pMonomial p t I ∈ pPowerSpan p w R τ) :
    IsPBasisAfterInvertingBoundary p w R x τ := by
  intro f hf
  obtain ⟨c, hc, rfl⟩ := hspan f hf
  choose m hm using hmon
  set M := ∑ I, m I with hM
  have hμ : (∏ i, x i) ∈ adicCompletion w R := (completionSubring w R hw).prod_mem fun i _ => hx i
  have key : ∀ I, (∏ i, x i) ^ (p * M) * PBasisAndFrobeniusFiniteness.pMonomial p t I ∈ pPowerSpan p w R τ := by
    intro I
    have hle : m I ≤ M := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ I)
    have e : (∏ i, x i) ^ (p * M) * PBasisAndFrobeniusFiniteness.pMonomial p t I =
        ((∏ i, x i) ^ (M - m I)) ^ p * ((∏ i, x i) ^ (p * m I) * PBasisAndFrobeniusFiniteness.pMonomial p t I) := by
      rw [← mul_assoc, ← pow_mul, ← pow_add]
      congr 2
      rw [mul_comm (M - m I) p, ← Nat.mul_add, Nat.sub_add_cancel hle]
    rw [e]
    exact frobenius_mul_mem_pPowerSpan R hw τ (hm I) ((completionSubring w R hw).pow_mem hμ _)
  have hsum : (∏ i, x i) ^ (p * M) * ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * c I ^ p ∈ pPowerSpan p w R τ := by
    rw [Finset.mul_sum]
    refine sum_mem_pPowerSpan R τ _ _ fun I _ => ?_
    have e : (∏ i, x i) ^ (p * M) * (PBasisAndFrobeniusFiniteness.pMonomial p t I * c I ^ p) =
        c I ^ p * ((∏ i, x i) ^ (p * M) * PBasisAndFrobeniusFiniteness.pMonomial p t I) := by ring
    rw [e]
    exact frobenius_mul_mem_pPowerSpan R hw τ (key I) (hc I)
  obtain ⟨a, ha, he⟩ := hsum
  exact ⟨p * M, a, ha, he⟩

end JacobianPBasis


namespace JacobianPBasis
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def HasJacobianPBasis (R : Subring Ω) {r : ℕ} (x : Fin r → Ω) {N : ℕ} (τ : Fin N → Ω) : Prop :=
  ∃ (_ : IsLocalRing R) (_ : IsNoetherianRing R),
    (∀ f : R, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal R ↔ w (f : Ω) < 1)) ∧
    (∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R, w (f : Ω) < ε → f ∈ IsLocalRing.maximalIdeal R ^ k) ∧
    ∃ (n : ℕ) (t : Fin n → Ω), (∀ i, t i ∈ R) ∧ PBasisAndFrobeniusFiniteness.PSpansWithin p (R : Set Ω) t ∧
      (∀ a : (Fin n → Fin p) → Ω, (∀ I, a I ∈ R) → ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p = 0 → ∀ I, a I = 0) ∧
      ∀ I : Fin n → Fin p, ∃ m : ℕ, (∏ i, x i) ^ (p * m) * PBasisAndFrobeniusFiniteness.pMonomial p t I ∈ pPowerSpan p w R τ

variable {p}

theorem boundary_mem_closure_centerLocalization {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (U : Ω)
    (i : Fin (Desingularization.rationalRank (Desingularization.restrict w l))) :
    C.boundary p w i ∈ Subring.closure (Desingularization.LogResolution.LocalMonomialization.centerLocalization w ((C.S.map l.val) ⊔ Algebra.adjoin κ {U})) := by
  refine Subring.subset_closure ⟨C.boundary p w i, ?_, 1, Subalgebra.one_mem _, map_one w, (div_one _).symm⟩
  refine (le_sup_left : C.S.map l.val ≤ _) ?_
  exact Subalgebra.mem_map.2 ⟨((C.x i : C.S) : l), (C.x i).2, rfl⟩

end JacobianPBasis

namespace JacobianPBasis
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem reducedMonomial_mem_pPowerSpan (R : Subring Ω) {N : ℕ} (τ : Fin N → Ω) (K : Fin N → Fin p) :
    (∏ i, τ i ^ (K i : ℕ)) ∈ pPowerSpan p w R τ := by
  classical
  refine ⟨fun I => if I = K then 1 else 0, fun I => ?_, ?_⟩
  · show (if I = K then (1 : Ω) else 0) ∈ adicCompletion w R
    split_ifs
    · exact mem_adicCompletion_of_mem w R R.one_mem
    · exact mem_adicCompletion_of_mem w R R.zero_mem
  · rw [Finset.sum_eq_single K]
    · simp
    · intro I _ hI; simp [hI, zero_pow (Nat.Prime.ne_zero (Fact.out : p.Prime))]
    · intro h; exact absurd (Finset.mem_univ K) h

theorem neg_mem_pPowerSpan (R : Subring Ω) {N : ℕ} (τ : Fin N → Ω) {f : Ω} (hf : f ∈ pPowerSpan p w R τ) :
    -f ∈ pPowerSpan p w R τ := by
  obtain ⟨a, ha, rfl⟩ := hf
  refine ⟨fun I => -a I, fun I => neg_mem_adicCompletion w R (ha I), ?_⟩
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [neg_pow, neg_one_pow_char Ω p]; ring

theorem prod_pow_mem_pPowerSpan (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {N : ℕ} (τ : Fin N → Ω)
    (hτ : ∀ i, τ i ∈ adicCompletion w R) (e : Fin N → ℕ) : (∏ i, τ i ^ e i) ∈ pPowerSpan p w R τ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have e1 : (∏ i, τ i ^ e i) = (∏ i, τ i ^ (e i / p)) ^ p *
      ∏ i, τ i ^ (((⟨e i % p, Nat.mod_lt _ hp⟩ : Fin p) : ℕ)) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only
    rw [← pow_mul, ← pow_add, mul_comm (e i / p) p, Nat.div_add_mod]
  rw [e1]
  exact frobenius_mul_mem_pPowerSpan R hw τ (reducedMonomial_mem_pPowerSpan R τ _) ((completionSubring w R hw).prod_mem fun i _ => (completionSubring w R hw).pow_mem (hτ i) _)

theorem mul_mem_pPowerSpan (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {N : ℕ} (τ : Fin N → Ω)
    (hτ : ∀ i, τ i ∈ adicCompletion w R) {f g : Ω} (hf : f ∈ pPowerSpan p w R τ) (hg : g ∈ pPowerSpan p w R τ) :
    f * g ∈ pPowerSpan p w R τ := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  rw [Finset.sum_mul]
  refine sum_mem_pPowerSpan R τ _ _ fun I _ => ?_
  rw [Finset.mul_sum]
  refine sum_mem_pPowerSpan R τ _ _ fun J _ => ?_
  have e : (∏ i, τ i ^ (I i : ℕ)) * a I ^ p * ((∏ i, τ i ^ (J i : ℕ)) * b J ^ p) =
      (a I * b J) ^ p * ∏ i, τ i ^ ((I i : ℕ) + (J i : ℕ)) := by
    rw [mul_pow]
    simp only [pow_add, Finset.prod_mul_distrib]; ring
  rw [e]
  exact frobenius_mul_mem_pPowerSpan R hw τ (prod_pow_mem_pPowerSpan R hw τ hτ _) (mul_mem_adicCompletion w R hw (ha I) (hb J))

def pPowerSpanSubring (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {N : ℕ} (τ : Fin N → Ω)
    (hτ : ∀ i, τ i ∈ adicCompletion w R) : Subring Ω where
  carrier := pPowerSpan p w R τ
  zero_mem' := zero_mem_pPowerSpan R τ
  one_mem' := by simpa using prod_pow_mem_pPowerSpan (p := p) R hw τ hτ (fun _ => 0)
  add_mem' := add_mem_pPowerSpan R τ
  neg_mem' := neg_mem_pPowerSpan R τ
  mul_mem' := mul_mem_pPowerSpan R hw τ hτ

theorem pMonomial_mem_pPowerSpan_of_coord (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω) {N : ℕ}
    (τ : Fin N → Ω) (hτ : ∀ i, τ i ∈ adicCompletion w R) {n : ℕ} (t : Fin n → Ω)
    (hcoord : ∀ i, ∃ m : ℕ, (∏ j, x j) ^ (p * m) * t i ∈ pPowerSpan p w R τ) (I : Fin n → Fin p) :
    ∃ m : ℕ, (∏ i, x i) ^ (p * m) * PBasisAndFrobeniusFiniteness.pMonomial p t I ∈ pPowerSpan p w R τ := by
  choose m hm using hcoord
  refine ⟨∑ i, m i * (I i : ℕ), ?_⟩
  have e : (∏ i, x i) ^ (p * ∑ i, m i * (I i : ℕ)) * PBasisAndFrobeniusFiniteness.pMonomial p t I =
      ∏ i, ((∏ j, x j) ^ (p * m i) * t i) ^ (I i : ℕ) := by
    unfold PBasisAndFrobeniusFiniteness.pMonomial
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow]
    congr 1
    rw [← pow_mul, mul_assoc]
  rw [e]
  exact (pPowerSpanSubring R hw τ hτ).prod_mem fun i _ => (pPowerSpanSubring R hw τ hτ).pow_mem (hm i) _

def HasJacobianPBasisCoordinates (R : Subring Ω) {r : ℕ} (x : Fin r → Ω) {N : ℕ} (τ : Fin N → Ω) : Prop :=
  ∃ (_ : IsLocalRing R) (_ : IsNoetherianRing R),
    (∀ f : R, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal R ↔ w (f : Ω) < 1)) ∧
    (∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R, w (f : Ω) < ε → f ∈ IsLocalRing.maximalIdeal R ^ k) ∧
    (∀ i, τ i ∈ adicCompletion w R) ∧
    ∃ (n : ℕ) (t : Fin n → Ω), (∀ i, t i ∈ R) ∧ PBasisAndFrobeniusFiniteness.PSpansWithin p (R : Set Ω) t ∧
      (∀ a : (Fin n → Fin p) → Ω, (∀ I, a I ∈ R) → ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p = 0 → ∀ I, a I = 0) ∧
      ∀ i, ∃ m : ℕ, (∏ j, x j) ^ (p * m) * t i ∈ pPowerSpan p w R τ

theorem hasJacobianPBasis_of_hasJacobianPBasisCoordinates (R : Subring Ω) {r : ℕ} (x : Fin r → Ω) {N : ℕ} (τ : Fin N → Ω)
    (h : HasJacobianPBasisCoordinates (p := p) (w := w) R x τ) : HasJacobianPBasis p w R x τ := by
  obtain ⟨i1, i2, hdom, htop, hτ, n, t, ht, hsp, hind, hc⟩ := h
  exact ⟨i1, i2, hdom, htop, n, t, ht, hsp, hind,
    pMonomial_mem_pPowerSpan_of_coord R (fun y => (hdom y).1) x τ hτ t hc⟩

end JacobianPBasis

namespace JacobianPBasis
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

def pPowerSpanLocalized (R : Subring Ω) (μ : Ω) {N : ℕ} (τ : Fin N → Ω) : Set Ω :=
  {f | ∃ m : ℕ, μ ^ (p * m) * f ∈ pPowerSpan p w R τ}

section
variable (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {μ : Ω} (hμ : μ ∈ adicCompletion w R) {N : ℕ} (τ : Fin N → Ω)
  (hτ : ∀ i, τ i ∈ adicCompletion w R)
include hw hμ

theorem pow_mul_mem_pPowerSpan_of_le {f : Ω} {m m' : ℕ} (hm : m ≤ m') (h : μ ^ (p * m) * f ∈ pPowerSpan p w R τ) :
    μ ^ (p * m') * f ∈ pPowerSpan p w R τ := by
  have e : μ ^ (p * m') * f = (μ ^ (m' - m)) ^ p * (μ ^ (p * m) * f) := by
    rw [← mul_assoc, ← pow_mul, ← pow_add]
    congr 2
    rw [mul_comm (m' - m) p, ← Nat.mul_add, Nat.sub_add_cancel hm]
  rw [e]; exact frobenius_mul_mem_pPowerSpan R hw τ h ((completionSubring w R hw).pow_mem hμ _)

include hτ in
def pPowerSpanLocalizedSubring : Subring Ω where
  carrier := pPowerSpanLocalized (p := p) (w := w) R μ τ
  zero_mem' := ⟨0, by simpa using zero_mem_pPowerSpan (p := p) (w := w) R τ⟩
  one_mem' := ⟨0, by rw [mul_zero, pow_zero, one_mul]; exact (pPowerSpanSubring (p := p) R hw τ hτ).one_mem⟩
  add_mem' := by
    rintro f g ⟨m1, h1⟩ ⟨m2, h2⟩
    refine ⟨max m1 m2, ?_⟩
    rw [mul_add]
    exact add_mem_pPowerSpan R τ (pow_mul_mem_pPowerSpan_of_le R hw hμ τ (le_max_left _ _) h1) (pow_mul_mem_pPowerSpan_of_le R hw hμ τ (le_max_right _ _) h2)
  neg_mem' := by
    rintro f ⟨m, h⟩
    exact ⟨m, by rw [mul_neg]; exact neg_mem_pPowerSpan R τ h⟩
  mul_mem' := by
    rintro f g ⟨m1, h1⟩ ⟨m2, h2⟩
    refine ⟨m1 + m2, ?_⟩
    have e : μ ^ (p * (m1 + m2)) * (f * g) = (μ ^ (p * m1) * f) * (μ ^ (p * m2) * g) := by ring
    rw [e]; exact mul_mem_pPowerSpan R hw τ hτ h1 h2

theorem mem_pPowerSpanLocalized_of_mem_pPowerSpan {f : Ω} (h : f ∈ pPowerSpan p w R τ) : f ∈ pPowerSpanLocalized (p := p) (w := w) R μ τ :=
  ⟨0, by simpa using h⟩

include hτ in
theorem inv_mem_pPowerSpanLocalized {y : Ω} (hy : y ∈ pPowerSpanLocalized (p := p) (w := w) R μ τ) (hy0 : y ≠ 0) {m : ℕ}
    (hm : μ ^ m * y⁻¹ ∈ adicCompletion w R) : y⁻¹ ∈ pPowerSpanLocalized (p := p) (w := w) R μ τ := by
  obtain ⟨m0, h0⟩ := (pPowerSpanLocalizedSubring R hw hμ τ hτ).pow_mem hy (p - 1)
  refine ⟨m0 + m, ?_⟩
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have e : μ ^ (p * (m0 + m)) * y⁻¹ = (μ ^ m * y⁻¹) ^ p * (μ ^ (p * m0) * y ^ (p - 1)) := by
    have ey : y⁻¹ = (y⁻¹) ^ p * y ^ (p - 1) := by
      have hyp : y ^ p = y ^ (p - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel hp1]
      rw [inv_pow, hyp, mul_inv, mul_comm (y ^ (p - 1))⁻¹ y⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hy0),
        mul_one]
    conv_lhs => rw [ey]
    rw [mul_pow, ← pow_mul, mul_add, pow_add, mul_comm m p]; ring
  rw [e]; exact frobenius_mul_mem_pPowerSpan R hw τ h0 hm

end

end JacobianPBasis

namespace JacobianPBasis
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem adicCompletion_mono {R R' : Subring Ω} (hRR : R ≤ R') :
    adicCompletion w R ⊆ adicCompletion w R' := by
  intro f ⟨r, hr, hl⟩
  let φ : R →+* R' := Subring.inclusion hRR
  refine ⟨fun N => φ (r N), fun N => ?_, hl⟩
  have h1 := Ideal.mem_map_of_mem φ (hr N)
  rw [Ideal.map_pow, Ideal.map_span] at h1
  rw [← map_sub]
  refine Ideal.pow_right_mono ?_ N h1
  · exact Ideal.span_mono (by rintro _ ⟨a, ha, rfl⟩; exact ha)

theorem pPowerSpan_mono {R R' : Subring Ω} (hRR : adicCompletion w R ⊆ adicCompletion w R') {N : ℕ} (τ : Fin N → Ω) :
    pPowerSpan p w R τ ⊆ pPowerSpan p w R' τ := by
  rintro f ⟨a, ha, rfl⟩
  exact ⟨a, fun I => hRR (ha I), rfl⟩

theorem boundary_ne_zero {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (i) :
    C.boundary p w i ≠ 0 := by
  have h := C.chart.2.1.1 i
  intro h0; apply h
  exact Subtype.ext h0

theorem exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (R' : Subring Ω)
    (hCR : ∀ s : C.S, ((s : l) : Ω) ∈ R') {g : l} (hg : Desingularization.IsUnitTimesMonomial C.S C.x g) :
    ∃ m : ℕ, (∏ i, C.boundary p w i) ^ m * (g : Ω)⁻¹ ∈ R' := by
  obtain ⟨e, a, hga⟩ := hg
  refine ⟨∑ i, (a i).natAbs, ?_⟩
  have hx0 : ∀ i, ((C.x i : C.S) : Ω) ≠ 0 := boundary_ne_zero C
  have hgΩ : (g : Ω) = (((e : C.S) : l) : Ω) * ∏ i, (((C.x i : C.S) : l) : Ω) ^ a i := by
    rw [hga]; push_cast; rfl
  have heinv : ((((e⁻¹ : C.Sˣ) : C.S) : l) : Ω) = ((((e : C.S) : l) : Ω))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have : ((e⁻¹ : C.Sˣ) : C.S) * (e : C.S) = 1 := by simp
    have h2 : (((((e⁻¹ : C.Sˣ) : C.S) * (e : C.S) : C.S) : l) : Ω) = 1 := by rw [this]; rfl
    rwa [Subalgebra.coe_mul, IntermediateField.coe_mul] at h2
  have e1 : (∏ i, C.boundary p w i) ^ (∑ i, (a i).natAbs) * (g : Ω)⁻¹ =
      ((((e⁻¹ : C.Sˣ) : C.S) : l) : Ω) * ∏ i, (((C.x i : C.S) : l) : Ω) ^ ((∑ j, (a j).natAbs) - (a i)).toNat := by
    rw [hgΩ, heinv, mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
    simp only [CoordinateChart.boundary]
    rw [mul_comm, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hle : (a i) ≤ ((∑ j, (a j).natAbs : ℕ) : ℤ) := by
      have h1 : (a i).natAbs ≤ ∑ j, (a j).natAbs :=
        Finset.single_le_sum (f := fun j => (a j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : a i ≤ ((a i).natAbs : ℤ) := Int.le_natAbs
      omega
    rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg, ← zpow_add₀ (hx0 i)]
    congr 1; ring
  rw [e1]
  refine R'.mul_mem (hCR _) (R'.prod_mem fun i _ => R'.pow_mem (hCR _) _)

end JacobianPBasis

namespace JacobianPBasis
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem coe_mem_closure_centerLocalization {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (U : Ω) (s : C.S) :
    ((s : l) : Ω) ∈ Subring.closure (Desingularization.LogResolution.LocalMonomialization.centerLocalization w ((C.S.map l.val) ⊔ Algebra.adjoin κ {U})) :=
  Subring.subset_closure ⟨_, (le_sup_left : C.S.map l.val ≤ _) (Subalgebra.mem_map.2 ⟨(s : l), s.2, rfl⟩), 1,
    Subalgebra.one_mem _, map_one w, (div_one _).symm⟩

theorem U_mem_closure_centerLocalization {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (U : Ω) :
    U ∈ Subring.closure (Desingularization.LogResolution.LocalMonomialization.centerLocalization w ((C.S.map l.val) ⊔ Algebra.adjoin κ {U})) :=
  Subring.subset_closure ⟨_, (le_sup_right : Algebra.adjoin κ {U} ≤ _) (Algebra.subset_adjoin rfl), 1,
    Subalgebra.one_mem _, map_one w, (div_one _).symm⟩

theorem algebraMap_mem_closure_centerLocalization {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (U : Ω) (c : κ) :
    algebraMap κ Ω c ∈ Subring.closure (Desingularization.LogResolution.LocalMonomialization.centerLocalization w ((C.S.map l.val) ⊔ Algebra.adjoin κ {U})) :=
  Subring.subset_closure ⟨_, (le_sup_right : Algebra.adjoin κ {U} ≤ _) (Subalgebra.algebraMap_mem _ c), 1,
    Subalgebra.one_mem _, map_one w, (div_one _).symm⟩

theorem centerRing_le_refinedCenterRing (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (Sp : CoordinateChart p w σ.κ σ.l) (hS : σ.ch.S ≤ Sp.S) :
    σ.centerSubring ≤ refinedCenterRing p σ Sp := by
  refine Subring.closure_mono ?_
  rintro f ⟨g, hg, h, hh, hw1, rfl⟩
  have hle : (σ.ch.S.map σ.l.val) ⊔ Algebra.adjoin σ.κ {σ.U} ≤ (Sp.S.map σ.l.val) ⊔ Algebra.adjoin σ.κ {σ.U} :=
    sup_le_sup_right (Subalgebra.map_mono hS) _
  exact ⟨g, hle hg, h, hle hh, hw1, rfl⟩

theorem refinedCenterRing_subset_pPowerSpanLocalized (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (Sp : CoordinateChart p w σ.κ σ.l) {N : ℕ} (τ : Fin N → Ω)
    (href : RefinesMonomially p w σ.ch Sp) (hinv : IsPBasisAfterInvertingBoundary p w σ.centerSubring (σ.ch.boundary p w) τ)
    (hwp : ∀ y : refinedCenterRing p σ Sp, w (y : Ω) ≤ 1) (hτ : ∀ i, τ i ∈ adicCompletion w σ.centerSubring)
    (hb : ∃ m : ℕ, (∏ i, σ.ch.boundary p w i) ^ (p * m + 1) ∈ pPowerSpan p w σ.centerSubring τ) :
    ∀ f ∈ refinedCenterRing p σ Sp, f ∈ pPowerSpanLocalized (p := p) (w := w) (refinedCenterRing p σ Sp) (∏ i, Sp.boundary p w i) τ := by
  set Rp := refinedCenterRing p σ Sp with hRp
  set μ := ∏ i, σ.ch.boundary p w i with hμdef
  set μp := ∏ i, Sp.boundary p w i with hμpdef
  have hRR := centerRing_le_refinedCenterRing σ Sp href.1.1
  have hHat : adicCompletion w σ.centerSubring ⊆ adicCompletion w Rp := adicCompletion_mono hRR
  have hτp : ∀ i, τ i ∈ adicCompletion w Rp := fun i => hHat (hτ i)
  have hμp : μp ∈ adicCompletion w Rp := (completionSubring w Rp hwp).prod_mem fun i _ => mem_adicCompletion_of_mem w Rp (boundary_mem_closure_centerLocalization w Sp σ.U i)
  let L := pPowerSpanLocalizedSubring Rp hwp hμp τ hτp
  have hL : ∀ f, f ∈ L ↔ f ∈ pPowerSpanLocalized (p := p) (w := w) Rp μp τ := fun f => Iff.rfl
  have hSp : ∀ s : Sp.S, ((s : σ.l) : Ω) ∈ Rp := coe_mem_closure_centerLocalization Sp σ.U
  have hμ0 : μ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => boundary_ne_zero σ.ch i
  have hden : ∃ m : ℕ, μp ^ m * μ⁻¹ ∈ Rp := by
    have := fun i => exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial Sp Rp hSp (href.1.2.2 i)
    choose m hm using this
    refine ⟨∑ i, m i, ?_⟩
    have e : μp ^ (∑ i, m i) * μ⁻¹ = ∏ i, (μp ^ m i * (σ.ch.boundary p w i)⁻¹) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hμdef, Finset.prod_inv_distrib]
    rw [e]; exact Rp.prod_mem fun i _ => hm i
  have hμinv : μ⁻¹ ∈ L := by
    obtain ⟨m, hm⟩ := hb
    obtain ⟨k, hk⟩ := hden
    have hy : μ ^ (p * m + 1) ∈ L := mem_pPowerSpanLocalized_of_mem_pPowerSpan Rp hwp hμp τ (pPowerSpan_mono hHat τ hm)
    have hyinv : (μ ^ (p * m + 1))⁻¹ ∈ L := by
      refine inv_mem_pPowerSpanLocalized Rp hwp hμp τ hτp hy (pow_ne_zero _ hμ0) (m := k * (p * m + 1)) ?_
      have e : μp ^ (k * (p * m + 1)) * (μ ^ (p * m + 1))⁻¹ = (μp ^ k * μ⁻¹) ^ (p * m + 1) := by
        rw [mul_pow, pow_mul, inv_pow]
      rw [e]; exact mem_adicCompletion_of_mem w Rp (Rp.pow_mem hk _)
    have hpow : (μ ^ m) ^ p ∈ L := by
      have hμR : μ ∈ Rp := hRR (σ.centerSubring.prod_mem fun i _ => boundary_mem_closure_centerLocalization w σ.ch σ.U i)
      refine mem_pPowerSpanLocalized_of_mem_pPowerSpan Rp hwp hμp τ ?_
      have := frobenius_mul_mem_pPowerSpan Rp hwp τ ((pPowerSpanSubring (p := p) Rp hwp τ hτp).one_mem) (mem_adicCompletion_of_mem w Rp (Rp.pow_mem hμR m))
      simpa using this
    have e : μ⁻¹ = (μ ^ m) ^ p * (μ ^ (p * m + 1))⁻¹ := by
      rw [← pow_mul, pow_succ, mul_inv, ← mul_assoc, mul_comm m p, mul_inv_cancel₀ (pow_ne_zero _ hμ0), one_mul]
    rw [e]; exact L.mul_mem hpow hyinv
  have hRL : ∀ f ∈ σ.centerSubring, f ∈ L := by
    intro f hf
    obtain ⟨K, a, ha, he⟩ := hinv f (mem_adicCompletion_of_mem w σ.centerSubring hf)
    have h1 : μ ^ K * f ∈ L := mem_pPowerSpanLocalized_of_mem_pPowerSpan Rp hwp hμp τ (pPowerSpan_mono hHat τ ⟨a, ha, he⟩)
    have e : f = (μ⁻¹) ^ K * (μ ^ K * f) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow, one_mul]
    rw [e]; exact L.mul_mem (L.pow_mem hμinv K) h1
  have hinvL : ∀ y ∈ L, y ≠ 0 → y⁻¹ ∈ Rp → y⁻¹ ∈ L := fun y hy hy0 h =>
    inv_mem_pPowerSpanLocalized Rp hwp hμp τ hτp hy hy0 (m := 0) (by simpa using mem_adicCompletion_of_mem w Rp h)
  have hBL : ∀ z ∈ σ.ch.B, ((z : σ.l) : Ω) ∈ L := by
    intro z hz
    have hzS : (z : σ.l) ∈ σ.ch.S := (σ.ch.loc z).2 ⟨z, hz, 1, σ.ch.B.one_mem, map_one _, (div_one _).symm⟩
    exact hRL _ (coe_mem_closure_centerLocalization σ.ch σ.U ⟨z, hzS⟩)
  let Ll : Subalgebra σ.κ σ.l :=
    { carrier := {z | ((z : σ.l) : Ω) ∈ L}
      mul_mem' := fun {a b} ha hb => L.mul_mem ha hb
      add_mem' := fun {a b} ha hb => L.add_mem ha hb
      one_mem' := L.one_mem
      zero_mem' := L.zero_mem
      algebraMap_mem' := fun c => hRL _ (algebraMap_mem_closure_centerLocalization σ.ch σ.U c) }
  obtain ⟨sF, b, hsA, hbA, hbm, hB⟩ := href.1.2.1
  obtain ⟨_, hloc⟩ := hB
  have hbinv : ((b : σ.l) : Ω) ≠ 0 → ((b : σ.l) : Ω)⁻¹ ∈ L := fun hb0 => by
    obtain ⟨k, hk⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial Sp Rp hSp hbm
    exact inv_mem_pPowerSpanLocalized Rp hwp hμp τ hτp (hBL b hbA) hb0 (mem_adicCompletion_of_mem w Rp hk)
  have hB'L : (σ.ch.B ⊔ Algebra.adjoin σ.κ ((fun a => a / b) '' (sF : Set σ.l))) ≤ Ll := by
    refine sup_le (fun z hz => hBL z hz) (Algebra.adjoin_le ?_)
    rintro _ ⟨a, ha, rfl⟩
    show (((a / b : σ.l)) : Ω) ∈ L
    by_cases hb0 : ((b : σ.l) : Ω) = 0
    · have : ((a / b : σ.l) : Ω) = 0 := by rw [IntermediateField.coe_div, hb0, div_zero]
      rw [this]; exact L.zero_mem
    · have : ((a / b : σ.l) : Ω) = (a : Ω) * ((b : σ.l) : Ω)⁻¹ := by
        rw [IntermediateField.coe_div, div_eq_mul_inv]
      rw [this]; exact L.mul_mem (hBL a (hsA a ha)) (hbinv hb0)
  have hSL : ∀ s : Sp.S, ((s : σ.l) : Ω) ∈ L := by
    intro s
    obtain ⟨g, hg, h, hh, hv, he⟩ := (hloc (s : σ.l)).1 s.2
    have hv' : w ((h : σ.l) : Ω) = 1 := hv
    have hh0 : ((h : σ.l) : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at hv'; exact zero_ne_one hv'
    have hhS : (h⁻¹ : σ.l) ∈ Sp.S := (hloc _).2 ⟨1, Subalgebra.one_mem _, h, hh, hv, (one_div h).symm⟩
    have hhR : ((h : σ.l) : Ω)⁻¹ ∈ Rp := by
      have := hSp ⟨h⁻¹, hhS⟩
      rwa [show (((⟨h⁻¹, hhS⟩ : Sp.S) : σ.l) : Ω) = ((h : σ.l) : Ω)⁻¹ from IntermediateField.coe_inv (S := σ.l) h] at this
    have e : ((s : σ.l) : Ω) = ((g : σ.l) : Ω) * ((h : σ.l) : Ω)⁻¹ := by
      rw [he, IntermediateField.coe_div, div_eq_mul_inv]
    rw [e]; exact L.mul_mem (hB'L hg) (hinvL _ (hB'L hh) hh0 hhR)
  let LΩ : Subalgebra σ.κ Ω :=
    { carrier := {z | z ∈ L}
      mul_mem' := fun {a b} ha hb => L.mul_mem ha hb
      add_mem' := fun {a b} ha hb => L.add_mem ha hb
      one_mem' := L.one_mem
      zero_mem' := L.zero_mem
      algebraMap_mem' := fun c => hRL _ (algebraMap_mem_closure_centerLocalization σ.ch σ.U c) }
  have hSA : (Sp.S.map σ.l.val) ⊔ Algebra.adjoin σ.κ {σ.U} ≤ LΩ := by
    refine sup_le ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨z, hz, rfl⟩; exact hSL ⟨z, hz⟩
    · rintro _ rfl; exact hRL _ (U_mem_closure_centerLocalization σ.ch σ.U)
  intro f hf
  refine (Subring.closure_le (t := L)).2 ?_ hf
  rintro _ ⟨g, hg, h, hh, hv, rfl⟩
  have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hv; exact zero_ne_one hv
  have hhinv : h⁻¹ ∈ Rp := Subring.subset_closure ⟨1, Subalgebra.one_mem _, h, hh, hv, (one_div h).symm⟩
  rw [div_eq_mul_inv]; exact L.mul_mem (hSA hg) (hinvL h (hSA hh) hh0 hhinv)

end JacobianPBasis

namespace JacobianPBasis
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem inv_mem_of_valuation_eq_one (R : Subring Ω) [IsLocalRing R]
    (hdom : ∀ f : R, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal R ↔ w (f : Ω) < 1)) {h : Ω} (hh : h ∈ R)
    (hw1 : w h = 1) : h⁻¹ ∈ R := by
  have hnm : (⟨h, hh⟩ : R) ∉ IsLocalRing.maximalIdeal R := by
    rw [(hdom ⟨h, hh⟩).2]; simp [hw1]
  obtain ⟨u, hu⟩ := (IsLocalRing.notMem_maximalIdeal.1 hnm)
  have e : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := by simp
  have e2 : (((u⁻¹ : Rˣ) : R) : Ω) * h = 1 := by
    have := congrArg (fun z : R => (z : Ω)) e
    simp only [Subring.coe_mul, Subring.coe_one] at this
    rwa [hu] at this
  rw [← eq_inv_of_mul_eq_one_left e2]
  exact (((u⁻¹ : Rˣ) : R)).2

theorem mem_closure_centerLocalization_of_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (U : Ω) {z : Ω}
    (hz : z ∈ C.ambientSubring) : z ∈ Subring.closure (Desingularization.LogResolution.LocalMonomialization.centerLocalization w ((C.S.map l.val) ⊔ Algebra.adjoin κ {U})) := by
  obtain ⟨s, hs, rfl⟩ := hz
  exact coe_mem_closure_centerLocalization C U ⟨s, hs⟩

theorem centerRing_subset_pPowerSpanLocalized_of_separableRoot (σ σ' : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (Sp : CoordinateChart p w σ.κ σ.l) (a : Ω) {N : ℕ}
    (τ : Fin N → Ω) (h1 : σ'.κ = σ.κ) (h3 : σ.U - σ'.U ∈ σ'.ch.ambientSubring) (h4 : (Sp.ambientSubring : Set Ω) ⊆ σ'.ch.ambientSubring)
    (h6 : BaseLeMonomialFractionRing p w (((Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∪ {a}) σ'.ch)
    (h7 : ∀ i, IsMonomialInChart p w σ'.ch (Sp.boundary p w i)) (hInvP : IsPBasisAfterInvertingBoundary p w (refinedCenterRing p σ Sp) (Sp.boundary p w) τ)
    [IsLocalRing σ'.centerSubring] (hdom : ∀ f : σ'.centerSubring, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal σ'.centerSubring ↔ w (f : Ω) < 1))
    (hτ : ∀ i, τ i ∈ adicCompletion w (refinedCenterRing p σ Sp))
    (hb : ∃ m : ℕ, (∏ i, Sp.boundary p w i) ^ (p * m + 1) ∈ pPowerSpan p w (refinedCenterRing p σ Sp) τ)
    (f : Polynomial Ω) (hcoef : ∀ i, f.coeff i ∈ Sp.ambientSubring) (haR : a ∈ σ'.ch.ambientSubring)
    (hmd : IsMonomialInChart p w σ'.ch ((derivative f).eval a))
    (hfrob : a ∈ Subring.closure (Set.range f.coeff ∪ {a ^ p, ((derivative f).eval a)⁻¹ ^ p})) :
    ∀ f ∈ σ'.centerSubring, f ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ := by
  set R' := σ'.centerSubring with hR'
  set Rp := refinedCenterRing p σ Sp with hRp
  set μ := ∏ i, Sp.boundary p w i with hμdef
  set μ' := ∏ i, σ'.ch.boundary p w i with hμ'def
  have hw' : ∀ y : R', w (y : Ω) ≤ 1 := fun y => (hdom y).1
  have hCR : ∀ s : σ'.ch.S, ((s : σ'.l) : Ω) ∈ R' := coe_mem_closure_centerLocalization σ'.ch σ'.U
  have hRR : Rp ≤ R' := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨g, hg, h, hh, hv, rfl⟩
    let Ralg : Subalgebra σ.κ Ω :=
      { carrier := {z | z ∈ R'}
        mul_mem' := fun {x y} hx hy => R'.mul_mem hx hy
        add_mem' := fun {x y} hx hy => R'.add_mem hx hy
        one_mem' := R'.one_mem
        zero_mem' := R'.zero_mem
        algebraMap_mem' := fun c => by
          have hc : (c : Ω) ∈ σ'.κ := by rw [h1]; exact c.2
          exact algebraMap_mem_closure_centerLocalization σ'.ch σ'.U ⟨(c : Ω), hc⟩ }
    have hle : (Sp.S.map σ.l.val) ⊔ Algebra.adjoin σ.κ {σ.U} ≤ Ralg := by
      refine sup_le ?_ (Algebra.adjoin_le ?_)
      · rintro _ ⟨z, hz, rfl⟩
        exact mem_closure_centerLocalization_of_mem_ambientSubring σ'.ch σ'.U (h4 ⟨z, hz, rfl⟩)
      · rintro _ rfl
        have e : σ.U = (σ.U - σ'.U) + σ'.U := by ring
        show σ.U ∈ R'
        rw [e]; exact R'.add_mem (mem_closure_centerLocalization_of_mem_ambientSubring σ'.ch σ'.U h3) (U_mem_closure_centerLocalization σ'.ch σ'.U)
    rw [div_eq_mul_inv]
    exact R'.mul_mem (hle hg) (inv_mem_of_valuation_eq_one R' hdom (hle hh) hv)
  have hHat : adicCompletion w Rp ⊆ adicCompletion w R' := adicCompletion_mono hRR
  have hτ' : ∀ i, τ i ∈ adicCompletion w R' := fun i => hHat (hτ i)
  have hμ'h : μ' ∈ adicCompletion w R' := (completionSubring w R' hw').prod_mem fun i _ => mem_adicCompletion_of_mem w R' (boundary_mem_closure_centerLocalization w σ'.ch σ'.U i)
  let L := pPowerSpanLocalizedSubring R' hw' hμ'h τ hτ'
  have hinvL : ∀ y ∈ L, y ≠ 0 → y⁻¹ ∈ R' → y⁻¹ ∈ L := fun y hy hy0 h =>
    inv_mem_pPowerSpanLocalized R' hw' hμ'h τ hτ' hy hy0 (m := 0) (by simpa using mem_adicCompletion_of_mem w R' h)
  have hμ0 : μ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => boundary_ne_zero Sp i
  have hden : ∃ m : ℕ, μ' ^ m * μ⁻¹ ∈ R' := by
    have hmi : ∀ i, ∃ m : ℕ, μ' ^ m * (Sp.boundary p w i)⁻¹ ∈ R' := by
      intro i
      obtain ⟨gl, hgl, hm⟩ := h7 i
      obtain ⟨m, hm'⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial σ'.ch R' hCR hm
      exact ⟨m, by rw [← hgl]; exact hm'⟩
    choose m hm using hmi
    refine ⟨∑ i, m i, ?_⟩
    have e : μ' ^ (∑ i, m i) * μ⁻¹ = ∏ i, (μ' ^ m i * (Sp.boundary p w i)⁻¹) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hμdef, Finset.prod_inv_distrib]
    rw [e]; exact R'.prod_mem fun i _ => hm i
  have hμR : μ ∈ R' := hRR (Rp.prod_mem fun i _ => boundary_mem_closure_centerLocalization w Sp σ.U i)
  have hμinv : μ⁻¹ ∈ L := by
    obtain ⟨m, hm⟩ := hb
    obtain ⟨k, hk⟩ := hden
    have hy : μ ^ (p * m + 1) ∈ L := mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ (pPowerSpan_mono hHat τ hm)
    have hyinv : (μ ^ (p * m + 1))⁻¹ ∈ L := by
      refine inv_mem_pPowerSpanLocalized R' hw' hμ'h τ hτ' hy (pow_ne_zero _ hμ0) (m := k * (p * m + 1)) ?_
      have e : μ' ^ (k * (p * m + 1)) * (μ ^ (p * m + 1))⁻¹ = (μ' ^ k * μ⁻¹) ^ (p * m + 1) := by
        rw [mul_pow, pow_mul, inv_pow]
      rw [e]; exact mem_adicCompletion_of_mem w R' (R'.pow_mem hk _)
    have hpow : (μ ^ m) ^ p ∈ L := by
      refine mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ ?_
      have := frobenius_mul_mem_pPowerSpan R' hw' τ ((pPowerSpanSubring (p := p) R' hw' τ hτ').one_mem) (mem_adicCompletion_of_mem w R' (R'.pow_mem hμR m))
      simpa using this
    have e : μ⁻¹ = (μ ^ m) ^ p * (μ ^ (p * m + 1))⁻¹ := by
      rw [← pow_mul, pow_succ, mul_inv, ← mul_assoc, mul_comm m p, mul_inv_cancel₀ (pow_ne_zero _ hμ0), one_mul]
    rw [e]; exact L.mul_mem hpow hyinv
  have hPL : ∀ f ∈ Rp, f ∈ L := by
    intro f hf
    obtain ⟨K, c, hc, he⟩ := hInvP f (mem_adicCompletion_of_mem w Rp hf)
    have h1' : μ ^ K * f ∈ L := mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ (pPowerSpan_mono hHat τ ⟨c, hc, he⟩)
    have e : f = (μ⁻¹) ^ K * (μ ^ K * f) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow, one_mul]
    rw [e]; exact L.mul_mem (L.pow_mem hμinv K) h1'
  have hR'L1 : (1 : Ω) ∈ pPowerSpan p w R' τ := (pPowerSpanSubring (p := p) R' hw' τ hτ').one_mem
  have ha : a ∈ L := by
    refine (Subring.closure_le (t := L)).2 ?_ hfrob
    rintro z (⟨i, rfl⟩ | rfl | rfl)
    · exact hPL _ (mem_closure_centerLocalization_of_mem_ambientSubring Sp σ.U (hcoef i))
    · refine mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ ?_
      have := frobenius_mul_mem_pPowerSpan R' hw' τ hR'L1 (mem_adicCompletion_of_mem w R' (mem_closure_centerLocalization_of_mem_ambientSubring σ'.ch σ'.U haR))
      simpa using this
    · obtain ⟨dl, hdl, hdm⟩ := hmd
      obtain ⟨m, hm⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial σ'.ch R' hCR hdm
      rw [hdl] at hm
      refine ⟨m, ?_⟩
      have := frobenius_mul_mem_pPowerSpan R' hw' τ hR'L1 (mem_adicCompletion_of_mem w R' hm)
      rw [mul_one, mul_pow, ← pow_mul, mul_comm m p] at this
      exact this
  obtain ⟨sF, b, hsA, hbA, ⟨bl, hbl, hbm⟩, hB⟩ := h6
  have hAL : Subring.closure ((((Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∪ {a})) ≤ L := by
    refine Subring.closure_le.2 ?_
    rintro z (⟨y, hy, rfl⟩ | rfl)
    · have hyS : (y : σ.l) ∈ Sp.S := (Sp.loc y).2 ⟨y, hy, 1, Sp.B.one_mem, map_one _, (div_one _).symm⟩
      exact hPL _ (coe_mem_closure_centerLocalization Sp σ.U ⟨y, hyS⟩)
    · exact ha
  have hbinv : b ≠ 0 → b⁻¹ ∈ L := fun hb0 => by
    obtain ⟨k, hk⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial σ'.ch R' hCR hbm
    rw [hbl] at hk
    exact inv_mem_pPowerSpanLocalized R' hw' hμ'h τ hτ' (hAL hbA) hb0 (mem_adicCompletion_of_mem w R' hk)
  have hBL : ∀ z ∈ σ'.ch.B, ((z : σ'.l) : Ω) ∈ L := by
    intro z hz
    have hz' : ((z : σ'.l) : Ω) ∈ ((σ'.ch.B.map σ'.l.val : Subalgebra σ'.κ Ω) : Set Ω) :=
      Subalgebra.mem_map.2 ⟨z, hz, rfl⟩
    refine (Subring.closure_le.2 ?_) (hB hz')
    rintro y (hy | ⟨c, hc, rfl⟩)
    · exact hAL (Subring.subset_closure hy)
    · by_cases hb0 : b = 0
      · show c / b ∈ L
        rw [hb0, div_zero]; exact L.zero_mem
      · show c / b ∈ L
        rw [div_eq_mul_inv]; exact L.mul_mem (hAL (hsA c hc)) (hbinv hb0)
  have hSL : ∀ s : σ'.ch.S, ((s : σ'.l) : Ω) ∈ L := by
    intro s
    obtain ⟨g, hg, h, hh, hv, he⟩ := (σ'.ch.loc (s : σ'.l)).1 s.2
    have hv' : w ((h : σ'.l) : Ω) = 1 := hv
    have hh0 : ((h : σ'.l) : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at hv'; exact zero_ne_one hv'
    have hhS : (h⁻¹ : σ'.l) ∈ σ'.ch.S := (σ'.ch.loc _).2 ⟨1, σ'.ch.B.one_mem, h, hh, hv, (one_div h).symm⟩
    have hhR : ((h : σ'.l) : Ω)⁻¹ ∈ R' := by
      have := hCR ⟨h⁻¹, hhS⟩
      rwa [show (((⟨h⁻¹, hhS⟩ : σ'.ch.S) : σ'.l) : Ω) = ((h : σ'.l) : Ω)⁻¹ from
        IntermediateField.coe_inv (S := σ'.l) h] at this
    have e : ((s : σ'.l) : Ω) = ((g : σ'.l) : Ω) * ((h : σ'.l) : Ω)⁻¹ := by
      rw [he, IntermediateField.coe_div, div_eq_mul_inv]
    rw [e]; exact L.mul_mem (hBL g hg) (hinvL _ (hBL h hh) hh0 hhR)
  have hCL : ∀ z ∈ σ'.ch.ambientSubring, z ∈ L := by
    rintro _ ⟨s, hs, rfl⟩; exact hSL ⟨s, hs⟩
  let LΩ : Subalgebra σ'.κ Ω :=
    { carrier := {z | z ∈ L}
      mul_mem' := fun {x y} hx hy => L.mul_mem hx hy
      add_mem' := fun {x y} hx hy => L.add_mem hx hy
      one_mem' := L.one_mem
      zero_mem' := L.zero_mem
      algebraMap_mem' := fun c => by
        have hc : (c : Ω) ∈ σ.κ := by rw [← h1]; exact c.2
        exact hPL _ (algebraMap_mem_closure_centerLocalization Sp σ.U ⟨(c : Ω), hc⟩) }
  have hSA : (σ'.ch.S.map σ'.l.val) ⊔ Algebra.adjoin σ'.κ {σ'.U} ≤ LΩ := by
    refine sup_le ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨z, hz, rfl⟩; exact hSL ⟨z, hz⟩
    · rintro _ rfl
      have e : σ'.U = σ.U - (σ.U - σ'.U) := by ring
      show σ'.U ∈ L
      rw [e]; exact L.sub_mem (hPL _ (U_mem_closure_centerLocalization Sp σ.U)) (hCL _ h3)
  intro f hf
  refine (Subring.closure_le (t := L)).2 ?_ hf
  rintro _ ⟨g, hg, h, hh, hv, rfl⟩
  have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hv; exact zero_ne_one hv
  have hhinv : h⁻¹ ∈ R' := Subring.subset_closure ⟨1, Subalgebra.one_mem _, h, hh, hv, (one_div h).symm⟩
  rw [div_eq_mul_inv]; exact L.mul_mem (hSA hg) (hinvL h (hSA hh) hh0 hhinv)

end JacobianPBasis

namespace JacobianPBasis
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem refinedCenterRing_le_centerRing (σ σ' : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (Sp : CoordinateChart p w σ.κ σ.l) (h1 : σ'.κ = σ.κ)
    (h3 : σ.U - σ'.U ∈ σ'.ch.ambientSubring) (h4 : (Sp.ambientSubring : Set Ω) ⊆ σ'.ch.ambientSubring) [IsLocalRing σ'.centerSubring]
    (hdom : ∀ f : σ'.centerSubring, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal σ'.centerSubring ↔ w (f : Ω) < 1)) :
    refinedCenterRing p σ Sp ≤ σ'.centerSubring := by
  refine Subring.closure_le.2 ?_
  rintro _ ⟨g, hg, h, hh, hv, rfl⟩
  let Ralg : Subalgebra σ.κ Ω :=
    { carrier := {z | z ∈ σ'.centerSubring}
      mul_mem' := fun {x y} hx hy => σ'.centerSubring.mul_mem hx hy
      add_mem' := fun {x y} hx hy => σ'.centerSubring.add_mem hx hy
      one_mem' := σ'.centerSubring.one_mem
      zero_mem' := σ'.centerSubring.zero_mem
      algebraMap_mem' := fun c => by
        have hc : (c : Ω) ∈ σ'.κ := by rw [h1]; exact c.2
        exact algebraMap_mem_closure_centerLocalization σ'.ch σ'.U ⟨(c : Ω), hc⟩ }
  have hle : (Sp.S.map σ.l.val) ⊔ Algebra.adjoin σ.κ {σ.U} ≤ Ralg := by
    refine sup_le ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_closure_centerLocalization_of_mem_ambientSubring σ'.ch σ'.U (h4 ⟨z, hz, rfl⟩)
    · rintro _ rfl
      have e : σ.U = (σ.U - σ'.U) + σ'.U := by ring
      show σ.U ∈ σ'.centerSubring
      rw [e]; exact σ'.centerSubring.add_mem (mem_closure_centerLocalization_of_mem_ambientSubring σ'.ch σ'.U h3) (U_mem_closure_centerLocalization σ'.ch σ'.U)
  rw [div_eq_mul_inv]
  exact σ'.centerSubring.mul_mem (hle hg) (inv_mem_of_valuation_eq_one σ'.centerSubring hdom (hle hh) hv)

end JacobianPBasis

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis

variable (p : ℕ) [Fact p.Prime]

def IsLocalNoetherianAdicWithPBasis {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) : Prop :=
  ∃ (_ : IsLocalRing R) (_ : IsNoetherianRing R),
    (∀ f : R, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal R ↔ w (f : Ω) < 1)) ∧
    (∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R, w (f : Ω) < ε → f ∈ IsLocalRing.maximalIdeal R ^ k) ∧
    ∃ (n : ℕ) (t : Fin n → Ω), (∀ i, t i ∈ R) ∧ PBasisAndFrobeniusFiniteness.PSpansWithin p (R : Set Ω) t ∧
      (∀ a : (Fin n → Fin p) → Ω, (∀ I, a I ∈ R) → ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p = 0 → ∀ I, a I = 0)

def RefinementRingLocalWithPBasis : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
      (Sp : CoordinateChart p w σ.κ σ.l), RefinesMonomially p w σ.ch Sp → IsLocalNoetherianAdicWithPBasis p w (refinedCenterRing p σ.toUniformizationState Sp)

def SeparableRootMemFrobeniusClosure : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (f : Polynomial Ω) (a : Ω), f.eval a = 0 → (derivative f).eval a ≠ 0 →
    a ∈ Subring.closure (Set.range f.coeff ∪ {a ^ p, ((derivative f).eval a)⁻¹ ^ p})

def CenterRingIsLocalNoetherianAdicWithPBasis : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ), IsLocalNoetherianAdicWithPBasis p w σ.centerSubring

section
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership
variable {p}

def IsPPowerInvariant {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) {r : ℕ} (x : Fin r → Ω) {N : ℕ}
    (τ : Fin N → Ω) : Prop :=
  ∀ f ∈ adicCompletion w R, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w R) ∧
    (∏ i, x i) ^ (p * K) * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p

theorem isPBasisAfterInvertingBoundary_of_isPPowerInvariant {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {R : Subring Ω} {r : ℕ} {x : Fin r → Ω}
    {N : ℕ} {τ : Fin N → Ω} (h : IsPPowerInvariant (p := p) w R x τ) : IsPBasisAfterInvertingBoundary p w R x τ := by
  intro f hf
  obtain ⟨K, a, ha, he⟩ := h f hf
  exact ⟨p * K, a, ha, he⟩

theorem exists_prod_pow_mem_pPowerSpan_of_isPPowerInvariant {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {R : Subring Ω}
    {r : ℕ} {x : Fin r → Ω} (hx : ∀ i, x i ∈ R)
    {N : ℕ} {τ : Fin N → Ω} (h : IsPPowerInvariant (p := p) w R x τ) :
    ∃ m : ℕ, (∏ i, x i) ^ (p * m + 1) ∈ pPowerSpan p w R τ := by
  obtain ⟨K, a, ha, he⟩ := h (∏ i, x i) (mem_adicCompletion_of_mem w R (R.prod_mem fun i _ => hx i))
  exact ⟨K, a, ha, by rw [pow_succ, he]⟩

theorem isPPowerInvariant_of_hasJacobianPBasis {Ω' : Type u} [Field Ω'] [CharP Ω' p] (w : Valuation Ω' ℝ≥0)
    (hHat : CompletionPBasisOfPBasisOfAdicFiner.{u} p) (hc : ThickLocalUniformization.IsCompleteValuation w) (R : Subring Ω') {r : ℕ}
    (x : Fin r → Ω') (hx : ∀ i, x i ∈ R) {N : ℕ} (τ : Fin N → Ω') (h : HasJacobianPBasis p w R x τ) :
    IsPPowerInvariant (p := p) w R x τ := by
  obtain ⟨_, _, hdom, htop, n, t, ht, hsp, hind, hmon⟩ := h
  have hw : ∀ y : R, w (y : Ω') ≤ 1 := fun y => (hdom y).1
  have hspan := (hHat Ω' w hc R hdom htop n t ht hsp hind).1
  intro f hf
  obtain ⟨c, hc', rfl⟩ := hspan f hf
  choose m hm using hmon
  set M := ∑ I, m I with hM
  have hμ : (∏ i, x i) ∈ adicCompletion w R := (completionSubring w R hw).prod_mem fun i _ => mem_adicCompletion_of_mem w R (hx i)
  have key : ∀ I, (∏ i, x i) ^ (p * M) * PBasisAndFrobeniusFiniteness.pMonomial p t I ∈ pPowerSpan p w R τ := fun I =>
    pow_mul_mem_pPowerSpan_of_le R hw hμ τ (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ I)) (hm I)
  have hsum : (∏ i, x i) ^ (p * M) * ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * c I ^ p ∈ pPowerSpan p w R τ := by
    rw [Finset.mul_sum]
    refine sum_mem_pPowerSpan R τ _ _ fun I _ => ?_
    have e : (∏ i, x i) ^ (p * M) * (PBasisAndFrobeniusFiniteness.pMonomial p t I * c I ^ p) =
        c I ^ p * ((∏ i, x i) ^ (p * M) * PBasisAndFrobeniusFiniteness.pMonomial p t I) := by ring
    rw [e]
    exact frobenius_mul_mem_pPowerSpan R hw τ (key I) (hc' I)
  obtain ⟨a, ha, he⟩ := hsum
  exact ⟨M, a, ha, he⟩

theorem isPPowerInvariant_refinedCenterRing_of_refinesMonomially (hHat : CompletionPBasisOfPBasisOfAdicFiner.{u} p) (hI : RefinementRingLocalWithPBasis.{u} p) {Ω : Type u} [Field Ω] [CharP Ω p]
    [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) (hc : ThickLocalUniformization.IsCompleteValuation w) {κ₀ : Subfield Ω} {K₀ : Set Ω}
    {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (Sp : CoordinateChart p w σ.κ σ.l) {N : ℕ}
    (τ : Fin N → Ω) (href : RefinesMonomially p w σ.ch Sp) (hinv : IsPPowerInvariant (p := p) w σ.centerSubring (σ.ch.boundary p w) τ)
    (hτ : ∀ i, τ i ∈ adicCompletion w σ.centerSubring) :
    IsPPowerInvariant (p := p) w (refinedCenterRing p σ.toUniformizationState Sp) (Sp.boundary p w) τ ∧ ∀ i, τ i ∈ adicCompletion w (refinedCenterRing p σ.toUniformizationState Sp) := by
  obtain ⟨i1, i2, hdom, htop, n, t, ht, hsp, hind⟩ := hI Ω w hc σ Sp href
  have hwp : ∀ y : refinedCenterRing p σ.toUniformizationState Sp, w (y : Ω) ≤ 1 := fun y => (hdom y).1
  have hb := exists_prod_pow_mem_pPowerSpan_of_isPPowerInvariant (fun i => boundary_mem_closure_centerLocalization w σ.ch σ.U i) hinv
  have hsub := refinedCenterRing_subset_pPowerSpanLocalized σ.toUniformizationState Sp τ href (isPBasisAfterInvertingBoundary_of_isPPowerInvariant hinv) hwp hτ hb
  have hτp : ∀ i, τ i ∈ adicCompletion w (refinedCenterRing p σ.toUniformizationState Sp) :=
    fun i => adicCompletion_mono (centerRing_le_refinedCenterRing σ.toUniformizationState Sp href.1.1) (hτ i)
  exact ⟨isPPowerInvariant_of_hasJacobianPBasis w hHat hc _ (Sp.boundary p w) (fun i => boundary_mem_closure_centerLocalization w Sp σ.U i) τ
    (hasJacobianPBasis_of_hasJacobianPBasisCoordinates _ _ τ ⟨i1, i2, hdom, htop, hτp, n, t, ht, hsp, hind, fun i => hsub _ (ht i)⟩), hτp⟩

theorem isPPowerInvariant_of_adjoin_separableRoot (hHat : CompletionPBasisOfPBasisOfAdicFiner.{u} p) (hF : SeparableRootMemFrobeniusClosure.{u} p) (hI : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p)
    {Ω : Type u} [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) (hc : ThickLocalUniformization.IsCompleteValuation w)
    {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
    (Sp : CoordinateChart p w σ.κ σ.l) (a : Ω) (f : Polynomial Ω) {N : ℕ} (τ : Fin N → Ω)
    (h1 : σ'.κ = σ.κ) (h3 : σ.U - σ'.U ∈ σ'.ch.ambientSubring) (h4 : (Sp.ambientSubring : Set Ω) ⊆ σ'.ch.ambientSubring) (h5 : a ∈ σ'.ch.ambientSubring)
    (h6 : BaseLeMonomialFractionRing p w (((Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∪ {a}) σ'.ch)
    (h7 : ∀ i, IsMonomialInChart p w σ'.ch (Sp.boundary p w i)) (h8 : ∀ i, f.coeff i ∈ Sp.ambientSubring) (h9 : f.eval a = 0)
    (h10 : (derivative f).eval a ≠ 0) (h12 : IsMonomialInChart p w σ'.ch ((derivative f).eval a))
    (hinv : IsPPowerInvariant (p := p) w (refinedCenterRing p σ.toUniformizationState Sp) (Sp.boundary p w) τ)
    (hτ : ∀ i, τ i ∈ adicCompletion w (refinedCenterRing p σ.toUniformizationState Sp)) :
    IsPPowerInvariant (p := p) w σ'.centerSubring (σ'.ch.boundary p w) τ ∧ ∀ i, τ i ∈ adicCompletion w σ'.centerSubring := by
  obtain ⟨i1, i2, hdom, htop, n, t, ht, hsp, hind⟩ := hI Ω w hc σ'
  have hb := exists_prod_pow_mem_pPowerSpan_of_isPPowerInvariant (fun i => boundary_mem_closure_centerLocalization w Sp σ.U i) hinv
  have hsub := centerRing_subset_pPowerSpanLocalized_of_separableRoot σ.toUniformizationState σ'.toUniformizationState Sp a τ h1 h3 h4 h6 h7 (isPBasisAfterInvertingBoundary_of_isPPowerInvariant hinv) hdom hτ hb f h8 h5 h12
    (hF Ω f a h9 h10)
  have hle := refinedCenterRing_le_centerRing σ.toUniformizationState σ'.toUniformizationState Sp h1 h3 h4 hdom
  have hτ' : ∀ i, τ i ∈ adicCompletion w σ'.centerSubring := fun i => adicCompletion_mono hle (hτ i)
  exact ⟨isPPowerInvariant_of_hasJacobianPBasis w hHat hc _ (σ'.ch.boundary p w) (fun i => boundary_mem_closure_centerLocalization w σ'.ch σ'.U i) τ
    (hasJacobianPBasis_of_hasJacobianPBasisCoordinates _ _ τ ⟨i1, i2, hdom, htop, hτ', n, t, ht, hsp, hind, fun i => hsub _ (ht i)⟩), hτ'⟩

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
