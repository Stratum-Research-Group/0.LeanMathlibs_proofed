import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.UniquenessCondition
import Desingularization.SemistableReduction.SncBlowups.FacePointTranscendence
import Desingularization.SemistableReduction.LogChartAlgebra.SncRegularityResidue
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Domination
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

theorem add_mem_nonUnits {R : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {a b : K} (ha : a ∈ _root_.Desingularization.LogRegularModels.nonUnits R) (hb : b ∈ _root_.Desingularization.LogRegularModels.nonUnits R) :
    a + b ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  obtain ⟨haR, hna⟩ := ha
  obtain ⟨hbR, hnb⟩ := hb
  refine ⟨R.add_mem haR hbR, ?_⟩
  rintro ⟨-, hs0, hsinv⟩
  have hu : a * (a + b)⁻¹ ∈ R := R.mul_mem haR hsinv
  rcases hR _ hu with ⟨-, hu0, huinv⟩ | ⟨-, hv0, hvinv⟩
  · apply hna
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hu0
    refine ⟨haR, ha0, ?_⟩
    have e : a⁻¹ = (a * (a + b)⁻¹)⁻¹ * (a + b)⁻¹ := by
      rw [mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [e]
    exact R.mul_mem huinv hsinv
  · apply hnb
    have hone : (a + b) * (a + b)⁻¹ = 1 := mul_inv_cancel₀ hs0
    have hv : 1 - a * (a + b)⁻¹ = b * (a + b)⁻¹ := by linear_combination -hone
    rw [hv] at hv0 hvinv
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hv0
    refine ⟨hbR, hb0, ?_⟩
    have e : b⁻¹ = (b * (a + b)⁻¹)⁻¹ * (a + b)⁻¹ := by
      rw [mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [e]
    exact R.mul_mem hvinv hsinv

theorem mul_mem_nonUnits {R : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {a b : K} (ha : a ∈ _root_.Desingularization.LogRegularModels.nonUnits R) (hb : b ∈ R) :
    b * a ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  obtain ⟨haR, hna⟩ := ha
  refine ⟨R.mul_mem hb haR, ?_⟩
  rintro ⟨-, h0, hinv⟩
  apply hna
  have ha0 : a ≠ 0 := right_ne_zero_of_mul h0
  have hb0 : b ≠ 0 := left_ne_zero_of_mul h0
  refine ⟨haR, ha0, ?_⟩
  have e : a⁻¹ = b * (b * a)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
  rw [e]
  exact R.mul_mem hb hinv

theorem neg_mem_nonUnits {R : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {a : K} (ha : a ∈ _root_.Desingularization.LogRegularModels.nonUnits R) : -a ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  obtain ⟨haR, hna⟩ := ha
  refine ⟨R.neg_mem haR, ?_⟩
  rintro ⟨-, h0, hinv⟩
  refine hna ⟨haR, neg_ne_zero.mp h0, ?_⟩
  have := R.neg_mem hinv
  rwa [inv_neg, neg_neg] at this

theorem zero_mem_nonUnits (R : Subalgebra k K) : (0 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  exact ⟨R.zero_mem, fun h => h.2.1 rfl⟩

theorem isUnitIn_of_notMem_nonUnits {R : Subalgebra k K} {a : K} (ha : a ∈ R) (h : a ∉ _root_.Desingularization.LogRegularModels.nonUnits R) : _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
  by_contra hu
  exact h ⟨ha, hu⟩

theorem isUnitIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {a : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) : _root_.Desingularization.LogRegularModels.IsUnitIn R' a := by
  exact ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem mem_nonUnits_iff_of_dominates {z R : Subalgebra k K} (hd : _root_.Desingularization.LogRegularModels.Dominates R z) {c : K} (hc : c ∈ z) : c ∈ _root_.Desingularization.LogRegularModels.nonUnits R ↔ c ∈ _root_.Desingularization.LogRegularModels.nonUnits z := by
  constructor
  · intro h
    exact ⟨hc, fun hu => h.2 (isUnitIn_of_le hd.1 hu)⟩
  · intro h
    exact hd.2 h

section
variable {z z₁ z₂ : Subalgebra k K}

def HasCommonResidue (z z₁ z₂ : Subalgebra k K) (b : K) : Prop :=
  b ∈ z₁ ∧ b ∈ z₂ ∧ ∃ c ∈ z, b - c ∈ _root_.Desingularization.LogRegularModels.nonUnits z₁ ∧ b - c ∈ _root_.Desingularization.LogRegularModels.nonUnits z₂

variable (hl1 : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra z₁) (hl2 : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra z₂) (hd1 : _root_.Desingularization.LogRegularModels.Dominates z₁ z) (hd2 : _root_.Desingularization.LogRegularModels.Dominates z₂ z)
include hl1 hl2 hd1 hd2

theorem hasCommonResidue_of_mem {c : K} (hc : c ∈ z) : HasCommonResidue z z₁ z₂ c := by
  refine ⟨hd1.1 hc, hd2.1 hc, c, hc, ?_, ?_⟩
  · rw [sub_self]
    exact zero_mem_nonUnits z₁
  · rw [sub_self]
    exact zero_mem_nonUnits z₂

theorem hasCommonResidue_of_mem_nonUnits {n : K} (h1 : n ∈ _root_.Desingularization.LogRegularModels.nonUnits z₁) (h2 : n ∈ _root_.Desingularization.LogRegularModels.nonUnits z₂) : HasCommonResidue z z₁ z₂ n := by
  refine ⟨h1.1, h2.1, 0, z.zero_mem, ?_, ?_⟩
  · rw [sub_zero]
    exact h1
  · rw [sub_zero]
    exact h2

theorem hasCommonResidue_add {a b : K} (ha : HasCommonResidue z z₁ z₂ a) (hb : HasCommonResidue z z₁ z₂ b) : HasCommonResidue z z₁ z₂ (a + b) := by
  obtain ⟨ha1, ha2, c, hc, hac1, hac2⟩ := ha
  obtain ⟨hb1, hb2, d, hd, hbd1, hbd2⟩ := hb
  have e : a + b - (c + d) = (a - c) + (b - d) := by ring
  refine ⟨z₁.add_mem ha1 hb1, z₂.add_mem ha2 hb2, c + d, z.add_mem hc hd, ?_, ?_⟩
  · rw [e]
    exact add_mem_nonUnits hl1 hac1 hbd1
  · rw [e]
    exact add_mem_nonUnits hl2 hac2 hbd2

theorem hasCommonResidue_mul {a b : K} (ha : HasCommonResidue z z₁ z₂ a) (hb : HasCommonResidue z z₁ z₂ b) : HasCommonResidue z z₁ z₂ (a * b) := by
  obtain ⟨ha1, ha2, c, hc, hac1, hac2⟩ := ha
  obtain ⟨hb1, hb2, d, hd, hbd1, hbd2⟩ := hb
  have e : a * b - c * d = b * (a - c) + c * (b - d) := by ring
  refine ⟨z₁.mul_mem ha1 hb1, z₂.mul_mem ha2 hb2, c * d, z.mul_mem hc hd, ?_, ?_⟩
  · rw [e]
    exact add_mem_nonUnits hl1 (mul_mem_nonUnits hl1 hac1 hb1) (mul_mem_nonUnits hl1 hbd1 (hd1.1 hc))
  · rw [e]
    exact add_mem_nonUnits hl2 (mul_mem_nonUnits hl2 hac2 hb2) (mul_mem_nonUnits hl2 hbd2 (hd2.1 hc))

theorem mem_nonUnits_iff_of_hasCommonResidue {b : K} (hb : HasCommonResidue z z₁ z₂ b) : b ∈ _root_.Desingularization.LogRegularModels.nonUnits z₁ ↔ b ∈ _root_.Desingularization.LogRegularModels.nonUnits z₂ := by
  obtain ⟨-, -, c, hc, hbc1, hbc2⟩ := hb
  have key : ∀ {z' : Subalgebra k K}, IsLocalSubalgebra z' → b - c ∈ _root_.Desingularization.LogRegularModels.nonUnits z' →
      (b ∈ _root_.Desingularization.LogRegularModels.nonUnits z' ↔ c ∈ _root_.Desingularization.LogRegularModels.nonUnits z') := by
    intro z' hl h
    constructor
    · intro hb'
      have hsum := add_mem_nonUnits hl hb' (neg_mem_nonUnits hl h)
      rwa [show b + -(b - c) = c by ring] at hsum
    · intro hc'
      have hsum := add_mem_nonUnits hl h hc'
      rwa [sub_add_cancel] at hsum
  rw [key hl1 hbc1, key hl2 hbc2, mem_nonUnits_iff_of_dominates hd1 hc,
    mem_nonUnits_iff_of_dominates hd2 hc]

theorem hasCommonResidue_inv {w : K} (hw : HasCommonResidue z z₁ z₂ w) (hu1 : _root_.Desingularization.LogRegularModels.IsUnitIn z₁ w) (hu2 : _root_.Desingularization.LogRegularModels.IsUnitIn z₂ w) : HasCommonResidue z z₁ z₂ w⁻¹ := by
  obtain ⟨-, -, c, hc, hwc1, hwc2⟩ := hw
  have hcn1 : c ∉ _root_.Desingularization.LogRegularModels.nonUnits z₁ := by
    intro hc1
    have hsum := add_mem_nonUnits hl1 hwc1 hc1
    rw [sub_add_cancel] at hsum
    exact hsum.2 hu1
  have hcu : _root_.Desingularization.LogRegularModels.IsUnitIn z c := isUnitIn_of_notMem_nonUnits hc (fun h => hcn1 (hd1.2 h))
  obtain ⟨-, hc0, hcinv⟩ := hcu
  have hw0 : w ≠ 0 := hu1.2.1
  have e : w⁻¹ - c⁻¹ = (w⁻¹ * c⁻¹) * -(w - c) := by
    field_simp
    ring
  refine ⟨hu1.2.2, hu2.2.2, c⁻¹, hcinv, ?_, ?_⟩
  · rw [e]
    exact mul_mem_nonUnits hl1 (neg_mem_nonUnits hl1 hwc1) (z₁.mul_mem hu1.2.2 (hd1.1 hcinv))
  · rw [e]
    exact mul_mem_nonUnits hl2 (neg_mem_nonUnits hl2 hwc2) (z₂.mul_mem hu2.2.2 (hd2.1 hcinv))

theorem hasCommonResidue_adjoin {S : Set K} (hS : ∀ s ∈ S, HasCommonResidue z z₁ z₂ s) :
    ∀ b ∈ Algebra.adjoin k ((z : Set K) ∪ S), HasCommonResidue z z₁ z₂ b := by
  intro b hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact hasCommonResidue_of_mem hl1 hl2 hd1 hd2 hx
    · exact hS x hx
  | algebraMap r => exact hasCommonResidue_of_mem hl1 hl2 hd1 hd2 (z.algebraMap_mem r)
  | add x y _ _ hx hy => exact hasCommonResidue_add hl1 hl2 hd1 hd2 hx hy
  | mul x y _ _ hx hy => exact hasCommonResidue_mul hl1 hl2 hd1 hd2 hx hy

theorem hasCommonResidue_spanIn_div {x : K} (hx : x ≠ 0) {U : Set K} (hU : ∀ u ∈ U, HasCommonResidue z z₁ z₂ (u / x)) :
    ∀ f ∈ _root_.Desingularization.LogRegularModels.spanIn z (insert x U), HasCommonResidue z z₁ z₂ (f / x) := by
  intro f hf
  have hf' : f ∈ Submodule.span z (insert x U) := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · rw [hy, div_self hx]
      exact hasCommonResidue_of_mem hl1 hl2 hd1 hd2 z.one_mem
    · exact hU y hy
  | zero =>
    rw [zero_div]
    exact hasCommonResidue_of_mem hl1 hl2 hd1 hd2 z.zero_mem
  | add y y' _ _ hy hy' =>
    rw [add_div]
    exact hasCommonResidue_add hl1 hl2 hd1 hd2 hy hy'
  | smul r y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact hasCommonResidue_mul hl1 hl2 hd1 hd2 (hasCommonResidue_of_mem hl1 hl2 hd1 hd2 r.2) hy

end

private theorem coe_ne_zero_of_notMem_aux {B : Subalgebra k K} {p : Ideal B} {s : B} (hs : s ∉ p) :
    (s : K) ≠ 0 := by
  intro h
  apply hs
  have hs0 : s = 0 := Subtype.ext h
  rw [hs0]
  exact p.zero_mem

private theorem localizationAt_repr_aux {B : Subalgebra k K} {p : Ideal B} (hp : p.IsPrime) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt B p) : ∃ a s : B, s ∉ p ∧ x = (a : K) * (s : K)⁻¹ := by
  have hx' : x ∈ Algebra.adjoin k ((B : Set K) ∪ {x | ∃ b ∉ p, x = ((b : B) : K)⁻¹}) := hx
  clear hx
  have one_nm : (1 : B) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
  induction hx' using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨b, hb, rfl⟩
    · exact ⟨⟨y, hy⟩, 1, one_nm, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨⟨algebraMap k K r, B.algebraMap_mem r⟩, 1, one_nm, by simp⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨a, s, hs, rfl⟩ := hy
    obtain ⟨a', s', hs', rfl⟩ := hy'
    have h0 := coe_ne_zero_of_notMem_aux hs
    have h0' := coe_ne_zero_of_notMem_aux hs'
    refine ⟨a * s' + a' * s, s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
    push_cast
    field_simp
  | mul y y' _ _ hy hy' =>
    obtain ⟨a, s, hs, rfl⟩ := hy
    obtain ⟨a', s', hs', rfl⟩ := hy'
    refine ⟨a * a', s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
    push_cast
    rw [mul_inv]
    ring

theorem dominates_localizationAt {B : Subalgebra k K} {p : Ideal B} (hp : p.IsPrime) {z₁ z₂ : Subalgebra k K}
    (h1 : z₁ = _root_.Desingularization.LogRegularModels.localizationAt B p) (hl2 : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra z₂) (hB2 : ∀ b ∈ B, b ∈ z₂)
    (hN : ∀ b ∈ B, (b ∈ _root_.Desingularization.LogRegularModels.nonUnits z₁ ↔ b ∈ _root_.Desingularization.LogRegularModels.nonUnits z₂)) : _root_.Desingularization.LogRegularModels.Dominates z₂ z₁ := by
  subst h1
  have hmem : ∀ y ∈ ((B : Set K) ∪ {x | ∃ b ∉ p, x = ((b : B) : K)⁻¹}), y ∈ _root_.Desingularization.LogRegularModels.localizationAt B p :=
    fun y hy => Algebra.subset_adjoin hy
  have hinv : ∀ s : B, s ∉ p → ((s : K))⁻¹ ∈ z₂ := by
    intro s hs
    have hs0 := coe_ne_zero_of_notMem_aux hs
    have hu1 : _root_.Desingularization.LogRegularModels.IsUnitIn (_root_.Desingularization.LogRegularModels.localizationAt B p) (s : K) :=
      ⟨hmem _ (Or.inl s.2), hs0, hmem _ (Or.inr ⟨s, hs, rfl⟩)⟩
    have hn2 : (s : K) ∉ _root_.Desingularization.LogRegularModels.nonUnits z₂ := fun h => ((hN _ s.2).mpr h).2 hu1
    exact (isUnitIn_of_notMem_nonUnits (hB2 _ s.2) hn2).2.2
  have hle : _root_.Desingularization.LogRegularModels.localizationAt B p ≤ z₂ := by
    intro y hy
    obtain ⟨a, s, hs, rfl⟩ := localizationAt_repr_aux hp hy
    exact z₂.mul_mem (hB2 _ a.2) (hinv s hs)
  refine ⟨hle, ?_⟩
  intro f hf
  obtain ⟨a, s, hs, rfl⟩ := localizationAt_repr_aux hp hf.1
  have hs0 := coe_ne_zero_of_notMem_aux hs
  have ha : a ∈ p := by
    by_contra ha
    have ha0 := coe_ne_zero_of_notMem_aux ha
    apply hf.2
    refine ⟨hf.1, mul_ne_zero ha0 (inv_ne_zero hs0), ?_⟩
    rw [mul_inv, inv_inv]
    exact (_root_.Desingularization.LogRegularModels.localizationAt B p).mul_mem (hmem _ (Or.inr ⟨a, ha, rfl⟩)) (hmem _ (Or.inl s.2))
  have haN1 : (a : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits (_root_.Desingularization.LogRegularModels.localizationAt B p) := by
    refine ⟨hmem _ (Or.inl a.2), ?_⟩
    rintro ⟨-, ha0, hainv⟩
    obtain ⟨a', s', hs', he⟩ := localizationAt_repr_aux hp hainv
    have hs0' := coe_ne_zero_of_notMem_aux hs'
    apply hs'
    have e1 : (a' : K) = (a : K)⁻¹ * s' := by
      rw [he, mul_assoc, inv_mul_cancel₀ hs0', mul_one]
    have hprod : s' = a * a' := by
      apply Subtype.ext
      push_cast
      rw [e1, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    rw [hprod]
    exact p.mul_mem_right a' ha
  have haN2 := (hN _ a.2).mp haN1
  rw [mul_comm]
  exact mul_mem_nonUnits hl2 haN2 (hinv s hs)

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Domination
