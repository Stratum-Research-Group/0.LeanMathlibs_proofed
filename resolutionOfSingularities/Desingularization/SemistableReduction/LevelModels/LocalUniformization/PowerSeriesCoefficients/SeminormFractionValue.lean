import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeminormPointLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {ν : K → ℝ}

def zeroLocusIdeal (h : IsBoundedMulSeminorm R ν) : Ideal R where
  carrier := {f | ν f = 0}
  add_mem' {x y} hx hy := by
    show ν ((x : K) + y) = 0
    have hx' : ν x = 0 := hx
    have hy' : ν y = 0 := hy
    have e := h.add _ x.2 _ y.2
    rw [hx', hy', max_self] at e
    linarith [h.nonneg ((x : K) + y)]
  zero_mem' := by show ν ((0 : R) : K) = 0; simpa using h.zero
  smul_mem' c x hx := by
    show ν ((c : K) * x) = 0
    simp only [Set.mem_ofPred_eq] at hx
    rw [h.mul _ c.2 _ x.2, hx, mul_zero]

theorem zeroLocusIdeal_isPrime (h : IsBoundedMulSeminorm R ν) : (zeroLocusIdeal h).IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨fun ht => ?_, fun {x y} hxy => ?_⟩
  · have : (1 : R) ∈ zeroLocusIdeal h := ht ▸ Submodule.mem_top
    have h1 : ν ((1 : R) : K) = 0 := this
    rw [OneMemClass.coe_one, h.one] at h1
    exact one_ne_zero h1
  · have : ν ((x : K) * y) = 0 := hxy
    rw [h.mul _ x.2 _ y.2] at this
    exact mul_eq_zero.1 this

def ltOneIdeal (h : IsBoundedMulSeminorm R ν) : Ideal R where
  carrier := {f | ν f < 1}
  add_mem' {x y} hx hy := by
    show ν ((x : K) + y) < 1
    exact lt_of_le_of_lt (h.add _ x.2 _ y.2) (max_lt hx hy)
  zero_mem' := by show ν ((0 : R) : K) < 1; simp [h.zero]
  smul_mem' c x hx := by
    show ν ((c : K) * x) < 1
    simp only [Set.mem_ofPred_eq] at hx
    rw [h.mul _ c.2 _ x.2]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (h.nonneg _) (h.le_one _ c.2)) hx

theorem ltOneIdeal_isPrime (h : IsBoundedMulSeminorm R ν) : (ltOneIdeal h).IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨fun ht => ?_, fun {x y} hxy => ?_⟩
  · have : (1 : R) ∈ ltOneIdeal h := ht ▸ Submodule.mem_top
    have h1 : ν ((1 : R) : K) < 1 := this
    rw [OneMemClass.coe_one, h.one] at h1
    exact lt_irrefl _ h1
  · have hxy' : ν ((x : K) * y) < 1 := hxy
    rw [h.mul _ x.2 _ y.2] at hxy'
    by_contra hc
    push Not at hc
    have hx : ¬ ν x < 1 := hc.1
    have hy : ¬ ν y < 1 := hc.2
    push Not at hx hy
    nlinarith [h.nonneg x]

def IsFractionWithNonzeroDenom (R : Subalgebra vk.integer K) (ν : K → ℝ) (x : K) : Prop := ∃ a b : K, a ∈ R ∧ b ∈ R ∧ ν b ≠ 0 ∧ x = a / b

open Classical in
noncomputable def fractionValue (R : Subalgebra vk.integer K) (ν : K → ℝ) (x : K) : ℝ :=
  if h : IsFractionWithNonzeroDenom R ν x then ν h.choose / ν h.choose_spec.choose else 0

theorem map_div_eq_map_div_of_div_eq (h : IsBoundedMulSeminorm R ν) {a b a' b' : K} (ha : a ∈ R) (hb : b ∈ R) (hb0 : ν b ≠ 0) (ha' : a' ∈ R)
    (hb' : b' ∈ R) (hb0' : ν b' ≠ 0) (he : a / b = a' / b') : ν a / ν b = ν a' / ν b' := by
  have nz : ∀ {c : K}, ν c ≠ 0 → c ≠ 0 := fun hc e => hc (by rw [e, h.zero])
  rw [div_eq_div_iff (nz hb0) (nz hb0')] at he
  have e3 : ν a * ν b' = ν a' * ν b := by
    rw [← h.mul _ ha _ hb', ← h.mul _ ha' _ hb, he]
  rw [div_eq_div_iff hb0 hb0']
  exact e3

theorem fractionValue_div (h : IsBoundedMulSeminorm R ν) {a b : K} (ha : a ∈ R) (hb : b ∈ R) (hb0 : ν b ≠ 0) : fractionValue R ν (a / b) = ν a / ν b := by
  have hF : IsFractionWithNonzeroDenom R ν (a / b) := ⟨a, b, ha, hb, hb0, rfl⟩
  unfold fractionValue
  rw [dif_pos hF]
  obtain ⟨ha', hb', hb0', he⟩ := hF.choose_spec.choose_spec
  exact (map_div_eq_map_div_of_div_eq h ha hb hb0 ha' hb' hb0' he).symm

theorem mem_localizationAt_zeroLocusIdeal_iff (h : IsBoundedMulSeminorm R ν) {x : K} : x ∈ localizationAt R (zeroLocusIdeal h) ↔ IsFractionWithNonzeroDenom R ν x := by
  rw [mem_localizationAt_iff (zeroLocusIdeal_isPrime h)]
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨a, b, a.2, b.2, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, hb0, rfl⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, rfl⟩
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints
