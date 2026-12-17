import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ThickGroundChange
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace TriviallyValuedLift
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem ne_zero_of_valuation_eq_one {x : Ω} (h : w x = 1) : x ≠ 0 := by
  rintro rfl; simp at h

def centerSubring (κ : Subfield Ω) (D : Subalgebra κ Ω) : Subring Ω where
  carrier := Desingularization.LogResolution.LocalMonomialization.centerLocalization w D
  one_mem' := ⟨1, one_mem _, 1, one_mem _, map_one w, (div_one 1).symm⟩
  zero_mem' := ⟨0, zero_mem _, 1, one_mem _, map_one w, (zero_div 1).symm⟩
  add_mem' := by
    rintro _ _ ⟨g1, hg1, h1, hh1, hw1, rfl⟩ ⟨g2, hg2, h2, hh2, hw2, rfl⟩
    refine ⟨g1 * h2 + g2 * h1, add_mem (mul_mem hg1 hh2) (mul_mem hg2 hh1), h1 * h2, mul_mem hh1 hh2,
      by rw [map_mul, hw1, hw2, one_mul], ?_⟩
    have := ne_zero_of_valuation_eq_one hw1; have := ne_zero_of_valuation_eq_one hw2
    field_simp
  mul_mem' := by
    rintro _ _ ⟨g1, hg1, h1, hh1, hw1, rfl⟩ ⟨g2, hg2, h2, hh2, hw2, rfl⟩
    refine ⟨g1 * g2, mul_mem hg1 hg2, h1 * h2, mul_mem hh1 hh2, by rw [map_mul, hw1, hw2, one_mul], ?_⟩
    rw [div_mul_div_comm]
  neg_mem' := by
    rintro _ ⟨g1, hg1, h1, hh1, hw1, rfl⟩
    exact ⟨-g1, neg_mem hg1, h1, hh1, hw1, by rw [neg_div]⟩

theorem le_one_of_isTriviallyValued {κ' : Subfield Ω} (h : IsTriviallyValued w κ') {c : Ω} (hc : c ∈ κ') : w c ≤ 1 := by
  by_cases h0 : c = 0
  · simp [h0]
  · exact le_of_eq (h ⟨c, hc⟩ h0)

theorem eq_of_isTriviallyValued_of_sub_lt_one {κ' : Subfield Ω} (h : IsTriviallyValued w κ') {a c : Ω} (ha : a ∈ κ') (hc : c ∈ κ')
    (hac : w (a - c) < 1) : a = c := by
  by_contra hne
  have := h ⟨a - c, sub_mem ha hc⟩ (sub_ne_zero.mpr hne)
  exact absurd hac (by simp only at this; rw [this]; exact lt_irrefl 1)

theorem le_one_and_exists_close_of_mem_centerLocalization {κ κ' : Subfield Ω} (hκ' : IsTriviallyValued w κ') {m : ℕ} (g : Fin m → Ω) (ρ : ℝ≥0)
    (ι : κ →+* Ω) (hι : ∀ a : κ, ι a ∈ κ' ∧ w (ι a - a) ≤ ρ) (hρ : ρ < 1)
    (hg : ∀ i, w (g i) ≤ 1 ∧ ∃ c ∈ κ', w (g i - c) ≤ ρ) :
    ∀ y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w (Algebra.adjoin κ (Set.range g)), w y ≤ 1 ∧ ∃ c ∈ κ', w (y - c) ≤ ρ := by
  have hD : ∀ y ∈ Algebra.adjoin κ (Set.range g), w y ≤ 1 ∧ ∃ c ∈ κ', w (y - c) ≤ ρ := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hg i
    | algebraMap a =>
      refine ⟨?_, ι a, (hι a).1, ?_⟩
      · have h1 : w (ι a) ≤ 1 := le_one_of_isTriviallyValued hκ' (hι a).1
        have h2 : (algebraMap κ Ω a) = ι a - (ι a - a) := by
          rw [show algebraMap κ Ω a = (a : Ω) from rfl]; ring
        rw [h2]
        exact le_trans (Valuation.map_sub _ _ _) (max_le h1 (le_trans (hι a).2 hρ.le))
      · have : algebraMap κ Ω a - ι a = -(ι a - a) := by
          rw [show algebraMap κ Ω a = (a : Ω) from rfl]; ring
        rw [this, Valuation.map_neg]; exact (hι a).2
    | add x y _ _ hx hy =>
      obtain ⟨hx1, c1, hc1, hxc⟩ := hx
      obtain ⟨hy1, c2, hc2, hyc⟩ := hy
      refine ⟨le_trans (Valuation.map_add _ _ _) (max_le hx1 hy1), c1 + c2, add_mem hc1 hc2, ?_⟩
      have : x + y - (c1 + c2) = (x - c1) + (y - c2) := by ring
      rw [this]; exact le_trans (Valuation.map_add _ _ _) (max_le hxc hyc)
    | mul x y _ _ hx hy =>
      obtain ⟨hx1, c1, hc1, hxc⟩ := hx
      obtain ⟨hy1, c2, hc2, hyc⟩ := hy
      refine ⟨by rw [map_mul]; exact mul_le_one' hx1 hy1, c1 * c2, mul_mem hc1 hc2, ?_⟩
      have : x * y - c1 * c2 = x * (y - c2) + c2 * (x - c1) := by ring
      rw [this]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul]; exact le_trans (mul_le_mul' hx1 hyc) (by rw [one_mul])
      · rw [map_mul]; exact le_trans (mul_le_mul' (le_one_of_isTriviallyValued hκ' hc2) hxc) (by rw [one_mul])
  rintro _ ⟨a, ha, b, hb, hwb, rfl⟩
  obtain ⟨ha1, ca, hca, hac⟩ := hD a ha
  obtain ⟨-, cb, hcb, hbc⟩ := hD b hb
  have hwcb : w cb = 1 := by
    have h := Valuation.map_eq_of_sub_lt w (show w (cb - b) < w b by
      rw [Valuation.map_sub_swap, hwb]; exact lt_of_le_of_lt hbc hρ)
    rw [h, hwb]
  have hb0 := ne_zero_of_valuation_eq_one hwb
  have hcb0 := ne_zero_of_valuation_eq_one hwcb
  refine ⟨by rw [map_div₀, hwb, div_one]; exact ha1, ca / cb, div_mem hca hcb, ?_⟩
  have : a / b - ca / cb = ((a - ca) * cb - ca * (b - cb)) / (b * cb) := by
    field_simp; ring
  rw [this, map_div₀, map_mul, hwb, hwcb, mul_one, div_one]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul, hwcb, mul_one]; exact hac
  · rw [map_mul]; exact le_trans (mul_le_mul' (le_one_of_isTriviallyValued hκ' hca) hbc) (by rw [one_mul])

end TriviallyValuedLift
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace TriviallyValuedLift
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

def ltOneIdeal (A : Subring Ω) (hA : ∀ y ∈ A, w y ≤ 1) : Ideal A where
  carrier := {y | w (y : Ω) < 1}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul] at *
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hA _ c.2)) hx

theorem valuation_sub_lt_one_of_lt_one {x y a : Ω} (h1 : w (x - a) < 1) (h2 : w (y - a) < 1) : w (x - y) < 1 := by
  have : x - y = (x - a) - (y - a) := by ring
  rw [this]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)

theorem groundChangeDirection_of_generators {κ κ' : Subfield Ω} (hκ' : IsTriviallyValued w κ') (L : IntermediateField κ Ω)
    (ι : κ →+* Ω) (ρ₀ : ℝ≥0) (hρ₀ : ρ₀ < 1) (hι : ∀ a : κ, ι a ∈ κ' ∧ w (ι a - a) ≤ ρ₀)
    (hres : ∀ b ∈ L, w b = 1 → ∃ c ∈ κ', w (b - c) < 1)
    {m : ℕ} (g : Fin m → Ω) (hgL : ∀ i, g i ∈ L ∧ w (g i) ≤ 1)
    (hgen : ∀ a ∈ κ', ∃ y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w (Algebra.adjoin κ (Set.range g)), w (y - a) < 1) :
    GroundFieldChange.GroundChangeDirection w κ' κ L := by
  classical
  have hc : ∀ i, ∃ c ∈ κ', w (g i - c) < 1 := by
    intro i
    rcases lt_or_eq_of_le (hgL i).2 with h | h
    · exact ⟨0, zero_mem _, by simpa using h⟩
    · exact hres _ (hgL i).1 h
  choose c hcκ hcw using hc
  set ρ : ℝ≥0 := max ρ₀ (Finset.univ.sup fun i => w (g i - c i)) with hρdef
  have hρ : ρ < 1 := max_lt hρ₀ ((Finset.sup_lt_iff (by simp)).mpr fun i _ => hcw i)
  have hg' : ∀ i, w (g i) ≤ 1 ∧ ∃ c' ∈ κ', w (g i - c') ≤ ρ := fun i =>
    ⟨(hgL i).2, c i, hcκ i, le_trans (Finset.le_sup (f := fun i => w (g i - c i)) (Finset.mem_univ i))
      (le_max_right _ _)⟩
  have hι' : ∀ a : κ, ι a ∈ κ' ∧ w (ι a - a) ≤ ρ := fun a => ⟨(hι a).1, le_trans (hι a).2 (le_max_left _ _)⟩
  have hP := le_one_and_exists_close_of_mem_centerLocalization hκ' g ρ ι hι' hρ hg'
  let A : Subring Ω := centerSubring (w := w) κ (Algebra.adjoin κ (Set.range g))
  have hA : ∀ y ∈ A, w y ≤ 1 := fun y hy => (hP y hy).1
  let nn : Ideal A := ltOneIdeal A hA
  have hsel : ∀ a : κ', ∃ y : A, w ((y : Ω) - a) < 1 := fun a => by
    obtain ⟨y, hy, h⟩ := hgen a a.2
    exact ⟨⟨y, hy⟩, h⟩
  choose s hs using hsel
  have mk_eq : ∀ (y y' : A) (a : Ω), w ((y : Ω) - a) < 1 → w ((y' : Ω) - a) < 1 →
      Ideal.Quotient.mk nn y = Ideal.Quotient.mk nn y' := by
    intro y y' a h1 h2
    refine Ideal.Quotient.eq.mpr ?_
    show w ((y : Ω) - (y' : Ω)) < 1
    exact valuation_sub_lt_one_of_lt_one h1 h2
  let φ : κ' →+* A ⧸ nn :=
    { toFun := fun a => Ideal.Quotient.mk nn (s a)
      map_one' := by
        refine (mk_eq (s 1) 1 1 (by simpa using hs 1) (by simp)).trans (map_one _)
      map_mul' := by
        intro a b
        refine (mk_eq (s (a * b)) (s a * s b) ((a : Ω) * b) (by simpa using hs (a * b)) ?_).trans (map_mul _ _ _)
        rw [Subring.coe_mul]
        have : (s a : Ω) * s b - a * b = s a * (s b - b) + b * (s a - a) := by ring
        rw [this]
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hA _ (s a).2)) (hs b)
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (le_one_of_isTriviallyValued hκ' b.2)) (hs a)
      map_zero' := by
        refine (mk_eq (s 0) 0 0 (by simpa using hs 0) (by simp)).trans (map_zero _)
      map_add' := by
        intro a b
        refine (mk_eq (s (a + b)) (s a + s b) ((a : Ω) + b) (by simpa using hs (a + b)) ?_).trans (map_add _ _ _)
        rw [Subring.coe_add]
        have : (s a : Ω) + s b - (a + b) = (s a - a) + (s b - b) := by ring
        rw [this]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hs a) (hs b)) }
  refine ⟨Algebra.adjoin κ (Set.range g), A, nn, φ, ρ, ?_, ?_, rfl, hρ, ?_, ?_⟩
  · exact ⟨Finset.univ.image g, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  · intro x hx
    refine ⟨?_, (hP x ⟨x, hx, 1, one_mem _, map_one w, (div_one x).symm⟩).1⟩
    have hle : Algebra.adjoin κ (Set.range g) ≤ L.toSubalgebra :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (hgL i).1)
    exact hle hx
  · intro x hx
    have hx' : w (x : Ω) < 1 := hx
    obtain ⟨-, c0, hc0, hxc⟩ := hP x x.2
    have hc00 : c0 = 0 := by
      refine eq_of_isTriviallyValued_of_sub_lt_one hκ' hc0 (zero_mem _) ?_
      rw [sub_zero]
      have : c0 = x - (x - c0) := by ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx' (lt_of_le_of_lt hxc hρ))
    rw [hc00, sub_zero] at hxc; exact hxc
  · intro a y hy
    have h1 : w ((y : Ω) - (s a : Ω)) < 1 := by
      have := Ideal.Quotient.eq.mp hy
      exact this
    have hya : w ((y : Ω) - a) < 1 := by
      have : (y : Ω) - a = ((y : Ω) - s a) + ((s a : Ω) - a) := by ring
      rw [this]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 (hs a))
    obtain ⟨-, c0, hc0, hyc⟩ := hP y y.2
    have hac : (a : Ω) = c0 := by
      refine eq_of_isTriviallyValued_of_sub_lt_one hκ' a.2 hc0 ?_
      have : (a : Ω) - c0 = -((y : Ω) - a) + ((y : Ω) - c0) := by ring
      rw [this]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ (lt_of_le_of_lt hyc hρ))
      rw [Valuation.map_neg]; exact hya
    rw [hac]; exact hyc

end TriviallyValuedLift
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ResidueFieldFG : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
      ¬ Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L →
      ∃ (m : ℕ) (g : Fin m → Ω), (∀ i, g i ∈ L ∧ w (g i) ≤ 1) ∧
        ∀ b ∈ L, w b ≤ 1 → ∃ y ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w (Algebra.adjoin κ (Set.range g)), w (b - y) < 1

def ExistsResidueFieldLiftWithPBasis : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
      ¬ Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L → ThickLocalUniformization.IsThick p (Desingularization.restrict w L) →
    ∀ (r : ℕ) (x' : Fin r → Ω), 0 < r → Desingularization.MultiplicativelyIndependentValues w x' → Desingularization.rationalRank (Desingularization.restrict w L) = r →
      (∀ i, x' i ∈ L ∧ w (x' i) ≤ 1) → (∀ b ∈ L, b ≠ 0 → ∃ e : Fin r → ℤ, w b = ∏ i, w (x' i) ^ e i) →
      ∃ κ' : Subfield Ω, IsTriviallyValued w κ' ∧ ThickLocalUniformization.IsFFinite κ' p ∧
        (∀ a ∈ κ', w a ≤ 1) ∧ ThickLocalUniformization.InValuationClosure w (κ' : Set Ω) (L : Set Ω) ∧
        (∀ b ∈ L, w b = 1 → ∃ c ∈ κ', w (b - c) < 1) ∧
        (∃ (ι : κ →+* Ω) (ρ : ℝ≥0), ρ < 1 ∧ ∀ a : κ, ι a ∈ κ' ∧ w (ι a - a) ≤ ρ) ∧
        (∃ (N : ℕ) (τ₁ : Fin N → L) (τ₂ : Fin N → IntermediateField.adjoin κ' (Set.range x')),
          (∀ i, (τ₁ i : Ω) = τ₂ i ∧ w (τ₁ i : Ω) ≤ 1) ∧ ThickLocalUniformization.IsPBasis p τ₁ ∧ ThickLocalUniformization.IsPBasis p τ₂)

theorem existsCoefficientFieldOfCorankZero_of_residueFieldFG (hC : ExistsResidueFieldLiftWithPBasis.{u} p) (hR : ResidueFieldFG.{u} p) : ExistsCoefficientFieldOfCorankZero.{u} p := by
  intro Ω _ _ _ w hw κ L hF hV hc hT r x' hr hxi hrk hx hval
  obtain ⟨κ', hκ', hFF, hball, hcl, hres, hι, hpb⟩ := hC Ω w hw κ L hF hV hc hT r x' hr hxi hrk hx hval
  obtain ⟨m, g, hgL, hgen⟩ := hR Ω w hw κ L hF hV hc
  refine ⟨κ', hκ', hFF, hball, hcl, hres, hι, hpb, ?_⟩
  obtain ⟨ι, ρ₀, hρ₀, hιb⟩ := hι
  refine TriviallyValuedLift.groundChangeDirection_of_generators hκ' L ι ρ₀ hρ₀ hιb hres g hgL ?_
  intro a ha
  obtain ⟨b, hb, hab⟩ := hcl a ha 1 one_pos
  have hb1 : w b ≤ 1 := by
    have : b = a - (a - b) := by ring
    rw [this]; exact le_trans (Valuation.map_sub _ _ _) (max_le (hball a ha) hab.le)
  obtain ⟨y, hy, hby⟩ := hgen b hb hb1
  refine ⟨y, hy, ?_⟩
  have : y - a = -(b - y) - (a - b) := by ring
  rw [this]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ hab)
  rw [Valuation.map_neg]; exact hby

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
