import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteUnitCovers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_coe_iff_isUnit {R : Subalgebra vk.integer K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : R) (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      exact_mod_cast congrArg Subtype.val u.mul_inv
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one e, ?_⟩
    rw [inv_eq_of_mul_eq_one_right e]
    exact ((u⁻¹ : Rˣ) : R).2

theorem inv_mem_of_isUnit {S : Subring K} {a : S} (h : IsUnit a) : (a : K)⁻¹ ∈ S := by
  obtain ⟨u, rfl⟩ := h
  have e : ((u : S) : K) * ((u⁻¹ : Sˣ) : S) = 1 := by
    exact_mod_cast congrArg Subtype.val u.mul_inv
  rw [inv_eq_of_mul_eq_one_right e]
  exact ((u⁻¹ : Sˣ) : S).2

theorem isLocalRing_of_isLocalSubalgebra {R : Subalgebra vk.integer K} (h : IsLocalSubalgebra R) : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases h a a.2 with h | h
    · exact Or.inl ((isUnitIn_coe_iff_isUnit a).1 h)
    · exact Or.inr ((isUnitIn_coe_iff_isUnit (1 - a)).1 (by push_cast; exact h))

def mulMaximalIdeal (R : Subalgebra vk.integer K) [IsLocalRing R] (g : K) : Submodule R K where
  carrier := {z | ∃ r : R, r ∈ IsLocalRing.maximalIdeal R ∧ z = g * r}
  add_mem' := by
    rintro _ _ ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    exact ⟨r + s, add_mem hr hs, by push_cast; ring⟩
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro c _ ⟨r, hr, rfl⟩
    exact ⟨c * r, Ideal.mul_mem_left _ c hr, by
      show (c : K) * (g * r) = g * ((c * r : R) : K); push_cast; ring⟩

theorem not_mem_mulMaximalIdeal_self {R : Subalgebra vk.integer K} [IsLocalRing R] {g : K} (h0 : g ≠ 0) : g ∉ mulMaximalIdeal R g := by
  rintro ⟨r, hr, e⟩
  have : r = 1 := Subtype.ext (mul_left_cancel₀ h0 (e.symm.trans (mul_one g).symm))
  rw [this] at hr
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 hr)

theorem isUnit_of_not_mem_maximalIdeal {R : Subalgebra vk.integer K} [IsLocalRing R] {a : R} (ha : a ∉ IsLocalRing.maximalIdeal R) :
    IsUnit a := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at ha
  exact ha

theorem exists_mem_span_eq_span_singleton_of_eq_singleton {R : Subalgebra vk.integer K} {T : Set K} {g : K} (hR : IsLocalSubalgebra R) (h0 : g ≠ 0)
    (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g}) : ∃ t ∈ T, t ≠ 0 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {t} := by
  have := isLocalRing_of_isLocalSubalgebra hR
  have h' : Submodule.span R T = Submodule.span R {g} := SetLike.coe_injective h
  by_contra hcon
  push Not at hcon
  apply not_mem_mulMaximalIdeal_self (R := R) h0
  have hle : Submodule.span R T ≤ mulMaximalIdeal R g := by
    rw [span_le]
    intro t ht
    have : t ∈ Submodule.span R {g} := by rw [← h']; exact subset_span ht
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 this
    by_cases ha : a ∈ IsLocalRing.maximalIdeal R
    · exact ⟨a, ha, by show (a : K) * g = g * a; ring⟩
    · have hu := isUnit_of_not_mem_maximalIdeal ha
      exfalso
      have hne : a • g ≠ 0 := by
        show (a : K) * g ≠ 0
        exact mul_ne_zero ((isUnitIn_coe_iff_isUnit a).2 hu).2.1 h0
      exact hcon _ ht hne (by unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [h', span_singleton_smul_eq hu])
  apply hle
  rw [h']
  exact mem_span_singleton_self g

theorem exists_eq_span_singleton_of_mul_eq_span_singleton {R : Subalgebra vk.integer K} {I J : Submodule R K} {g : K} (hR : IsLocalSubalgebra R) (h0 : g ≠ 0)
    (h : I * J = Submodule.span R {g}) : ∃ a, a ≠ 0 ∧ I = Submodule.span R {a} := by
  have := isLocalRing_of_isLocalSubalgebra hR
  have hex : ∃ x ∈ I, ∃ y ∈ J, x * y ∉ mulMaximalIdeal R g := by
    by_contra hc
    push Not at hc
    have hle : I * J ≤ mulMaximalIdeal R g := Submodule.mul_le.2 hc
    apply not_mem_mulMaximalIdeal_self (R := R) h0
    apply hle
    rw [h]
    exact mem_span_singleton_self g
  obtain ⟨x, hx, y, hy, hxy⟩ := hex
  have hm : x * y ∈ Submodule.span R {g} := by rw [← h]; exact Submodule.mul_mem_mul hx hy
  obtain ⟨r, hr⟩ := mem_span_singleton.1 hm
  have hr' : (r : K) * g = x * y := hr
  have hru : IsUnit r := by
    by_contra hn
    exact hxy ⟨r, by rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; exact hn, by rw [← hr']; ring⟩
  have hrU := (isUnitIn_coe_iff_isUnit r).2 hru
  have hr0 := hrU.2.1
  have hxy0 : x * y ≠ 0 := by rw [← hr']; exact mul_ne_zero hr0 h0
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy0
  refine ⟨x, hx0, le_antisymm ?_ ?_⟩
  · intro z hz
    have hzm : z * y ∈ Submodule.span R {g} := by rw [← h]; exact Submodule.mul_mem_mul hz hy
    obtain ⟨s, hs⟩ := mem_span_singleton.1 hzm
    have hs' : (s : K) * g = z * y := hs
    rw [mem_span_singleton]
    refine ⟨s * ⟨_, hrU.2.2⟩, ?_⟩
    show ((s * ⟨_, hrU.2.2⟩ : R) : K) * x = z
    have hz' : z = s * g / y := by rw [hs', mul_div_cancel_right₀ _ hy0]
    have hx' : x = r * g / y := by rw [hr', mul_div_cancel_right₀ _ hy0]
    push_cast
    rw [hz', hx']
    field_simp
  · rw [span_le]
    exact Set.singleton_subset_iff.2 hx

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers
