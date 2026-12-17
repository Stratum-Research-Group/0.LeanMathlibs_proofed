import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Modifications
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem idealMul_comm (I J : IdealSheaf vk K) : idealMul I J = idealMul J I := by
  funext R; unfold idealMul; congr 1; ext f
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩ <;> exact ⟨b, hb, a, ha, mul_comm _ _⟩

theorem isPrincipalAt_of_span_eq_span_singleton {X : IdealSheaf vk K} {R : Subalgebra vk.integer K} {T : Set K} (hT : X R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T) {a : K}
    (h : Submodule.span R (X R) = Submodule.span R {a}) : IsPrincipalAt X R := by
  refine ⟨a, ?_⟩
  rw [hT] at h ⊢
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at h ⊢
  rw [span_eq] at h
  rw [h]

theorem span_eq_span_singleton_of_eq_span_singleton {X : IdealSheaf vk K} {R : Subalgebra vk.integer K} {a : K} (h : X R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {a}) :
    Submodule.span R (X R) = Submodule.span R {a} := by
  rw [h]; unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [span_eq]

theorem principal_idealMul {X Y : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hX : IsPrincipalAt X R) (hY : IsPrincipalAt Y R) :
    IsPrincipalAt (idealMul X Y) R := by
  obtain ⟨a, ha⟩ := hX; obtain ⟨b, hb⟩ := hY
  have e := span_idealMul (le_refl R) X Y
  rw [span_eq_span_singleton_of_eq_span_singleton ha, span_eq_span_singleton_of_eq_span_singleton hb, span_mul_span, Set.singleton_mul_singleton] at e
  exact isPrincipalAt_of_span_eq_span_singleton rfl e

theorem principal_idealPow {X : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hX : IsPrincipalAt X R) (n : ℕ) :
    IsPrincipalAt (idealPow X n) R := by
  obtain ⟨a, ha⟩ := hX
  refine ⟨a ^ n, ?_⟩
  unfold idealPow Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  rw [span_eq_span_singleton_of_eq_span_singleton ha, span_pow, Set.singleton_pow]

theorem exists_span_eq_singleton_of_idealMul_eq (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (hL : IsLocalSubalgebra R) {X Y : IdealSheaf vk K} {g : K} (g0 : g ≠ 0)
    (hg : idealMul X Y R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g}) : ∃ a, Submodule.span R (X R) = Submodule.span R {a} := by
  have e := span_idealMul (le_refl R) X Y
  rw [span_eq_span_singleton_of_eq_span_singleton hg] at e
  obtain ⟨a, -, ha⟩ := hB.princ_factor hL g0 e.symm
  exact ⟨a, ha⟩

theorem exists_span_eq_singleton_of_idealPow_eq (hB : SpecLocalizationProperties vk) {R : Subalgebra vk.integer K} (hL : IsLocalSubalgebra R) {X : IdealSheaf vk K} {g : K} (g0 : g ≠ 0)
    {n : ℕ} (hn : 0 < n) (hg : idealPow X n R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g}) : ∃ a, Submodule.span R (X R) = Submodule.span R {a} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : Submodule.span R (X R) ^ (m + 1) = Submodule.span R {g} := SetLike.coe_injective hg
  rw [pow_succ'] at e
  obtain ⟨a, -, ha⟩ := hB.princ_factor hL g0 e
  exact ⟨a, ha⟩

theorem ne_zero_of_apply_eq_span_singleton (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) {V : ModelSpace vk K} (hVv : IsSeparatedVariety V) {X : IdealSheaf vk K}
    (hX : IsCoherentIdealSheaf V X) {R} (hR : R ∈ V) {g : K} (hg : X R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g}) : g ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt (isOpenSubspace_self_of_isSeparatedVariety hV hVv) hX hR
  intro h0
  have hf : f ∈ X R := by rw [hT]; exact subset_span hfT
  rw [hg, h0] at hf
  obtain ⟨r, hr⟩ := mem_span_singleton.1 hf
  exact hf0 (by rw [← hr, smul_zero])

theorem add_mem_nonunitsIn (hB : SpecLocalizationProperties vk) {O : Subalgebra vk.integer K} (hL : IsLocalSubalgebra O) {a b : K} (ha : a ∈ nonunitsIn O)
    (hb : b ∈ nonunitsIn O) : a + b ∈ nonunitsIn O := by
  rw [← hB.nonU_add hL]; exact add_mem (subset_span ha) (subset_span hb)

theorem mul_mem_nonunitsIn (hB : SpecLocalizationProperties vk) {O : Subalgebra vk.integer K} (hL : IsLocalSubalgebra O) {a b : K} (ha : a ∈ O)
    (hb : b ∈ nonunitsIn O) : a * b ∈ nonunitsIn O := by
  rw [← hB.nonU_add hL]
  exact smul_mem (Submodule.span O (nonunitsIn O)) (⟨a, ha⟩ : O) (subset_span hb)

theorem one_not_mem_nonunitsIn {O : Subalgebra vk.integer K} : (1 : K) ∉ nonunitsIn O :=
  fun h => h.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem span_eq_span_singleton_of_mem_integralClosureIdeal (hB : SpecLocalizationProperties vk) (hC : IntegralClosureOfIdealProperties vk) {R : Subalgebra vk.integer K} (hL : IsLocalSubalgebra R) {X : Set K} {g : K}
    (h1 : X ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g}) (h2 : g ∈ GlobalPrincipalization.integralClosureIdeal R X) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R X = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g} := by
  by_cases hg : g ∈ Submodule.span R X
  · unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
    congr 1
    apply le_antisymm
    · rw [span_le]; exact h1
    · rw [span_le, Set.singleton_subset_iff]; exact hg
  · exfalso
    have hx : ∀ x ∈ X, ∃ r ∈ nonunitsIn R, x = g * r := by
      intro x hx
      obtain ⟨r, hr⟩ := mem_span_singleton.1 (h1 hx)
      refine ⟨r, ⟨r.2, fun hu => hg ?_⟩, ?_⟩
      · have hm : (⟨(r : K)⁻¹, hu.2.2⟩ : R) • x ∈ Submodule.span R X := smul_mem _ _ (subset_span hx)
        have e : (⟨(r : K)⁻¹, hu.2.2⟩ : R) • x = g := by
          rw [← hr, Subalgebra.smul_def, Subalgebra.smul_def]
          show (r : K)⁻¹ * ((r : K) * g) = g
          rw [inv_mul_cancel_left₀ hu.2.1]
        rw [e] at hm; exact hm
      · rw [← hr, Subalgebra.smul_def, smul_eq_mul, mul_comm]
    obtain ⟨O, hO, dO⟩ := hB.val_ex hL
    have hOL := (hB.val hO).1
    have hgO : g ∈ Submodule.span O X := (hC.val_dom hL).1 h2 O hO dO
    have key : ∀ y ∈ Submodule.span O X, ∃ n ∈ nonunitsIn O, y = g * n := by
      intro y hy
      induction hy using span_induction with
      | mem x hx' =>
        obtain ⟨r, hr, e⟩ := hx x hx'
        exact ⟨r, dO.2 hr, e⟩
      | zero => exact ⟨0, ⟨zero_mem _, fun hu => hu.2.1 rfl⟩, (mul_zero g).symm⟩
      | add x y _ _ a b =>
        obtain ⟨n1, h1, e1⟩ := a; obtain ⟨n2, h2, e2⟩ := b
        exact ⟨n1 + n2, add_mem_nonunitsIn hB hOL h1 h2, by rw [e1, e2, mul_add]⟩
      | smul o x _ a =>
        obtain ⟨n, hn, e⟩ := a
        refine ⟨o * n, mul_mem_nonunitsIn hB hOL o.2 hn, ?_⟩
        rw [Subalgebra.smul_def, e]; ring
    obtain ⟨n, hn, e⟩ := key g hgO
    have g0 : g ≠ 0 := fun h => hg (by rw [h]; exact zero_mem _)
    have n1 : n = 1 := mul_left_cancel₀ g0 (e.symm.trans (mul_one g).symm)
    rw [n1] at hn
    exact one_not_mem_nonunitsIn hn

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty
