import Desingularization.SemistableReduction.LogChartAlgebra.ProperBirational
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mulIdeal_comm (I J : Desingularization.LogRegularModels.IdealSheaf k K) : mulIdeal I J = mulIdeal J I := by
  funext R; unfold mulIdeal; congr 1; ext f
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩ <;> exact ⟨b, hb, a, ha, mul_comm _ _⟩

theorem isPrincipalAt_of_span_eq_singleton {X : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {T : Set K} (hT : X R = Desingularization.LogRegularModels.spanIn R T) {a : K}
    (h : span R (X R) = span R {a}) : IsPrincipalAt X R := by
  refine ⟨a, ?_⟩
  rw [hT] at h ⊢
  unfold Desingularization.LogRegularModels.spanIn at h ⊢
  rw [span_eq] at h
  rw [h]

theorem span_eq_singleton_of_eq_spanIn_singleton {X : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {a : K} (h : X R = Desingularization.LogRegularModels.spanIn R {a}) :
    span R (X R) = span R {a} := by
  rw [h]; unfold Desingularization.LogRegularModels.spanIn; rw [span_eq]

theorem isPrincipalAt_mulIdeal {X Y : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hX : IsPrincipalAt X R) (hY : IsPrincipalAt Y R) :
    IsPrincipalAt (mulIdeal X Y) R := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb⟩ := hY
  have e := span_mulIdeal (le_refl R) X Y
  rw [span_eq_singleton_of_eq_spanIn_singleton ha, span_eq_singleton_of_eq_spanIn_singleton hb, span_mul_span, Set.singleton_mul_singleton] at e
  exact isPrincipalAt_of_span_eq_singleton rfl e

theorem isPrincipalAt_powIdeal {X : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hX : IsPrincipalAt X R) (n : ℕ) :
    IsPrincipalAt (powIdeal X n) R := by
  obtain ⟨a, ha⟩ := hX
  refine ⟨a ^ n, ?_⟩
  unfold powIdeal Desingularization.LogRegularModels.spanIn
  rw [span_eq_singleton_of_eq_spanIn_singleton ha, span_pow, Set.singleton_pow]

theorem exists_span_eq_singleton_of_mulIdeal_eq (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hL : IsLocalSubalgebra R) {X Y : Desingularization.LogRegularModels.IdealSheaf k K} {g : K} (g0 : g ≠ 0)
    (hg : mulIdeal X Y R = Desingularization.LogRegularModels.spanIn R {g}) : ∃ a, span R (X R) = span R {a} := by
  have e := span_mulIdeal (le_refl R) X Y
  rw [span_eq_singleton_of_eq_spanIn_singleton hg] at e
  obtain ⟨a, -, ha⟩ := hB.princ_factor hL g0 e.symm
  exact ⟨a, ha⟩

theorem exists_span_eq_singleton_of_powIdeal_eq (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hL : IsLocalSubalgebra R) {X : Desingularization.LogRegularModels.IdealSheaf k K} {g : K} (g0 : g ≠ 0)
    {n : ℕ} (hn : 0 < n) (hg : powIdeal X n R = Desingularization.LogRegularModels.spanIn R {g}) : ∃ a, span R (X R) = span R {a} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : span R (X R) ^ (m + 1) = span R {g} := SetLike.coe_injective hg
  rw [pow_succ'] at e
  obtain ⟨a, -, ha⟩ := hB.princ_factor hL g0 e
  exact ⟨a, ha⟩

theorem generator_ne_zero_of_eq_spanIn_singleton (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {V : Desingularization.LogRegularModels.Model k K} (hVv : Desingularization.LogRegularModels.IsNormalVariety V) {X : Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : Desingularization.LogRegularModels.IsCoherentIdeal V X) {R} (hR : R ∈ V) {g : K} (hg : X R = Desingularization.LogRegularModels.spanIn R {g}) : g ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt (isOpenIn_self hV hVv) hX hR
  intro h0
  have hf : f ∈ X R := by rw [hT]; exact subset_span hfT
  rw [hg, h0] at hf
  obtain ⟨r, hr⟩ := mem_span_singleton.1 hf
  exact hf0 (by rw [← hr, smul_zero])

theorem add_mem_nonUnits (hB : SubalgebraSpectrumProperties k) {O : Subalgebra k K} (hL : IsLocalSubalgebra O) {a b : K} (ha : a ∈ Desingularization.LogRegularModels.nonUnits O)
    (hb : b ∈ Desingularization.LogRegularModels.nonUnits O) : a + b ∈ Desingularization.LogRegularModels.nonUnits O := by
  rw [← hB.nonU_add hL]
  exact add_mem (subset_span ha) (subset_span hb)

theorem mul_mem_nonUnits (hB : SubalgebraSpectrumProperties k) {O : Subalgebra k K} (hL : IsLocalSubalgebra O) {a b : K} (ha : a ∈ O)
    (hb : b ∈ Desingularization.LogRegularModels.nonUnits O) : a * b ∈ Desingularization.LogRegularModels.nonUnits O := by
  rw [← hB.nonU_add hL]
  exact smul_mem (span O (Desingularization.LogRegularModels.nonUnits O)) (⟨a, ha⟩ : O) (subset_span hb)

theorem one_not_mem_nonUnits {O : Subalgebra k K} : (1 : K) ∉ Desingularization.LogRegularModels.nonUnits O :=
  fun h => h.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem spanIn_eq_singleton_of_mem_integralClosure (hB : SubalgebraSpectrumProperties k) (hC : IntegralClosureProperties k) {R : Subalgebra k K} (hL : IsLocalSubalgebra R) {X : Set K} {g : K}
    (h1 : X ⊆ Desingularization.LogRegularModels.spanIn R {g}) (h2 : g ∈ Desingularization.LogRegularModels.integralClosureIdeal R X) : Desingularization.LogRegularModels.spanIn R X = Desingularization.LogRegularModels.spanIn R {g} := by
  by_cases hg : g ∈ span R X
  · unfold Desingularization.LogRegularModels.spanIn
    congr 1
    apply le_antisymm
    · rw [span_le]; exact h1
    · rw [span_le, Set.singleton_subset_iff]; exact hg
  · exfalso
    have hx : ∀ x ∈ X, ∃ r ∈ Desingularization.LogRegularModels.nonUnits R, x = g * r := by
      intro x hx
      obtain ⟨r, hr⟩ := mem_span_singleton.1 (h1 hx)
      refine ⟨r, ⟨r.2, fun hu => hg ?_⟩, ?_⟩
      · have hm : (⟨(r : K)⁻¹, hu.2.2⟩ : R) • x ∈ span R X := smul_mem _ _ (subset_span hx)
        have e : (⟨(r : K)⁻¹, hu.2.2⟩ : R) • x = g := by
          rw [← hr, Subalgebra.smul_def, Subalgebra.smul_def]
          show (r : K)⁻¹ * ((r : K) * g) = g
          rw [inv_mul_cancel_left₀ hu.2.1]
        rw [e] at hm
        exact hm
      · rw [← hr, Subalgebra.smul_def, smul_eq_mul, mul_comm]
    obtain ⟨O, hO, dO⟩ := hB.val_ex hL
    have hOL := (hB.val hO).1
    have hgO : g ∈ span O X := (hC.val_dom hL).1 h2 O hO dO
    have key : ∀ y ∈ span O X, ∃ n ∈ Desingularization.LogRegularModels.nonUnits O, y = g * n := by
      intro y hy
      induction hy using span_induction with
      | mem x hx' =>
        obtain ⟨r, hr, e⟩ := hx x hx'
        exact ⟨r, dO.2 hr, e⟩
      | zero => exact ⟨0, ⟨zero_mem _, fun hu => hu.2.1 rfl⟩, (mul_zero g).symm⟩
      | add x y _ _ a b =>
        obtain ⟨n1, h1, e1⟩ := a
        obtain ⟨n2, h2, e2⟩ := b
        exact ⟨n1 + n2, add_mem_nonUnits hB hOL h1 h2, by rw [e1, e2, mul_add]⟩
      | smul o x _ a =>
        obtain ⟨n, hn, e⟩ := a
        refine ⟨o * n, mul_mem_nonUnits hB hOL o.2 hn, ?_⟩
        rw [Subalgebra.smul_def, e]; ring
    obtain ⟨n, hn, e⟩ := key g hgO
    have g0 : g ≠ 0 := fun h => hg (by rw [h]; exact zero_mem _)
    have n1 : n = 1 := mul_left_cancel₀ g0 (e.symm.trans (mul_one g).symm)
    rw [n1] at hn
    exact one_not_mem_nonUnits hn

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties
