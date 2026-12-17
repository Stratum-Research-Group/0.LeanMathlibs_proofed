import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.SemistableBlowupOverStrata
open IsLocalRing
open scoped NNReal
namespace Desingularization.SemistableReduction.SemistableCharts.ValuationCenter
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnit_of_inv_mem {S : Subring K} {x : K} (hx : x ∈ S) (h0 : x ≠ 0) (h : x⁻¹ ∈ S) :
    IsUnit (⟨x, hx⟩ : S) :=
  IsUnit.of_mul_eq_one (⟨x⁻¹, h⟩ : S) (Subtype.ext (mul_inv_cancel₀ h0))

theorem ne_zero_and_inv_mem_of_isUnit {S : Subring K} (y : S) (h : IsUnit y) : (y : K) ≠ 0 ∧ (y : K)⁻¹ ∈ S := by
  obtain ⟨z, hz⟩ := h.exists_right_inv
  have e : (y : K) * z = 1 := congrArg Subtype.val hz
  have h0 : (y : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
  refine ⟨h0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_right e]
  exact z.2

noncomputable def pointOfValuation (w : Valuation K ℝ≥0) (hw : ∀ c : k, w (algebraMap k K c) = vk c) : SeminormPoint vk K where
  R := ⊤
  v x := ((w x : ℝ≥0) : ℝ)
  junk _ hx := absurd Algebra.mem_top hx
  nonneg x := NNReal.coe_nonneg _
  one := by simp
  mul x _ y _ := by simp
  add x _ y _ := by exact_mod_cast w.map_add x y
  triv := Or.inl fun c => by rw [hw]
  supp x _ := by
    simp only [IsUnitIn, Algebra.mem_top, true_and, and_true, ne_eq, not_not, NNReal.coe_eq_zero, map_eq_zero]

theorem mem_support_of_support_eq_top {w : SeminormPoint vk K} (hw : w.R = ⊤) (x : K) : x ∈ w.R := by rw [hw]; trivial

theorem toFun_zero (w : SeminormPoint vk K) : w.v 0 = 0 := by
  by_cases h : (0 : K) ∈ w.R
  · exact (w.supp 0 h).2 fun hu => hu.2.1 rfl
  · exact w.junk 0 h

theorem toFun_algebraMap_le_one (w : SeminormPoint vk K) (c : vk.integer) : w.v (algebraMap k K (c : k)) ≤ 1 := by
  rcases w.triv with h | h
  · rw [h]; exact_mod_cast c.2
  · by_cases hc : (c : k) = 0
    · rw [hc, map_zero, toFun_zero]; exact zero_le_one
    · exact (h _ hc).le

def pointValuationSubalgebra (w : SeminormPoint vk K) (hw : w.R = ⊤) : Subalgebra vk.integer K where
  carrier := {x | w.v x ≤ 1}
  mul_mem' {x y} hx hy := by
    change w.v (x * y) ≤ 1
    rw [w.mul x (mem_support_of_support_eq_top hw x) y (mem_support_of_support_eq_top hw y)]
    exact mul_le_one₀ hx (w.nonneg y) hy
  add_mem' {x y} hx hy := (w.add x (mem_support_of_support_eq_top hw x) y (mem_support_of_support_eq_top hw y)).trans (max_le hx hy)
  algebraMap_mem' c := toFun_algebraMap_le_one w c

theorem toFun_mul_toFun_inv_eq_one {w : SeminormPoint vk K} (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : w.v x * w.v x⁻¹ = 1 := by
  rw [← w.mul x (mem_support_of_support_eq_top hw x) _ (mem_support_of_support_eq_top hw _), mul_inv_cancel₀ hx, w.one]

theorem mem_or_inv_mem_pointValuationSubalgebra {w : SeminormPoint vk K} (hw : w.R = ⊤) (x : K) : x ∈ pointValuationSubalgebra w hw ∨ x⁻¹ ∈ pointValuationSubalgebra w hw := by
  by_cases hx : x = 0
  · left; rw [hx]; exact (pointValuationSubalgebra w hw).zero_mem
  have := toFun_mul_toFun_inv_eq_one hw hx
  change w.v x ≤ 1 ∨ w.v x⁻¹ ≤ 1
  by_contra h
  push Not at h
  nlinarith [h.1, h.2]

theorem pointValuationSubalgebra_dominates {w : SeminormPoint vk K} (hw : w.R = ⊤) {R : Subalgebra vk.integer K} (h : w.HasCenter R) : Dominates (pointValuationSubalgebra w hw) R := by
  refine ⟨fun f hf => (h.2 f hf).1, fun f ⟨hf, hu⟩ => ⟨(h.2 f hf).1, fun hu' => ?_⟩⟩
  have hlt := (h.2 f hf).2.2 hu
  have e := toFun_mul_toFun_inv_eq_one hw hu'.2.1
  have h2 : w.v f⁻¹ ≤ 1 := hu'.2.2
  nlinarith [w.nonneg f, w.nonneg f⁻¹]

theorem hasCenter_unique {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {w : SeminormPoint vk K} (hw : w.R = ⊤) {R₁ R₂ : Subalgebra vk.integer K}
    (h1 : R₁ ∈ W) (h2 : R₂ ∈ W) (c1 : w.HasCenter R₁) (c2 : w.HasCenter R₂) : R₁ = R₂ :=
  hW.2 R₁ h1 R₂ h2 (pointValuationSubalgebra w hw) (mem_or_inv_mem_pointValuationSubalgebra hw) (pointValuationSubalgebra_dominates hw c1) (pointValuationSubalgebra_dominates hw c2)

theorem hasCenter_of_dominates {w : SeminormPoint vk K} {R R₀ : Subalgebra vk.integer K} (h : w.HasCenter R) (hd : Dominates R R₀) : w.HasCenter R₀ := by
  refine ⟨hd.1.trans h.1, fun f hf => ⟨(h.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(h.2 f (hd.1 hf)).2]
  constructor
  · intro hu hu0; exact hu (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mono hd.1 hu0)
  · intro hu; exact (hd.2 ⟨hf, hu⟩).2

theorem exists_isAffineChart_of_mem {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R : Subalgebra vk.integer K} (hR : R ∈ W) :
    ∃ A : Subalgebra vk.integer K, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA, fun R' hR' => Set.mem_biUnion hA hR'⟩

theorem top_mem_of_isSeparatedVariety {W : ModelSpace vk K} (hW : IsSeparatedVariety W) : (⊤ : Subalgebra vk.integer K) ∈ W := by
  obtain ⟨⟨s, -, ⟨A, hA⟩, hs, rfl⟩, -⟩ := hW
  exact Set.mem_biUnion hA (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.top_mem_spec (hs A hA).2.1)

theorem exists_finite_span_eq_of_isCoherentIdealSheaf {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) {R : Subalgebra vk.integer K} (hR : R ∈ W) :
    ∃ S : Set K, S.Finite ∧ S ⊆ R ∧ (∃ f ∈ S, f ≠ 0) ∧ J R = span R S := by
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isAffineChart_of_mem hW hR
  obtain ⟨S, hSf, hSA, hS0, hJS⟩ := hJ A hA hAW
  exact ⟨S, hSf, hSA.trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRA), hS0, hJS R hRA⟩

theorem one_mem_span_of_inv_mem {R : Subalgebra vk.integer K} {T : Set K} {f : K} (hf : f ∈ span R T) (h0 : f ≠ 0)
    (hi : f⁻¹ ∈ R) : (1 : K) ∈ span R T := by
  have := Submodule.smul_mem (Submodule.span R T) (⟨f⁻¹, hi⟩ : R) hf
  rw [Subalgebra.smul_def, smul_eq_mul, show ((⟨f⁻¹, hi⟩ : R) : K) = f⁻¹ from rfl, inv_mul_cancel₀ h0] at this
  exact this

theorem isLocalRing_toSubring_of_isLocalSubalgebra {R : Subalgebra vk.integer K} (hloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R) : IsLocalRing R.toSubring :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases hloc a a.2 with h | h
    · exact Or.inl (isUnit_of_inv_mem a.2 h.2.1 h.2.2)
    · exact Or.inr (isUnit_of_inv_mem (x := 1 - (a : K)) (sub_mem (one_mem _) a.2) h.2.1 h.2.2)

theorem exists_valuationSubalgebra_dominates {R : Subalgebra vk.integer K} (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R) :
    ∃ O : Subalgebra vk.integer K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Dominates O R := by
  have := isLocalRing_toSubring_of_isLocalSubalgebra hR
  obtain ⟨B, hle, hloc⟩ := (LocalSubring.mk R.toSubring).exists_le_valuationSubring
  let O : Subalgebra vk.integer K := { B.toSubring with algebraMap_mem' := fun c => hle (R.algebraMap_mem c) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, ⟨fun x hx => hle hx, fun f ⟨hf, hu⟩ => ⟨hle hf, fun hu' => hu ?_⟩⟩⟩
  have h1 : IsUnit (Subring.inclusion hle ⟨f, hf⟩) := isUnit_of_inv_mem (S := B.toSubring) (hle hf) hu'.2.1 hu'.2.2
  have h2 := isUnit_of_map_unit (Subring.inclusion hle) _ h1
  exact ⟨hf, (ne_zero_and_inv_mem_of_isUnit _ h2).1, (ne_zero_and_inv_mem_of_isUnit _ h2).2⟩

theorem isLocalSubalgebra_of_mem {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R : Subalgebra vk.integer K} (hR : R ∈ W) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R :=
  let ⟨_, _, hRA, _⟩ := exists_isAffineChart_of_mem hW hR
  (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hRA).1

theorem eq_of_dominates_of_dominates {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R R₁ R₂ : Subalgebra vk.integer K} (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R) (h1 : R₁ ∈ W)
    (h2 : R₂ ∈ W) (d1 : Dominates R R₁) (d2 : Dominates R R₂) : R₁ = R₂ :=
  let ⟨O, hO, hd⟩ := exists_valuationSubalgebra_dominates hR
  hW.2 R₁ h1 R₂ h2 O hO (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_trans hd d1) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_trans hd d2)

theorem pullback_eq_span_of_dominates {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J : IdealSheaf vk K} {R R₀ : Subalgebra vk.integer K} (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R)
    (hR₀ : R₀ ∈ X) (hd : Dominates R R₀) : pullback X J R = span R (J R₀) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R', hR', hd', hf⟩
    rwa [eq_of_dominates_of_dominates hX hR hR' hR₀ hd' hd] at hf
  · intro hf
    exact ⟨R₀, hR₀, hd, hf⟩

theorem span_apply_eq_of_isCoherentIdealSheaf {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) {R : Subalgebra vk.integer K}
    (hR : R ∈ W) : span R (J R) = J R := by
  obtain ⟨S, -, -, -, hS⟩ := exists_finite_span_eq_of_isCoherentIdealSheaf hW hJ hR
  rw [hS]
  exact congrArg (fun N : Submodule R K => (N : Set K)) (Submodule.span_eq _)

theorem pullback_eq_of_mem {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf X J) {R : Subalgebra vk.integer K}
    (hR : R ∈ X) : pullback X J R = J R := by
  rw [pullback_eq_span_of_dominates hX (isLocalSubalgebra_of_mem hX hR) hR (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_refl R), span_apply_eq_of_isCoherentIdealSheaf hX hJ hR]

theorem span_subset_of_subset {R : Subalgebra vk.integer K} {S : Set K} (hS : S ⊆ R) : span R S ⊆ R := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hx

theorem apply_subset_of_isCoherentIdealSheaf {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) {R : Subalgebra vk.integer K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨S, -, hSR, -, hS⟩ := exists_finite_span_eq_of_isCoherentIdealSheaf hW hJ hR
  rw [hS]; exact span_subset_of_subset hSR

theorem one_mem_of_one_mem_pullback {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf X J) {R R₀ : Subalgebra vk.integer K}
    (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R) (hR₀ : R₀ ∈ X) (hd : Dominates R R₀) (h : (1 : K) ∈ pullback X J R) : (1 : K) ∈ J R₀ := by
  rw [pullback_eq_span_of_dominates hX hR hR₀ hd] at h
  by_contra h1
  have hsub : J R₀ ⊆ nonunitsIn R := fun f hf => hd.2 ⟨apply_subset_of_isCoherentIdealSheaf hX hJ hR₀ hf, fun hu => h1 (by
    rw [← span_apply_eq_of_isCoherentIdealSheaf hX hJ hR₀]
    exact one_mem_span_of_inv_mem (Submodule.subset_span hf) hu.2.1 hu.2.2)⟩
  have h2 : (1 : K) ∈ span R (nonunitsIn R) := Submodule.span_mono hsub h
  rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.span_nonunitsIn hR] at h2
  exact h2.2 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isUnitIn_one R)

theorem one_mem_span_of_one_mem_radical {R : Subalgebra vk.integer K} {I : Set K} (h : (1 : K) ∈ radical R I) : (1 : K) ∈ span R I := by
  obtain ⟨-, n, hn⟩ := h
  rwa [one_pow] at hn

theorem span_span_of_le {R R₀ : Subalgebra vk.integer K} (h : R₀ ≤ R) (S : Set K) : span R (span R₀ S) = span R S := by
  apply Set.Subset.antisymm
  · intro f hf
    change f ∈ Submodule.span R _ at hf
    refine Submodule.span_le.2 ?_ hf
    intro x hx
    change x ∈ Submodule.span R₀ S at hx
    change x ∈ Submodule.span R S
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx => exact Submodule.smul_mem _ (⟨r, h r.2⟩ : R) hx
  · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem pullback_eq_span_of_forall_eq_span {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J : IdealSheaf vk K} {S : Set K} (hJ : ∀ R ∈ X, J R = span R S)
    {R R₀ : Subalgebra vk.integer K} (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R) (hR₀ : R₀ ∈ X) (hd : Dominates R R₀) : pullback X J R = span R S := by
  rw [pullback_eq_span_of_dominates hX hR hR₀ hd, hJ R₀ hR₀, span_span_of_le hd.1]

end Desingularization.SemistableReduction.SemistableCharts.ValuationCenter
