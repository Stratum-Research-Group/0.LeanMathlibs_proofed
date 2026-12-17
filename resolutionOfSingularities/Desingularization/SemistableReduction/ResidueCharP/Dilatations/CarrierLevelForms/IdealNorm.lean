import Desingularization.SemistableReduction.ResidueCharP.Dilatations.NormalizedBlowupLevelModel
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PresentationPreservation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PointValuationSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocallyGeneratedIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MapsCoeffsIntoSpan
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

def AttainedMaximum.IsAttainedMax (L : FunctionFieldForm g K) (z : SeminormPoint g.vE K) (X : Set L.FormField) (a : ℝ) : Prop :=
  (∀ f ∈ X, z.v (L.incl f) ≤ a) ∧ ∃ f ∈ X, z.v (L.incl f) = a

open Desingularization.SemistableReduction.LevelIdeals.AttainedMaximum

theorem isAttainedMax_unique {L : FunctionFieldForm g K} {z : SeminormPoint g.vE K} {X : Set L.FormField} {a b : ℝ} (ha : IsAttainedMax L z X a) (hb : IsAttainedMax L z X b) : a = b := by
  obtain ⟨f, hf, rfl⟩ := ha.2
  obtain ⟨f', hf', rfl⟩ := hb.2
  exact le_antisymm (hb.1 f hf) (ha.1 f' hf')

theorem isAttainedMax_span {L : FunctionFieldForm g K} {z : SeminormPoint g.vE K} {S : Subalgebra L.valuation.integer L.FormField}
    (hS : ∀ x ∈ S, L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1) {X : Set L.FormField} (hX : X ⊆ S) {a : ℝ} (h : IsAttainedMax L z X a) :
    IsAttainedMax L z (span S X) a := by
  refine ⟨fun f hf => ?_, h.2.imp fun f hf => ⟨Submodule.subset_span hf.1, hf.2⟩⟩
  have ha0 : 0 ≤ a := by obtain ⟨f, -, rfl⟩ := h.2; exact z.nonneg _
  have hspan : ∀ x ∈ Submodule.span S X, x ∈ S ∧ z.v (L.incl x) ≤ a := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨hX hx, h.1 x hx⟩
    | zero => exact ⟨Subalgebra.zero_mem _, by
        rw [map_zero, (z.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)]; exact ha0⟩
    | add x y _ _ hx hy =>
      refine ⟨Subalgebra.add_mem _ hx.1 hy.1, ?_⟩
      rw [map_add]
      exact le_trans (z.add _ (hS x hx.1).1 _ (hS y hy.1).1) (max_le hx.2 hy.2)
    | smul c x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨Subalgebra.mul_mem _ c.2 hx.1, ?_⟩
      rw [map_mul, z.mul _ (hS c c.2).1 _ (hS x hx.1).1]
      calc z.v (L.incl c) * z.v (L.incl x) ≤ 1 * a := mul_le_mul (hS c c.2).2 hx.2 (z.nonneg _) zero_le_one
        _ = a := one_mul _
  exact (hspan f hf).2

theorem isAttainedMax_mul {L : FunctionFieldForm g K} {z : SeminormPoint g.vE K} {S : Subalgebra L.valuation.integer L.FormField}
    (hS : ∀ x ∈ S, L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1) {X Y : Set L.FormField} (hX : X ⊆ S) (hY : Y ⊆ S) {a b : ℝ}
    (ha : IsAttainedMax L z X a) (hb : IsAttainedMax L z Y b) : IsAttainedMax L z {f | ∃ x ∈ X, ∃ y ∈ Y, f = x * y} (a * b) := by
  refine ⟨?_, ?_⟩
  · rintro f ⟨x, hx, y, hy, rfl⟩
    rw [map_mul, z.mul _ (hS x (hX hx)).1 _ (hS y (hY hy)).1]
    exact mul_le_mul (ha.1 x hx) (hb.1 y hy) (z.nonneg _) (le_trans (z.nonneg _) (ha.1 x hx))
  · obtain ⟨x, hx, hxa⟩ := ha.2
    obtain ⟨y, hy, hyb⟩ := hb.2
    refine ⟨x * y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [map_mul, z.mul _ (hS x (hX hx)).1 _ (hS y (hY hy)).1, hxa, hyb]

theorem isAttainedMax_span_pow {L : FunctionFieldForm g K} {z : SeminormPoint g.vE K} {S : Subalgebra L.valuation.integer L.FormField}
    (hS : ∀ x ∈ S, L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1) {X : Set L.FormField} (hX : X ⊆ S) {a : ℝ} (ha : IsAttainedMax L z X a) :
    ∀ n : ℕ, (((Submodule.span S X) ^ n : Submodule S L.FormField) : Set L.FormField) ⊆ S ∧
      IsAttainedMax L z (((Submodule.span S X) ^ n : Submodule S L.FormField) : Set L.FormField) (a ^ n)
  | 0 => by
    rw [pow_zero, pow_zero]
    refine ⟨fun f hf => ?_, fun f hf => ?_, ⟨1, Submodule.mem_one.2 ⟨1, map_one _⟩, by rw [map_one, z.one]⟩⟩
    · obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hf; exact y.2
    · obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hf; exact (hS y y.2).2
  | n + 1 => by
    obtain ⟨h1, h2⟩ := isAttainedMax_span_pow hS hX ha n
    rw [Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StrictlyStableIdealProperties.span_pow_succ_eq, pow_succ]
    have hm := isAttainedMax_mul hS h1 hX h2 ha
    have hsub : {f | ∃ x ∈ (((Submodule.span S X) ^ n : Submodule S L.FormField) : Set L.FormField), ∃ y ∈ X, f = x * y} ⊆ S := by
      rintro f ⟨x, hx, y, hy, rfl⟩; exact S.mul_mem (h1 hx) (hX hy)
    exact ⟨LevelIdeal.span_subset_of_subset hsub, isAttainedMax_span hS hsub hm⟩

theorem toFun_le_of_mem_extendIdeal {L : FunctionFieldForm g K} {z : SeminormPoint g.vE K} {R : Subalgebra g.vE.integer K} (hc : z.HasCenter R)
    {T : Set L.FormField} (hT : ∀ y ∈ T, L.incl y ∈ R) {a : ℝ} (h : IsAttainedMax L z T a) : ∀ f ∈ L.extendIdeal R T, z.v f ≤ a := by
  have ha0 : 0 ≤ a := by obtain ⟨f, -, rfl⟩ := h.2; exact z.nonneg _
  have hspan : ∀ x ∈ Submodule.span R (L.incl '' T), x ∈ R ∧ z.v x ≤ a := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact ⟨hT y hy, h.1 y hy⟩
    | zero => exact ⟨Subalgebra.zero_mem _, by
        rw [(z.supp 0 (hc.1 (Subalgebra.zero_mem _))).2 (fun h => h.2.1 rfl)]; exact ha0⟩
    | add x y _ _ hx hy =>
      exact ⟨Subalgebra.add_mem _ hx.1 hy.1, le_trans (z.add _ (hc.1 hx.1) _ (hc.1 hy.1)) (max_le hx.2 hy.2)⟩
    | smul c x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨Subalgebra.mul_mem _ c.2 hx.1, ?_⟩
      rw [z.mul _ (hc.1 c.2) _ (hc.1 hx.1)]
      calc z.v c * z.v x ≤ 1 * a := mul_le_mul (hc.2 c c.2).1 hx.2 (z.nonneg _) zero_le_one
        _ = a := one_mul _
  exact fun f hf => (hspan f hf).2

theorem idealNorm_eq_of_isAttainedMax {L : FunctionFieldForm g K} {X : ModelSpace g.vE K} {J : IdealSheaf g.vE K} {z : SeminormPoint g.vE K}
    {R : Subalgebra g.vE.integer K} (hR : R ∈ X) (hc : z.HasCenter R) (hu : ∀ R' ∈ X, z.HasCenter R' → R' = R)
    {T : Set L.FormField} (hT : ∀ y ∈ T, L.incl y ∈ R) (hJ : J R = L.extendIdeal R T) {a : ℝ} (h : IsAttainedMax L z T a) :
    idealNorm X J z = a := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨y, hy, hya⟩ := h.2
    exact ⟨R, hR, hc, L.incl y, by rw [hJ]; exact Submodule.subset_span ⟨y, hy, rfl⟩, hya.symm⟩
  · rintro _ ⟨R', hR', hc', f, hf, rfl⟩
    obtain rfl := hu R' hR' hc'
    rw [hJ] at hf
    exact toFun_le_of_mem_extendIdeal hc hT h f hf

theorem idealNormAt_eq_of_isAttainedMax {L : FunctionFieldForm g K} {z : SeminormPoint g.vE K} {𝔍 : IdealSheaf L.valuation L.FormField} {S : Subalgebra L.valuation.integer L.FormField} {a : ℝ}
    (h : IsAttainedMax L z (𝔍 S) a) : idealNormAt L 𝔍 S z = a := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨y, hy, hya⟩ := h.2
    exact ⟨y, hy, hya⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact h.1 f hf

theorem exists_isAttainedMax_span_of_finite {L : FunctionFieldForm g K} {z : SeminormPoint g.vE K} {S : Subalgebra L.valuation.integer L.FormField}
    (hS : ∀ x ∈ S, L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1) {I : Set L.FormField} {T : Set L.FormField} (hTf : T.Finite) (hTn : T.Nonempty)
    (hTS : T ⊆ S) (hI : I = span S T) : ∃ a, IsAttainedMax L z I a := by
  obtain ⟨f₁, hf₁, hmax⟩ := Set.exists_max_image T (fun f => z.v (L.incl f)) hTf hTn
  refine ⟨z.v (L.incl f₁), ?_⟩
  rw [hI]
  exact isAttainedMax_span hS hTS ⟨hmax, f₁, hf₁, rfl⟩

end Desingularization.SemistableReduction.LevelIdeals
