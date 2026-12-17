import Desingularization.WeakFactorization.WallCrossing.LocalizationFacts.NonunitsOfLocalizations
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCrossing
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private theorem bt_isUnitIn_comap_iff (i : K →ₐ[k] L) (R : Subalgebra k L) (x : K) :
    _root_.Desingularization.LogRegularModels.IsUnitIn (R.comap i) x ↔ _root_.Desingularization.LogRegularModels.IsUnitIn R (i x) := by
  simp only [_root_.Desingularization.LogRegularModels.IsUnitIn, Subalgebra.mem_comap, map_inv₀, map_ne_zero]

private theorem bt_isLocal_comap (i : K →ₐ[k] L) (R : Subalgebra k L)
    (h : SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) :
    SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (R.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · exact Or.inl ((bt_isUnitIn_comap_iff i R x).2 h1)
  · refine Or.inr ((bt_isUnitIn_comap_iff i R (1 - x)).2 ?_)
    rwa [map_sub, map_one]

private theorem bt_one_mem_spanIn_of_isUnit {R : Subalgebra k K} {S : Set K} {v : K}
    (hv : _root_.Desingularization.LogRegularModels.IsUnitIn R v) (h : v ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  obtain ⟨-, hv0, hvi⟩ := hv
  have h' : v ∈ Submodule.span (↥R) S := h
  show (1 : K) ∈ Submodule.span (↥R) S
  have hm := Submodule.smul_mem _ (⟨v⁻¹, hvi⟩ : ↥R) h'
  rw [Subalgebra.smul_def] at hm
  simpa [inv_mul_cancel₀ hv0] using hm

private theorem bt_isUnitIn_left_of_mul {R : Subalgebra k K} {a b : K}
    (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b)) (ha : a ∈ R) (hb : b ∈ R) : _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
  obtain ⟨-, hab0, habi⟩ := h
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
  show a ∈ R ∧ a ≠ 0 ∧ a⁻¹ ∈ R
  refine ⟨ha, ha0, ?_⟩
  have e : a⁻¹ = b * (a * b)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_comm b a⁻¹, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
  rw [e]
  exact R.mul_mem hb habi

theorem exists_boundary_unit_of_wall (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I' D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I')
    (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂)
    (hH : ∀ R ∈ Wd.base, (1 : L) ∈ Wd.boundary R → (1 : L) ∈ F.pullbackIdeal Y D₂ R) {R0 : Subalgebra k K} (hR0 : R0 ∈ Wd.space)
    {a : K} (ha : a ∈ wallDivisorIdeal F Wd.charts Wd.boundary R0) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R0 a) :
    ∃ R₁ ∈ Y, _root_.Desingularization.LogRegularModels.Dominates R0 R₁ ∧ ∃ f ∈ D₂ R₁, _root_.Desingularization.LogRegularModels.IsUnitIn R₁ f := by
  have hS := SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  obtain ⟨-, hch, hB, hW, -, -⟩ := Wd.cover
  have hR0' := hR0
  rw [hW] at hR0'
  simp only [Set.mem_iUnion] at hR0'
  obtain ⟨A, hA, hR0A⟩ := hR0'
  obtain ⟨R', hR', hle, hdom⟩ := LocalizationFacts.exists_lying_over F (hch A hA).2.1 hR0A
  have hRb : R' ∈ Wd.base := by
    rw [hB]
    exact Set.mem_biUnion hA hR'
  have ha2 : a ∈ R0 ∧ ∀ A ∈ Wd.charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) →
      ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec A, R0 ≤ F.degreeZero R' →
        F.embedding a ∈ _root_.Desingularization.LogRegularModels.radical R' (Wd.boundary R') := ha
  obtain ⟨-, n, hn⟩ := ha2.2 A hA hR0A R' hR' hle
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have huR' : _root_.Desingularization.LogRegularModels.IsUnitIn (F.degreeZero R') a := by
    show a ∈ F.degreeZero R' ∧ a ≠ 0 ∧ a⁻¹ ∈ F.degreeZero R'
    exact ⟨hle hu1, hu2, hle hu3⟩
  obtain ⟨he1, he2, he3⟩ := (bt_isUnitIn_comap_iff F.embedding R' a).1 huR'
  have hun : _root_.Desingularization.LogRegularModels.IsUnitIn R' (F.embedding a ^ n) := by
    show F.embedding a ^ n ∈ R' ∧ F.embedding a ^ n ≠ 0 ∧ (F.embedding a ^ n)⁻¹ ∈ R'
    refine ⟨pow_mem he1 n, pow_ne_zero n he2, ?_⟩
    rw [← inv_pow]
    exact pow_mem he3 n
  have h1s := bt_one_mem_spanIn_of_isUnit hun hn
  obtain ⟨-, hspan⟩ := LocalizationFacts.ideal_stalk_subset_and_span hS Wd.isVariety_base
    Wd.isIdeal_boundary hRb
  have h1b : (1 : L) ∈ Wd.boundary R' := by
    rw [← hspan]
    exact h1s
  have hp : (1 : L) ∈ Submodule.span (↥R')
      (⇑F.embedding '' _root_.Desingularization.LogRegularModels.pullback Y D₂ (F.degreeZero R')) := hH R' hRb h1b
  let T : Set K := {f | ∃ R ∈ Y, _root_.Desingularization.LogRegularModels.Dominates (F.degreeZero R') R ∧ f ∈ D₂ R}
  have hle2 : Submodule.span (↥R') (⇑F.embedding '' _root_.Desingularization.LogRegularModels.pullback Y D₂ (F.degreeZero R')) ≤
      Submodule.span (↥R') (⇑F.embedding '' T) := by
    rw [Submodule.span_le]
    exact LocalizationFacts.image_span_comap_subset F.embedding (R := R') (T := T)
  have h1' : (1 : L) ∈ _root_.Desingularization.LogRegularModels.spanIn R' (⇑F.embedding '' T) := hle2 hp
  have hsub : ⇑F.embedding '' T ⊆ ↑R' := by
    rintro _ ⟨f, ⟨R, hRY, hdomR, hfR⟩, rfl⟩
    have hfR' := (LocalizationFacts.ideal_stalk_subset_and_span hS hY hD hRY).1 hfR
    exact hdomR.1 hfR'
  have hloc := LocalizationFacts.isLocal_of_mem_variety hS Wd.isVariety_base hRb
  obtain ⟨_, ⟨f, ⟨R₁, hR₁Y, hdom1, hf⟩, rfl⟩, hfu⟩ :=
    LocalizationFacts.exists_isUnit_of_one_mem_span hS hloc hsub h1'
  have hfR₁ := (LocalizationFacts.ideal_stalk_subset_and_span hS hY hD hR₁Y).1 hf
  have hfu0 : _root_.Desingularization.LogRegularModels.IsUnitIn (F.degreeZero R') f := (bt_isUnitIn_comap_iff F.embedding R' f).2 hfu
  have hfu1 := LocalizationFacts.isUnit_of_dominates hdom1 hfR₁ hfu0
  obtain ⟨J, -, -, hsp⟩ := Wd.isModel
  have hR0b := hR0
  rw [hsp] at hR0b
  obtain ⟨R₂, hR₂Y, -, -, -, -, -, -, hdom2⟩ := hR0b
  have hlocd : SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (F.degreeZero R') :=
    bt_isLocal_comap F.embedding R' hloc
  obtain ⟨O, hO, hOd⟩ := hS.val_ex hlocd
  have heq : R₁ = R₂ := hY.2 R₁ hR₁Y R₂ hR₂Y O hO (LocalizationFacts.dominates_trans hOd hdom1)
    (LocalizationFacts.dominates_trans hOd (LocalizationFacts.dominates_trans hdom hdom2))
  subst heq
  exact ⟨R₁, hR₁Y, hdom2, f, hf, hfu1⟩

end

variable (k : Type u) [Field k]

theorem boundary_transform : WeightedBoundaryOffBoundary.{u} k := by
  unfold WeightedBoundaryOffBoundary
  intro K L _ _ _ _ F Y I D₂ Wd N' Dt hY _hI hD hdata hH
  unfold Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem
  intro R hR h1
  have hS := SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  obtain ⟨hvar, -, -, -, -, -, hcohW, hcohP, hradEq, -⟩ := hdata
  have h1r : (1 : K) ∈ _root_.Desingularization.LogRegularModels.radical R (Dt R) := by
    show (1 : K) ∈ R ∧ ∃ n : ℕ, (1 : K) ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R (Dt R)
    exact ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
  rw [hradEq R hR] at h1r
  obtain ⟨-, n, hn⟩ := h1r
  rw [one_pow] at hn
  let T0 : Set K := {f | ∃ R0 ∈ Wd.space, _root_.Desingularization.LogRegularModels.Dominates R R0 ∧
    f ∈ weightedWallDivisorIdeal F Wd.charts Wd.boundary N' R0}
  have hn2 : (1 : K) ∈ Submodule.span (↥R) (↑(Submodule.span (↥R) T0) : Set K) := hn
  rw [Submodule.span_eq] at hn2
  have hn' : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R T0 := hn2
  have hloc := LocalizationFacts.isLocal_of_mem_variety hS hvar hR
  have hsub : T0 ⊆ ↑R := by
    rintro f ⟨R0, hR0, hdomR0, hf⟩
    exact hdomR0.1 ((LocalizationFacts.ideal_stalk_subset_and_span hS Wd.isVariety_space hcohW hR0).1 hf)
  obtain ⟨f, ⟨R0, hR0, hdomR0, hf⟩, hfu⟩ :=
    LocalizationFacts.exists_isUnit_of_one_mem_span hS hloc hsub hn'
  have hfR0 := LocalizationFacts.ideal_stalk_subset_and_span hS Wd.isVariety_space hcohW hR0
  have hfu0 := LocalizationFacts.isUnit_of_dominates hdomR0 (hfR0.1 hf) hfu
  have h1w : (1 : K) ∈ weightedWallDivisorIdeal F Wd.charts Wd.boundary N' R0 := by
    have hm := bt_one_mem_spanIn_of_isUnit hfu0 (Submodule.subset_span hf)
    rwa [hfR0.2] at hm
  have hloc0 := LocalizationFacts.isLocal_of_mem_variety hS Wd.isVariety_space hR0
  have hP := LocalizationFacts.ideal_stalk_subset_and_span hS Wd.isVariety_space hcohP hR0
  let T1 : Set K := {f | ∃ a ∈ wallDivisorIdeal F Wd.charts Wd.boundary R0,
    ∃ b ∈ idealProduct (weightIdeal F Wd.charts) (weightRange N') R0, f = a * b}
  have hsub0 : T1 ⊆ ↑R0 := by
    rintro _ ⟨a, ⟨haR, -⟩, b, hb, rfl⟩
    exact R0.mul_mem haR (hP.1 hb)
  have h1w' : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R0 T1 := h1w
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ :=
    LocalizationFacts.exists_isUnit_of_one_mem_span hS hloc0 hsub0 h1w'
  have haR : a ∈ R0 := ha.1
  have hau := bt_isUnitIn_left_of_mul hab haR (hP.1 hb)
  obtain ⟨R₁, hR₁Y, hdom1, g, hg, hgu⟩ :=
    exists_boundary_unit_of_wall F Y _ D₂ Wd hY hD hH hR0 ha hau
  exact LocalizationFacts.one_mem_pull_of_isUnit hR₁Y
    (LocalizationFacts.dominates_trans hdomR0 hdom1) hg hgu

end Desingularization.WeakFactorization.WallCrossing
