import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.Normalization.NormalizationModelIntegrallyClosed
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.Normalization.FiniteNormalizationGenerators
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K)

theorem isFiniteIntegralClosure_of_normalizationFinite (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) {O' : Type u} [CommRing O'] (κ : k →+* O') (pz : S ⟶ Spec (CommRingCat.of O'))
    [LocallyOfFiniteType pz] (heft : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EssFiniteTypeRingHom κ) (hkc : ∀ c : k, M.baseFunction pz (κ c) = algebraMap k K c) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.IsFiniteIntegralClosure M := by
  intro U hne hU
  letI := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne).toAlgebra
  have hft := pz.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of O'))) hU (show U ≤ pz ⁻¹ᵁ ⊤ from le_top)
  set β : O' →+* Γ(S, U) := (pz.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom with hβ
  have hβft : β.FiniteType := hft.comp (RingHom.FiniteType.of_surjective _ fun y =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of O')).hom.hom y, by simp⟩)
  have hρβ : ∀ y, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne (β y) = M.baseFunction pz y := by
    intro y
    simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField, β, RingHom.comp_apply, Scheme.Hom.appLE, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField.baseFunction]
    erw [TopCat.Presheaf.germ_res_apply]
    rfl
  let A : Subalgebra k K :=
    { (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne).range with algebraMap_mem' := fun c => ⟨β (κ c), by rw [hρβ, hkc]⟩ }
  have hA : ∀ y, y ∈ A ↔ ∃ a, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne a = y := fun y => Iff.rfl
  letI aβ : Algebra O' Γ(S, U) := β.toAlgebra
  obtain ⟨t₁, ht₁⟩ := (show Algebra.FiniteType O' Γ(S, U) from hβft).out
  obtain ⟨t, ht⟩ := heft
  classical
  let A₀ : Subalgebra k K := Algebra.adjoin k
    ((t₁.image (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne) ∪ t.image fun y => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne (β y) : Finset K) : Set K)
  have hfg : A₀.FG := ⟨_, rfl⟩
  have hle : A₀ ≤ A := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨a, rfl⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨_, rfl⟩
  have hcl : ∀ z ∈ Subring.closure (Set.range κ ∪ (t : Set O')), Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne (β z) ∈ A₀ := by
    intro z hz
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c, rfl⟩ | hx
      · rw [hρβ, hkc]; exact A₀.algebraMap_mem c
      · exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
    | zero => rw [map_zero, map_zero]; exact A₀.zero_mem
    | one => rw [map_one, map_one]; exact A₀.one_mem
    | add x y _ _ hx hy => rw [map_add, map_add]; exact A₀.add_mem hx hy
    | neg x _ hx => rw [map_neg, map_neg]; exact A₀.neg_mem hx
    | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact A₀.mul_mem hx hy
  have hone : Desingularization.LogRegularModels.IsUnitIn A (1 : K) := ⟨A.one_mem, one_ne_zero, by rw [inv_one]; exact A.one_mem⟩
  have hloc0 : ∀ a : Γ(S, U), ∃ c ∈ A₀, ∃ b ∈ A₀, Desingularization.LogRegularModels.IsUnitIn A b ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne a * b = c := by
    intro a
    have ha : a ∈ Algebra.adjoin O' (t₁ : Set Γ(S, U)) := ht₁ ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne x, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))),
        1, A₀.one_mem, hone, mul_one _⟩
    | algebraMap y =>
      obtain ⟨a', ha', b', hb', hu, hyb⟩ := ht y
      refine ⟨_, hcl a' ha', _, hcl b' hb', ?_, ?_⟩
      · obtain ⟨u, rfl⟩ := hu
        have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne (β u) * Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne (β ↑u⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
        refine ⟨⟨_, rfl⟩, left_ne_zero_of_mul_eq_one h1, ?_⟩
        rw [← eq_inv_of_mul_eq_one_right h1]
        exact ⟨_, rfl⟩
      · show Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne (β y) * Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne (β b') = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne (β a')
        rw [← map_mul, ← map_mul, hyb]
    | add x y _ _ hx hy =>
      obtain ⟨c1, hc1, b1, hb1, hu1, h1⟩ := hx
      obtain ⟨c2, hc2, b2, hb2, hu2, h2⟩ := hy
      refine ⟨c1 * b2 + c2 * b1, A₀.add_mem (A₀.mul_mem hc1 hb2) (A₀.mul_mem hc2 hb1), b1 * b2, A₀.mul_mem hb1 hb2,
        Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hu1 hu2, ?_⟩
      rw [map_add, ← h1, ← h2]; ring
    | mul x y _ _ hx hy =>
      obtain ⟨c1, hc1, b1, hb1, hu1, h1⟩ := hx
      obtain ⟨c2, hc2, b2, hb2, hu2, h2⟩ := hy
      refine ⟨c1 * c2, A₀.mul_mem hc1 hc2, b1 * b2, A₀.mul_mem hb1 hb2, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hu1 hu2, ?_⟩
      rw [map_mul, ← h1, ← h2]; ring
  have hloc : ∀ a ∈ A, ∃ c ∈ A₀, ∃ b ∈ A₀, Desingularization.LogRegularModels.IsUnitIn A b ∧ a * b = c := by
    rintro _ ⟨a, rfl⟩; exact hloc0 a
  have hfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A := fun z => by
    obtain ⟨a, b, hb, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.exists_sectionsToField_div_eq M hne hU z
    exact ⟨_, (hA _).2 ⟨a, rfl⟩, _, (hA _).2 ⟨b, rfl⟩, hb, rfl⟩
  obtain ⟨T, hT, hTeq⟩ := Desingularization.SemistableReduction.SemistableCharts.NormalizationFiniteness.exists_finite_spanIn_eq_normalization_of_fg hNF hle hfg hfrac hloc
  letI : Algebra Γ(S, U) A := ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.sectionsToField M hne).codRestrict A.toSubring fun a => (hA _).2 ⟨a, rfl⟩).toAlgebra
  have : IsScalarTower Γ(S, U) A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hsurj : Function.Surjective (algebraMap Γ(S, U) A) := fun y => by
    obtain ⟨a, ha⟩ := (hA _).1 y.2
    exact ⟨a, Subtype.ext ha⟩
  have : Algebra.IsIntegral Γ(S, U) A := ⟨fun y => by
    obtain ⟨a, rfl⟩ := hsurj y
    exact isIntegral_algebraMap⟩
  have hint : ∀ z : K, IsIntegral Γ(S, U) z ↔ IsIntegral A z :=
    fun z => ⟨IsIntegral.tower_top, isIntegral_trans z⟩
  have hsub : Subalgebra.toSubmodule (integralClosure Γ(S, U) K) = Submodule.span Γ(S, U) T := by
    rw [← Submodule.restrictScalars_span Γ(S, U) A hsurj T]
    ext z
    rw [Subalgebra.mem_toSubmodule, mem_integralClosure_iff, hint, Submodule.restrictScalars_mem,
      ← Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff, ← SetLike.mem_coe, hTeq]
    rfl
  have : Module.Finite Γ(S, U) (Subalgebra.toSubmodule (integralClosure Γ(S, U) K)) :=
    Module.Finite.iff_fg.mpr (hsub ▸ Submodule.fg_span hT)
  exact this

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
universe u

theorem existsFiniteNormalization : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsFiniteNormalization.{u} := by
  intro k _ _ O' _ _ _ κ Z _ pz _ _ _ Ks _ _ M heft hkc
  have : QuasiSeparatedSpace Z := quasiSeparatedSpace_of_quasiSeparated pz
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.exists_finite_normalization_of_isFiniteIntegralClosure Z M (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.isFiniteIntegralClosure_of_normalizationFinite M (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k) κ pz heft hkc)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
