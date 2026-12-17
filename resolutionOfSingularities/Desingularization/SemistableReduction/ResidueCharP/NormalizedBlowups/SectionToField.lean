import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ComponentModelDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.ChartSections
open Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart Desingularization.SemistableReduction.SemistableCharts.ChartSections
open Desingularization.SemistableReduction.LevelSubrings.NormalizedClosureChart (sectionToField)

section
variable {G X₀ : Scheme.{u}} [IsIntegral G] (ψ : G ⟶ X₀) {K : Type u} [Field K] (φ : G.functionField →+* K)

noncomputable def sectionsRingHom (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) : Γ(X₀, U) →+* K :=
  φ.comp ((ψ.stalkMap (genericPoint G)).hom.comp (X₀.presheaf.germ U (ψ (genericPoint G)) hU).hom)

theorem sectionsRingHom_apply (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) (a : Γ(X₀, U)) : sectionsRingHom ψ φ U hU a = sectionToField ψ φ U hU a := rfl

theorem sectionToField_restrict {U V : X₀.Opens} (h : V ≤ U) (hV : ψ (genericPoint G) ∈ V) (a : Γ(X₀, U)) :
    sectionToField ψ φ V hV ((X₀.presheaf.map (homOfLE h).op).hom a) = sectionToField ψ φ U (h hV) a := by
  simp only [sectionToField]
  rw [← ConcreteCategory.comp_apply (X₀.presheaf.map (homOfLE h).op), TopCat.Presheaf.germ_res]

theorem mem_basicOpen_iff_sectionToField_ne_zero {U : X₀.Opens} (hU : ψ (genericPoint G) ∈ U) (s : Γ(X₀, U)) :
    ψ (genericPoint G) ∈ X₀.basicOpen s ↔ sectionToField ψ φ U hU s ≠ 0 := by
  rw [X₀.mem_basicOpen s _ hU]
  constructor
  · intro h
    have h1 : IsUnit (sectionsRingHom ψ φ U hU s) := by
      have := (h.map (ψ.stalkMap (genericPoint G)).hom).map φ
      exact this
    exact h1.ne_zero
  · intro h
    by_contra hn
    have hloc : IsLocalHom (ψ.stalkMap (genericPoint G)).hom := inferInstance
    have h2 : ¬ IsUnit ((ψ.stalkMap (genericPoint G)).hom ((X₀.presheaf.germ U (ψ (genericPoint G)) hU).hom s)) :=
      fun hu => hn (hloc.map_nonunit _ hu)
    have h3 : (ψ.stalkMap (genericPoint G)).hom ((X₀.presheaf.germ U (ψ (genericPoint G)) hU).hom s) = (0 : G.functionField) := by
      by_contra h0
      exact h2 (IsUnit.mk0 (G₀ := G.functionField) _ h0)
    exact h (by simp only [sectionToField]; rw [h3, map_zero])

theorem exists_sectionToField_basicOpen_mul_pow_eq {U : X₀.Opens} (hA : IsAffineOpen U) (s : Γ(X₀, U)) (hD : ψ (genericPoint G) ∈ X₀.basicOpen s)
    (a : Γ(X₀, X₀.basicOpen s)) :
    ∃ (n : ℕ) (b : Γ(X₀, U)), sectionToField ψ φ _ hD a * sectionToField ψ φ U (X₀.basicOpen_le s hD) s ^ n = sectionToField ψ φ U (X₀.basicOpen_le s hD) b := by
  have hL := hA.isLocalization_basicOpen s
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers s) a
  refine ⟨n, b, ?_⟩
  have h1 : ∀ c : Γ(X₀, U), algebraMap Γ(X₀, U) Γ(X₀, X₀.basicOpen s) c = (X₀.presheaf.map (homOfLE (X₀.basicOpen_le s)).op).hom c := fun _ => rfl
  simp only [h1] at hb
  have h2 := congrArg (sectionsRingHom ψ φ _ hD) hb
  rw [map_mul, sectionsRingHom_apply, sectionsRingHom_apply, sectionsRingHom_apply, sectionToField_restrict, sectionToField_restrict] at h2
  rw [← h2, ← sectionsRingHom_apply ψ φ U _ (s ^ n), map_pow, sectionsRingHom_apply]

end

section
variable {k : Type u} [Field k] (g : RankOneBase k) {G X₀ : Scheme.{u}} [IsIntegral G] (ψ : G ⟶ X₀) {K : Type u} [Field K] [Algebra g.Eb K]
  (φ : G.functionField →+* K)

theorem sectionToField_mem_chart (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) (a : Γ(X₀, U)) : sectionToField ψ φ U hU a ∈ Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ U hU :=
  Algebra.subset_adjoin ⟨a, rfl⟩

theorem chart_le_chart_of_le {U V : X₀.Opens} (h : V ≤ U) (hV : ψ (genericPoint G) ∈ V) : Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ U (h hV) ≤ Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ V hV := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨a, rfl⟩
  rw [← sectionToField_restrict ψ φ h hV a]
  exact sectionToField_mem_chart g ψ φ V hV _

theorem exists_mul_pow_mem_chart_of_mem_chart_basicOpen {U : X₀.Opens} (hA : IsAffineOpen U) (s : Γ(X₀, U)) (hD : ψ (genericPoint G) ∈ X₀.basicOpen s)
    {x : K} (hx : x ∈ Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ _ hD) :
    ∃ n : ℕ, x * sectionToField ψ φ U (X₀.basicOpen_le s hD) s ^ n ∈ Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ U (X₀.basicOpen_le s hD) := by
  set t := sectionToField ψ φ U (X₀.basicOpen_le s hD) s with ht
  have htm : t ∈ Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ U (X₀.basicOpen_le s hD) := sectionToField_mem_chart g ψ φ U _ s
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨n, b, hb⟩ := exists_sectionToField_basicOpen_mul_pow_eq ψ φ hA s hD a
    exact ⟨n, by rw [hb]; exact sectionToField_mem_chart g ψ φ U _ b⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have : (x + y) * t ^ (n + m) = x * t ^ n * t ^ m + y * t ^ m * t ^ n := by ring
    rw [this]
    exact add_mem (mul_mem hn (pow_mem htm m)) (mul_mem hm (pow_mem htm n))
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have : (x * y) * t ^ (n + m) = (x * t ^ n) * (y * t ^ m) := by ring
    rw [this]
    exact mul_mem hn hm

end

end Desingularization.SemistableReduction.NormalizedBlowups.ChartSections
