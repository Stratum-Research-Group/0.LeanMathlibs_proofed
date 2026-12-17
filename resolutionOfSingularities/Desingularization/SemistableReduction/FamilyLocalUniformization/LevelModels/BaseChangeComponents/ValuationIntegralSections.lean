import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.SectionsSubalgebraClosure
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionField
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegral
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart Desingularization.SemistableReduction.SchemeModels

section
variable {k : Type u} [Field k] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) {K : Type u} [Field K] [Algebra g.Eb K]

theorem algebraMap_mem_of_valuation_le_one (A : Subalgebra g.vE.integer K) {c : g.Eb} (hc : g.vE c ≤ 1) : algebraMap g.Eb K c ∈ A :=
  A.algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem exists_ne_zero_mul_mem_adjoin_of_mem_closure {S : Set K} {y : K} (hy : y ∈ Subring.closure (S ∪ Set.range (algebraMap g.Eb K))) :
    ∃ d : g.Eb, d ≠ 0 ∧ g.vE d ≤ 1 ∧ algebraMap g.Eb K d * y ∈ Algebra.adjoin g.vE.integer S := by
  have h1 : g.vE (1 : g.Eb) ≤ 1 := (map_one g.vE).le
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, rfl⟩
    · exact ⟨1, one_ne_zero, h1, by rw [map_one, one_mul]; exact Algebra.subset_adjoin hx⟩
    · by_cases hc : g.vE c ≤ 1
      · exact ⟨1, one_ne_zero, h1, by rw [map_one, one_mul]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.algebraMap_mem_of_valuation_le_one g _ hc⟩
      · have hc0 : c ≠ 0 := fun h => hc (by rw [h, map_zero]; exact zero_le_one)
        refine ⟨c⁻¹, inv_ne_zero hc0, ?_, ?_⟩
        · rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_ge hc)
        · rw [← map_mul, inv_mul_cancel₀ hc0, map_one]; exact one_mem _
  | zero => exact ⟨1, one_ne_zero, h1, by rw [mul_zero]; exact zero_mem _⟩
  | one => exact ⟨1, one_ne_zero, h1, by rw [map_one, one_mul]; exact one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd0, hd1, hd⟩ := hx
    obtain ⟨e, he0, he1, he⟩ := hy
    refine ⟨d * e, mul_ne_zero hd0 he0, by rw [map_mul]; exact mul_le_one' hd1 he1, ?_⟩
    have : algebraMap g.Eb K (d * e) * (x + y) = algebraMap g.Eb K e * (algebraMap g.Eb K d * x) + algebraMap g.Eb K d * (algebraMap g.Eb K e * y) := by
      rw [map_mul]; ring
    rw [this]
    exact add_mem (mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.algebraMap_mem_of_valuation_le_one g _ he1) hd) (mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.algebraMap_mem_of_valuation_le_one g _ hd1) he)
  | neg x _ hx =>
    obtain ⟨d, hd0, hd1, hd⟩ := hx
    exact ⟨d, hd0, hd1, by rw [mul_neg]; exact neg_mem hd⟩
  | mul x y _ _ hx hy =>
    obtain ⟨d, hd0, hd1, hd⟩ := hx
    obtain ⟨e, he0, he1, he⟩ := hy
    refine ⟨d * e, mul_ne_zero hd0 he0, by rw [map_mul]; exact mul_le_one' hd1 he1, ?_⟩
    have : algebraMap g.Eb K (d * e) * (x * y) = (algebraMap g.Eb K d * x) * (algebraMap g.Eb K e * y) := by
      rw [map_mul]; ring
    rw [this]
    exact mul_mem hd he

theorem algebraMap_mem_of_isUnitIn_uniformizer {R : Subalgebra g.vE.integer K} (hπ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π)) (c : g.Eb) : algebraMap g.Eb K c ∈ R := by
  by_cases hc0 : c = 0
  · rw [hc0, map_zero]; exact zero_mem _
  have hpos : 0 < g.vE c⁻¹ := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 (inv_ne_zero hc0)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos g.π_lt
  have h1 : g.vE (g.π ^ n * c) ≤ 1 := by
    rw [map_mul, map_pow]
    rw [map_inv₀] at hn
    have hvc : g.vE c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
    calc g.vE g.π ^ n * g.vE c ≤ (g.vE c)⁻¹ * g.vE c := mul_le_mul_left hn.le _
      _ = 1 := inv_mul_cancel₀ hvc
  have h2 : algebraMap g.Eb K c = algebraMap g.Eb K (g.π ^ n * c) * ((algebraMap g.Eb K g.π)⁻¹) ^ n := by
    rw [map_mul, map_pow, inv_pow]
    field_simp [hπ.2.1]
  rw [h2]
  exact mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.algebraMap_mem_of_valuation_le_one g _ h1) (pow_mem hπ.2.2 n)

end

section
variable {k : Type u} [Field k] {O : Type u} [CommRing O] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ρ : O →+* g.Eb) {K : Type u} [Field K] [Algebra g.Eb K]
  {G X₀ : Scheme.{u}} [IsIntegral G] (f : X₀ ⟶ Spec (CommRingCat.of O)) (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G g.Eb K)
  (γ : G ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom ρ)))

theorem sectionToField_appLE_eq_algebraMap (hs : M.s = γ ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ρ))) (U : X₀.Opens)
    (hU : (γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) (genericPoint G) ∈ U) (e0 : U ≤ f ⁻¹ᵁ ⊤) (c : O) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField (γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) M.φ U hU
      ((f.appLE ⊤ U e0).hom ((Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom c)) = algebraMap g.Eb K (ρ c) := by
  set ψ := γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) with hψ
  have e : ψ ≫ f = M.s ≫ Spec.map (CommRingCat.ofHom ρ) := by
    rw [hs, hψ, Category.assoc, Category.assoc, Limits.pullback.condition]
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionToField_eq_sectionsToField_app M ψ U hU, ← Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField_algebraMap M (ψ ⁻¹ᵁ U) hU (ρ c)]
  have key : (Scheme.ΓSpecIso (CommRingCat.of O)).inv ≫ f.appLE ⊤ U e0 ≫ ψ.app U =
      CommRingCat.ofHom ρ ≫ (Scheme.ΓSpecIso (CommRingCat.of g.Eb)).inv ≫ M.s.appLE ⊤ (ψ ⁻¹ᵁ U) (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.le_structureMorphism_preimage_top M _) := by
    have h2 : ∀ (t : G ⟶ Spec (CommRingCat.of O)) (e1 : ψ ⁻¹ᵁ U ≤ t ⁻¹ᵁ ⊤), t = M.s ≫ Spec.map (CommRingCat.ofHom ρ) →
        t.appLE ⊤ (ψ ⁻¹ᵁ U) e1 = (Spec.map (CommRingCat.ofHom ρ)).appTop ≫ M.s.appLE ⊤ (ψ ⁻¹ᵁ U) (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.le_structureMorphism_preimage_top M _) := by
      rintro t e1 rfl
      rw [Scheme.Hom.comp_appLE]; rfl
    rw [ψ.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, h2 _ _ e, ← Category.assoc (CommRingCat.ofHom ρ), Scheme.ΓSpecIso_inv_naturality,
      Category.assoc]
  exact congrArg (fun m : CommRingCat.of O ⟶ Γ(G, ψ ⁻¹ᵁ U) => Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M (ψ ⁻¹ᵁ U) hU (m.hom c)) key

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections
