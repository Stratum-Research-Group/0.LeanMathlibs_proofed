import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelIdealCoherenceOnCharts
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FreeParameters
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.CellChartLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.BoundaryStratification

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem stratum_le_of_isGeneratedOn (hT : BoundaryStratification vk) {X : ModelSpace vk K} {π₀ : IdealSheaf vk K} {V : ModelSpace vk K} (hG : IsGoodModel X π₀ V)
    (hup : ∀ S ∈ V, ∀ S' ∈ V, S ≤ S' → monomials (pullback X π₀) S ⊆ monomials (pullback X π₀) S')
    {R η η' : Subalgebra vk.integer K} (hR : R ∈ V) (hη : η ∈ V) (hη' : η' ∈ V) (hRη : R ≤ η) (hRη' : R ≤ η')
    (hs : IsStratum (pullback X π₀) η) (hs' : IsStratum (pullback X π₀) η')
    (hu : ∀ m ∈ monomials (pullback X π₀) R, IsUnitIn η m → IsUnitIn R m) : η ≤ η' := by
  have hA : ∀ ξ ∈ componentsThrough V (pullback X π₀) R, η ≤ ξ := by
    intro ξ hξ
    obtain ⟨⟨m, hm, hmu, hz⟩, -⟩ := hT.gen K X π₀ V hG R hR η hη hRη
    refine (hz ξ hξ).2 ?_
    have hpt : IsPoint ξ := isPoint_of_isPointDefinedOverForm hG.2.2.1 hξ.1
    have hmξ := hup R hR ξ hξ.1 hξ.2.1 hm
    have hUR := hu m hm hmu
    have hUξ : IsUnitIn ξ m := ⟨hξ.2.1 hUR.1, hUR.2.1, hξ.2.1 hUR.2.2⟩
    exact ((hT.ordF K (pullback X π₀) ξ hpt hξ.2.2).1 m hmξ m hmξ).2.2.2.2 hUξ
  obtain ⟨⟨m, hm, -, hz'⟩, -⟩ := hT.gen K X π₀ V hG R hR η' hη' hRη'
  obtain ⟨ρ, hρV, hηρ, hρs, -, hρz⟩ := hT.face K X π₀ V hG η hη m (hup R hR η hη hRη hm)
  have hcomps : componentsThrough V (pullback X π₀) ρ = componentsThrough V (pullback X π₀) η' := by
    ext ξ
    constructor
    · rintro ⟨hξV, hρξ, hξc⟩
      have hξη : ξ ∈ componentsThrough V (pullback X π₀) η := ⟨hξV, le_trans hηρ hρξ, hξc⟩
      have h0 := (hρz ξ hξη).1 hρξ
      have hξR : ξ ∈ componentsThrough V (pullback X π₀) R := ⟨hξV, le_trans hRη (le_trans hηρ hρξ), hξc⟩
      exact ⟨hξV, (hz' ξ hξR).2 h0, hξc⟩
    · rintro ⟨hξV, hη'ξ, hξc⟩
      have hξR : ξ ∈ componentsThrough V (pullback X π₀) R := ⟨hξV, le_trans hRη' hη'ξ, hξc⟩
      have h0 := (hz' ξ hξR).1 hη'ξ
      have hξη : ξ ∈ componentsThrough V (pullback X π₀) η := ⟨hξV, hA ξ hξR, hξc⟩
      exact ⟨hξV, (hρz ξ hξη).2 h0, hξc⟩
  have := hT.uniq K X π₀ V hG R hR ρ hρV η' hη' (le_trans hRη hηρ) hRη' hρs hs' hcomps
  rw [← this]; exact hηρ

theorem span_monomials_mono {S S' : Subalgebra vk.integer K} (h : S ≤ S') {t m : K} (ht : t ∈ S)
    (hm : m ∈ S ∧ m ≠ 0 ∧ span S {t} ⊆ radical S {m}) : m ∈ S' ∧ m ≠ 0 ∧ span S' {t} ⊆ radical S' {m} := by
  obtain ⟨hmS, hm0, hrad⟩ := hm
  obtain ⟨-, n, hn⟩ := hrad (Submodule.subset_span rfl : t ∈ span S {t})
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  refine ⟨h hmS, hm0, fun x hx => ?_⟩
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine ⟨by rw [Subalgebra.smul_def, smul_eq_mul]; exact S'.mul_mem b.2 (h ht), n, ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨b ^ n * ⟨a, h a.2⟩, ?_⟩
  simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul, SubmonoidClass.coe_pow] at ha ⊢
  rw [mul_pow, mul_assoc, ha]

theorem laurentMonomial_congr {π π' : IdealSheaf vk K} {S : Subalgebra vk.integer K} (h : π S = π' S) : monomials π S = monomials π' S := by
  unfold monomials; rw [h]

theorem isStratum_congr {π π' : IdealSheaf vk K} {S : Subalgebra vk.integer K} (h : π S = π' S) : IsStratum π S ↔ IsStratum π' S := by
  unfold IsStratum HasLogCoordinates; rw [laurentMonomial_congr h, h]

theorem isUnitIn_prod {ι : Type*} (s : Finset ι) (f : ι → K) {S : Subalgebra vk.integer K} (h : ∀ i ∈ s, IsUnitIn S (f i)) :
    IsUnitIn S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul_left (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end

end Desingularization.SemistableReduction.LevelIdeals
