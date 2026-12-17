import Desingularization.SemistableReduction.SncBlowups.FractionIntermediateField
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsGaussExtensionLift
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def closedUnitBall (w : Desingularization.LogRegularModels.SeminormPoint k K') (hw : w.R = ⊤) : Subalgebra k K' where
  carrier := {y | w.v y ≤ 1}
  mul_mem' {a b} ha hb := by
    show w.v (a * b) ≤ 1
    rw [map_mul w hw]
    exact mul_le_one₀ ha (w.nonneg b) hb
  add_mem' {a b} ha hb := (map_add_le_max w hw a b).trans (max_le ha hb)
  algebraMap_mem' c := w.triv c

theorem exists_eq_add_mul_of_mem_adjoin (i : K →ₐ[k] K') (R₀ : Subalgebra k K) (u' : K') :
    ∀ y ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range ![u']),
      ∃ f₀ ∈ R₀, ∃ g ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range ![u']), y = i f₀ + u' * g := by
  set S := Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range ![u'])
  have hu : u' ∈ S := Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩)
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨f, hf, 0, S.zero_mem, by simp⟩
    · rw [Fin.fin_one_eq_zero a]
      exact ⟨0, R₀.zero_mem, 1, S.one_mem, by simp⟩
  | algebraMap r =>
    exact ⟨algebraMap k K r, R₀.algebraMap_mem r, 0, S.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, g, hg, rfl⟩ := hx
    obtain ⟨b, hb, h, hh, rfl⟩ := hy
    exact ⟨a + b, R₀.add_mem ha hb, g + h, S.add_mem hg hh, by rw [map_add]; ring⟩
  | mul x y hx' hy' hx hy =>
    obtain ⟨a, ha, g, hg, rfl⟩ := hx
    obtain ⟨b, hb, h, hh, rfl⟩ := hy
    have hia : i a ∈ S := Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
    have hib : i b ∈ S := Algebra.subset_adjoin (Or.inl ⟨b, hb, rfl⟩)
    refine ⟨a * b, R₀.mul_mem ha hb, g * i b + i a * h + u' * g * h, ?_, by rw [_root_.map_mul]; ring⟩
    exact S.add_mem (S.add_mem (S.mul_mem hg hib) (S.mul_mem hia hh)) (S.mul_mem (S.mul_mem hu hg) hh)

theorem hasCenter_of_isRestriction (i : K →ₐ[k] K') (R₀ : Subalgebra k K) (u' : K') (R' : Subalgebra k K')
    (η η₁ : Desingularization.LogRegularModels.SeminormPoint k K) (η' η₁' : Desingularization.LogRegularModels.SeminormPoint k K')
    (hloc : IsLocalizationOf (Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range ![u'])) R')
    (hc : η.HasCenter R₀) (hc₁ : η₁.HasCenter R₀) (htop' : η'.R = ⊤) (htop₁ : η₁'.R = ⊤)
    (hr : IsRestriction i η' η) (hr₁ : IsRestriction i η₁' η₁) (hu : η'.v u' < 1) (hu₁ : η₁'.v u' < 1)
    (hc' : η'.HasCenter R') : η₁'.HasCenter R' := by
  set S := Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range ![u'])
  have hb₁ : ∀ y ∈ S, η₁'.v y ≤ 1 := by
    intro y hy
    have hle : S ≤ closedUnitBall η₁' htop₁ := by
      rw [Algebra.adjoin_le_iff]
      rintro _ (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
      · show η₁'.v (i f) ≤ 1
        rw [← hr₁.2]
        exact (hc₁.2 f hf).1
      · rw [Fin.fin_one_eq_zero a]
        exact hu₁.le
    exact hle hy
  have hb : ∀ y ∈ S, η'.v y ≤ 1 := fun y hy => (hc'.2 y (hloc.1 hy)).1
  have hlt : ∀ y ∈ S, (η₁'.v y < 1 ↔ η'.v y < 1) := by
    intro y hy
    obtain ⟨f₀, hf₀, g, hg, rfl⟩ := exists_eq_add_mul_of_mem_adjoin i R₀ u' y hy
    have h1 : η₁'.v (u' * g) < 1 := by
      rw [map_mul η₁' htop₁]
      calc η₁'.v u' * η₁'.v g ≤ η₁'.v u' * 1 := mul_le_mul_of_nonneg_left (hb₁ g hg) (η₁'.nonneg _)
        _ < 1 := by rw [mul_one]; exact hu₁
    have h2 : η'.v (u' * g) < 1 := by
      rw [map_mul η' htop']
      calc η'.v u' * η'.v g ≤ η'.v u' * 1 := mul_le_mul_of_nonneg_left (hb g hg) (η'.nonneg _)
        _ < 1 := by rw [mul_one]; exact hu
    rw [map_add_lt_one_iff η₁' htop₁ _ _ h1, map_add_lt_one_iff η' htop' _ _ h2, ← hr₁.2, ← hr.2]
    rw [(hc₁.2 f₀ hf₀).2, (hc.2 f₀ hf₀).2]
  refine ⟨by rw [htop₁]; exact le_top, fun f hf => ?_⟩
  obtain ⟨a, ha, b, hbS, hbU, rfl⟩ := hloc.2 f hf
  have hb0 : b ≠ 0 := hbU.2.1
  have hvb : η'.v b = 1 := by
    have h := hc'.2 b hbU.1
    exact le_antisymm h.1 (not_lt.1 fun hlt' => (h.2.1 hlt') hbU)
  have hvb₁ : η₁'.v b = 1 := by
    refine le_antisymm (hb₁ b hbS) (not_lt.1 fun hlt' => ?_)
    have := (hlt b hbS).1 hlt'
    rw [hvb] at this
    exact lt_irrefl _ this
  have e₁ : η₁'.v (a / b) = η₁'.v a := by rw [map_div η₁' htop₁ _ _ hb0, hvb₁, div_one]
  have e : η'.v (a / b) = η'.v a := by rw [map_div η' htop' _ _ hb0, hvb, div_one]
  refine ⟨by rw [e₁]; exact hb₁ a ha, ?_⟩
  rw [e₁, hlt a ha, ← e]
  exact (hc'.2 _ hf).2

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsGaussExtensionLift
