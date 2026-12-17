import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HorizontalPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem algebraMap_integer_eq {L : Type u} [Field L] [Algebra k L] (c : vk.integer) : algebraMap vk.integer L c = algebraMap k L (c : k) :=
  IsScalarTower.algebraMap_apply vk.integer k L c

theorem algebraMap_mem_of_isResidueMap {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) (c : k) : algebraMap k K c ∈ ξ := by
  rcases le_total (vk c) 1 with h | h
  · have := ξ.algebraMap_mem (⟨c, h⟩ : vk.integer)
    rw [algebraMap_integer_eq] at this
    exact this
  · have hc : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact absurd h (not_le.2 zero_lt_one)
    have h' : vk c⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h
    have hu := isHorizontal_of_isResidueMap ξ ρ hρ ⟨c⁻¹, h'⟩ (fun h0 => inv_ne_zero hc (congrArg Subtype.val h0))
    have h2 := hu.2.2
    rw [algebraMap_integer_eq] at h2
    have e : (algebraMap k K ((⟨c⁻¹, h'⟩ : vk.integer) : k))⁻¹ = algebraMap k K c := by
      show (algebraMap k K c⁻¹)⁻¹ = _
      rw [map_inv₀, inv_inv]
    rwa [e] at h2

theorem apply_algebraMap_of_isResidueMap {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) (c : k) :
    ρ ⟨algebraMap k K c, algebraMap_mem_of_isResidueMap hρ c⟩ = algebraMap k K' c := by
  have key : ∀ d : vk.integer, ρ ⟨algebraMap k K (d : k), algebraMap_mem_of_isResidueMap hρ d⟩ = algebraMap k K' (d : k) := by
    intro d
    have e : (⟨algebraMap k K (d : k), algebraMap_mem_of_isResidueMap hρ d⟩ : ξ) = algebraMap vk.integer ξ d :=
      Subtype.ext (algebraMap_integer_eq d).symm
    rw [e, AlgHom.commutes]
    exact algebraMap_integer_eq d
  rcases le_total (vk c) 1 with h | h
  · exact key ⟨c, h⟩
  · have hc : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact absurd h (not_le.2 zero_lt_one)
    have h' : vk c⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h
    have h1 : ρ ⟨algebraMap k K c⁻¹, algebraMap_mem_of_isResidueMap hρ _⟩ = algebraMap k K' c⁻¹ := key ⟨c⁻¹, h'⟩
    have h2 : (⟨algebraMap k K c, algebraMap_mem_of_isResidueMap hρ c⟩ : ξ) * ⟨algebraMap k K c⁻¹, algebraMap_mem_of_isResidueMap hρ _⟩ = 1 := by
      apply Subtype.ext
      show algebraMap k K c * algebraMap k K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    have h3 : ρ ⟨algebraMap k K c, algebraMap_mem_of_isResidueMap hρ c⟩ * ρ ⟨algebraMap k K c⁻¹, algebraMap_mem_of_isResidueMap hρ _⟩ = 1 := by
      rw [← map_mul, h2, map_one]
    rw [h1, map_inv₀] at h3
    exact (mul_inv_eq_one₀ ((map_ne_zero (algebraMap k K')).2 hc)).1 h3

def imageGradingPiece {j : ℕ} (G : TorusGrading vk K j) (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') (l : Fin j → ℤ) : Submodule k K' :=
  Submodule.span k {x | ∃ f : ξ, (f : K) ∈ G.pc l ∧ ρ f = x}

theorem mem_imageGradingPiece_iff {j : ℕ} {G : TorusGrading vk K j} {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ)
    {l : Fin j → ℤ} {x : K'} :
    x ∈ imageGradingPiece G ξ ρ l ↔ ∃ f : ξ, (f : K) ∈ G.pc l ∧ ρ f = x := by
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun x _ => ∃ f : ξ, (f : K) ∈ G.pc l ∧ ρ f = x) ?_ ?_ ?_ ?_ hx
    · intro x hx
      exact hx
    · exact ⟨0, (G.pc l).zero_mem, map_zero ρ⟩
    · rintro x y _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
      exact ⟨f + g, (G.pc l).add_mem hf hg, map_add ρ f g⟩
    · rintro c x _ ⟨f, hf, rfl⟩
      refine ⟨⟨algebraMap k K c, algebraMap_mem_of_isResidueMap hρ c⟩ * f, ?_, ?_⟩
      · have := (G.pc l).smul_mem c hf
        rw [Algebra.smul_def] at this
        exact this
      · rw [map_mul, apply_algebraMap_of_isResidueMap hρ, Algebra.smul_def]
  · intro h
    exact Submodule.subset_span h

theorem isUnitIn_of_ne_zero {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) {f : ξ} (h : ρ f ≠ 0) :
    IsUnitIn ξ (f : K) := by
  by_contra hc
  exact h ((hρ.2 f).2 hc)

theorem ne_zero_of_isUnitIn {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) {f : ξ} (h : IsUnitIn ξ (f : K)) :
    ρ f ≠ 0 := fun h0 => (hρ.2 f).1 h0 h

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem inv_mem_imageGradingPiece {j : ℕ} {G : TorusGrading vk K j} {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ)
    (l : Fin j → ℤ) (x : K') (hx : x ∈ imageGradingPiece G ξ ρ l) : x⁻¹ ∈ imageGradingPiece G ξ ρ (-l) := by
  rcases (mem_imageGradingPiece_iff hρ).1 hx with ⟨f, hf, rfl⟩
  by_cases h0 : ρ f = 0
  · rw [h0, inv_zero]
    exact Submodule.zero_mem _
  have hu := isUnitIn_of_ne_zero hρ h0
  refine (mem_imageGradingPiece_iff hρ).2 ⟨⟨(f : K)⁻¹, hu.2.2⟩, G.inv l _ hf, ?_⟩
  have h1 : (⟨(f : K)⁻¹, hu.2.2⟩ : ξ) * f = 1 := by
    apply Subtype.ext
    simp [inv_mul_cancel₀ hu.2.1]
  have h2 : ρ ⟨(f : K)⁻¹, hu.2.2⟩ * ρ f = 1 := by rw [← map_mul, h1, map_one]
  exact eq_inv_of_mul_eq_one_left h2

theorem mul_mem_imageGradingPiece {j : ℕ} {G : TorusGrading vk K j} {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ)
    (l l' : Fin j → ℤ) (x y : K')
    (hx : x ∈ imageGradingPiece G ξ ρ l) (hy : y ∈ imageGradingPiece G ξ ρ l') : x * y ∈ imageGradingPiece G ξ ρ (l + l') := by
  rcases (mem_imageGradingPiece_iff hρ).1 hx with ⟨f, hf, rfl⟩
  rcases (mem_imageGradingPiece_iff hρ).1 hy with ⟨g, hg, rfl⟩
  exact (mem_imageGradingPiece_iff hρ).2 ⟨f * g, by simpa using G.mul l l' _ _ hf hg, by simp⟩

def imageGrading {j : ℕ} (G : TorusGrading vk K j) (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') (hρ : IsResidueMap ξ ρ)
    (hind : iSupIndep (imageGradingPiece G ξ ρ))
    (hfr : ∀ x : K', ∃ a ∈ ⨆ l, imageGradingPiece G ξ ρ l, ∃ b ∈ ⨆ l, imageGradingPiece G ξ ρ l, b ≠ 0 ∧ x = a / b) : TorusGrading vk K' j where
  pc := imageGradingPiece G ξ ρ
  one := (mem_imageGradingPiece_iff hρ).2 ⟨1, G.one, by simp⟩
  mul := mul_mem_imageGradingPiece hρ
  inv := inv_mem_imageGradingPiece hρ
  indep := hind
  frac := hfr

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame
