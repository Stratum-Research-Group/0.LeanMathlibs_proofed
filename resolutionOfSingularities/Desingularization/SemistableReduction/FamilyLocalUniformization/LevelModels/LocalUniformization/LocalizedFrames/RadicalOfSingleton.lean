import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.LocalizedFrames.VerticalHorizontalCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.LogBlowupPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

section
variable {R : Subalgebra vk.integer K}

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_iff {f x : K} : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {x} ↔ f ∈ R ∧ ∃ n : ℕ, ∃ r ∈ R, f ^ n = r * x := by
  constructor
  · rintro ⟨hf, n, hn⟩
    obtain ⟨r, hr, e⟩ := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_span_singleton (R := R)).1 hn
    exact ⟨hf, n, r, hr, e⟩
  · rintro ⟨hf, n, r, hr, e⟩
    exact ⟨hf, n, (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_span_singleton (R := R)).2 ⟨r, hr, e⟩⟩

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_of_eq_mul {f x z x' : K} (h : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {x}) (hz : z ∈ R) (hx : x = z * x') : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {x'} := by
  obtain ⟨hf, n, r, hr, e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_iff.1 h
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_iff.2 ⟨hf, n, r * z, R.mul_mem hr hz, ?_⟩
  rw [e, hx]
  ring

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_of_le {R' : Subalgebra vk.integer K} (hRR' : R ≤ R') {f x : K} (h : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {x}) : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R' {x} := by
  obtain ⟨hf, n, r, hr, e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_iff.1 h
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_iff.2 ⟨hRR' hf, n, r, hRR' hr, e⟩

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_trans {f x z : K} (h : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {x}) (h' : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {z}) : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {z} := by
  obtain ⟨hf, n, r, hr, e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_iff.1 h
  obtain ⟨-, n', r', hr', e'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_iff.1 h'
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_iff.2 ⟨hf, n * n', r ^ n' * r', R.mul_mem (R.pow_mem hr n') hr', ?_⟩
  rw [pow_mul, e, mul_pow, e']
  ring

end

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.isLocalizationOf_of_le {A B R : Subalgebra vk.integer K} (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf A R) (h1 : A ≤ B) (h2 : B ≤ R) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf B R := by
  refine ⟨h2, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, u, e⟩ := h.2 x hx
  exact ⟨a, h1 ha, b, h1 hb, u, e⟩

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_of_pow_mem_of_isNormal {R : Subalgebra vk.integer K} (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal R) {x : K} {n : ℕ} (hn : 0 < n) (h : x ^ n ∈ R) :
    x ∈ R := by
  apply hN
  refine ⟨Polynomial.X ^ n - Polynomial.C ⟨x ^ n, h⟩, Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩
  simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
