import Desingularization.SemistableReduction.StableCharts.LaurentMonomialCoefficientNorms
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
namespace ProductChartMemLocalHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def normOneMonomials (Z : LaterGaussExtension Y) : Set Ω := {z | ‖z‖ = 1 ∧ ∃ α β, z = laurentMonomial Z α β}

theorem one_mem_normOneMonomials (Z : LaterGaussExtension Y) : (1 : Ω) ∈ normOneMonomials Z := ⟨norm_one, 0, 0, (laurentMonomial_zero Z).symm⟩

theorem mul_mem_normOneMonomials (Z : LaterGaussExtension Y) {z z' : Ω} (h : z ∈ normOneMonomials Z) (h' : z' ∈ normOneMonomials Z) : z * z' ∈ normOneMonomials Z := by
  obtain ⟨h1, α, β, rfl⟩ := h
  obtain ⟨h1', α', β', rfl⟩ := h'
  exact ⟨by rw [norm_mul, h1, h1', one_mul], α + α', β + β', laurentMonomial_mul Z α α' β β'⟩

theorem exists_monomial_expansion_of_mem_adjoin (Z : LaterGaussExtension Y) (A₂ : Subalgebra k Ω) (Z₁ : Set Ω) (hZ₁ : Z₁ ⊆ normOneMonomials Z) :
    ∀ g ∈ Algebra.adjoin k ((A₂ : Set Ω) ∪ Z₁), ∃ f : Ω →₀ Ω, (∀ z, f z ≠ 0 → z ∈ normOneMonomials Z) ∧ (∀ z, f z ∈ A₂) ∧
      g = f.sum (fun z a => a * z) := by
  classical
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · refine ⟨Finsupp.single 1 x, fun z hz => ?_, fun z => ?_, ?_⟩
      · rw [Finsupp.single_apply] at hz
        split_ifs at hz with h
        · rw [← h]; exact one_mem_normOneMonomials Z
        · exact absurd rfl hz
      · rw [Finsupp.single_apply]; split_ifs
        · exact hx
        · exact zero_mem _
      · rw [Finsupp.sum_single_index (by simp), mul_one]
    · refine ⟨Finsupp.single x 1, fun z hz => ?_, fun z => ?_, ?_⟩
      · rw [Finsupp.single_apply] at hz
        split_ifs at hz with h
        · rw [← h]; exact hZ₁ hx
        · exact absurd rfl hz
      · rw [Finsupp.single_apply]; split_ifs
        · exact one_mem _
        · exact zero_mem _
      · rw [Finsupp.sum_single_index (by simp), one_mul]
  | algebraMap r =>
    refine ⟨Finsupp.single 1 (algebraMap k Ω r), fun z hz => ?_, fun z => ?_, ?_⟩
    · rw [Finsupp.single_apply] at hz
      split_ifs at hz with h
      · rw [← h]; exact one_mem_normOneMonomials Z
      · exact absurd rfl hz
    · rw [Finsupp.single_apply]; split_ifs
      · exact A₂.algebraMap_mem r
      · exact zero_mem _
    · rw [Finsupp.sum_single_index (by simp), mul_one]
  | add x y _ _ hx hy =>
    obtain ⟨f₁, h₁, v₁, rfl⟩ := hx
    obtain ⟨f₂, h₂, v₂, rfl⟩ := hy
    refine ⟨f₁ + f₂, fun z hz => ?_, fun z => add_mem (v₁ z) (v₂ z), ?_⟩
    · rw [Finsupp.add_apply] at hz
      by_cases h : f₁ z = 0
      · rw [h, zero_add] at hz; exact h₂ z hz
      · exact h₁ z h
    · rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  | mul x y _ _ hx hy =>
    obtain ⟨f₁, h₁, v₁, rfl⟩ := hx
    obtain ⟨f₂, h₂, v₂, rfl⟩ := hy
    refine ⟨f₁.sum (fun z a => f₂.sum (fun z' b => Finsupp.single (z * z') (a * b))), fun w hw => ?_, fun w => ?_, ?_⟩
    · rw [Finsupp.sum_apply, Finsupp.sum] at hw
      obtain ⟨z, hz, hz0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      rw [Finsupp.sum_apply, Finsupp.sum] at hz0
      obtain ⟨z', hz', hz0'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz0
      rw [Finsupp.single_apply] at hz0'
      split_ifs at hz0' with he
      · rw [← he]; exact mul_mem_normOneMonomials Z (h₁ z (Finsupp.mem_support_iff.1 hz)) (h₂ z' (Finsupp.mem_support_iff.1 hz'))
      · exact absurd rfl hz0'
    · rw [Finsupp.sum_apply, Finsupp.sum]
      refine Subalgebra.sum_mem _ (fun z _ => ?_)
      rw [Finsupp.sum_apply, Finsupp.sum]
      refine Subalgebra.sum_mem _ (fun z' _ => ?_)
      rw [Finsupp.single_apply]; split_ifs
      · exact mul_mem (v₁ z) (v₂ z')
      · exact zero_mem _
    · rw [Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
      rw [Finsupp.sum_mul]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      dsimp only
      rw [Finsupp.sum_sum_index (h := fun z a => a * z) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
        Finsupp.mul_sum]
      refine Finset.sum_congr rfl (fun z' _ => ?_)
      dsimp only
      rw [Finsupp.sum_single_index (h := fun z a => a * z) (zero_mul _)]; ring

theorem norm_coeff_lt_one_of_norm_sum_lt_one (Z : LaterGaussExtension Y) (A₂ : Subalgebra k Ω) (hA : ∀ x ∈ A₂, x ∈ K) (f : Ω →₀ Ω)
    (hf : ∀ z, f z ≠ 0 → z ∈ normOneMonomials Z) (hv : ∀ z, f z ∈ A₂) (hg : ‖f.sum (fun z a => a * z)‖ < 1) :
    ∀ z, ‖f z‖ < 1 := by
  classical
  intro z
  by_cases hz : f z = 0
  · rw [hz, norm_zero]; exact one_pos
  have := norm_coeff_le_norm_sum_laurentMonomial Z f.support (fun z hz' => hf z (Finsupp.mem_support_iff.1 hz')) f
    (fun z _ => hA _ (hv z)) z (Finsupp.mem_support_iff.2 hz)
  exact lt_of_le_of_lt this hg

theorem exists_adjoin_sub_div_mem_of_mem_adjoin (A₂ : Subalgebra k Ω) (Z₁ G : Set Ω) (S : Subalgebra k Ω) (hS1 : ∀ f ∈ S, ‖f‖ ≤ 1) (μ : Ω)
    (hAS : Algebra.adjoin k ((A₂ : Set Ω) ∪ Z₁) ≤ S)
    (hG : ∀ x ∈ G, x ∈ (A₂ : Set Ω) ∪ Z₁ ∨ (x ∈ S ∧ x / μ ∈ S ∧ ‖x‖ < 1)) :
    ∀ g ∈ Algebra.adjoin k G, g ∈ S ∧ ∃ g₀ ∈ Algebra.adjoin k ((A₂ : Set Ω) ∪ Z₁), (g - g₀) / μ ∈ S ∧ ‖g - g₀‖ < 1 := by
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hG x hx with h | ⟨h1, h2, h3⟩
    · exact ⟨hAS (Algebra.subset_adjoin h), x, Algebra.subset_adjoin h, by simp, by simp⟩
    · exact ⟨h1, 0, zero_mem _, by simpa using h2, by simpa using h3⟩
  | algebraMap r =>
    exact ⟨S.algebraMap_mem r, algebraMap k Ω r, Subalgebra.algebraMap_mem _ r, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨hxS, x₀, hx₀, hx1, hx2⟩ := hx
    obtain ⟨hyS, y₀, hy₀, hy1, hy2⟩ := hy
    refine ⟨add_mem hxS hyS, x₀ + y₀, add_mem hx₀ hy₀, ?_, ?_⟩
    · have : (x + y - (x₀ + y₀)) / μ = (x - x₀) / μ + (y - y₀) / μ := by ring
      rw [this]; exact add_mem hx1 hy1
    · have : x + y - (x₀ + y₀) = (x - x₀) + (y - y₀) := by ring
      rw [this]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx2 hy2)
  | mul x y _ _ hx hy =>
    obtain ⟨hxS, x₀, hx₀, hx1, hx2⟩ := hx
    obtain ⟨hyS, y₀, hy₀, hy1, hy2⟩ := hy
    have hx₀S := hAS hx₀
    refine ⟨mul_mem hxS hyS, x₀ * y₀, mul_mem hx₀ hy₀, ?_, ?_⟩
    · have : (x * y - x₀ * y₀) / μ = (x - x₀) / μ * y + x₀ * ((y - y₀) / μ) := by ring
      rw [this]; exact add_mem (mul_mem hx1 hyS) (mul_mem hx₀S hy1)
    · have : x * y - x₀ * y₀ = (x - x₀) * y + x₀ * (y - y₀) := by ring
      rw [this]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hS1 _ hyS)) hx2
      · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hS1 _ hx₀S)) hy2

end ProductChartMemLocalHenselization
end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
