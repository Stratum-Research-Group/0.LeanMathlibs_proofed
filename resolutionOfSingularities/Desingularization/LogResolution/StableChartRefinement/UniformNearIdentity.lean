import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.StableChartRefinement.InvariantHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.UniformNearness
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.ChartDynamics

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_sub_le_of_mem_adjoin {R : Subalgebra k Ω} (π π' : R →ₐ[k] Ω) (h1 : ∀ f, ‖π f‖ ≤ 1) (h2 : ∀ f, ‖π' f‖ ≤ 1) {s : Set Ω}
    (hs : Algebra.adjoin k s ≤ R) {θ : ℝ} (h0 : 0 ≤ θ)
    (hθ : ∀ f : R, (f : Ω) ∈ s → ‖π' f - π f‖ ≤ θ) : ∀ y (hy : y ∈ Algebra.adjoin k s), ‖π' ⟨y, hs hy⟩ - π ⟨y, hs hy⟩‖ ≤ θ := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy => exact hθ _ hy
  | algebraMap r =>
    have e : (⟨algebraMap k Ω r, hs (Subalgebra.algebraMap_mem _ r)⟩ : R) = algebraMap k R r := rfl
    rw [e, AlgHom.commutes, AlgHom.commutes, sub_self, norm_zero]
    exact h0
  | add y z hy hz ihy ihz =>
    have e : (⟨y + z, hs (add_mem hy hz)⟩ : R) = ⟨y, hs hy⟩ + ⟨z, hs hz⟩ := rfl
    rw [e, map_add, map_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ihy ihz)
  | mul y z hy hz ihy ihz =>
    have e : (⟨y * z, hs (mul_mem hy hz)⟩ : R) = ⟨y, hs hy⟩ * ⟨z, hs hz⟩ := rfl
    rw [e, map_mul, map_mul]
    have e2 : π' ⟨y, hs hy⟩ * π' ⟨z, hs hz⟩ - π ⟨y, hs hy⟩ * π ⟨z, hs hz⟩ =
      π' ⟨y, hs hy⟩ * (π' ⟨z, hs hz⟩ - π ⟨z, hs hz⟩) + π ⟨z, hs hz⟩ * (π' ⟨y, hs hy⟩ - π ⟨y, hs hy⟩) := by ring
    rw [e2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (h2 _)).trans ihz
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (h1 _)).trans ihy

theorem norm_sub_le_on_centerSubalgebra {R : Subalgebra k Ω} {s : Set Ω} (hR : R = centerSubalgebra (normValuation Ω) (Algebra.adjoin k s)) (π π' : R →ₐ[k] Ω)
    (h1 : ∀ f, ‖π f‖ ≤ 1) (h2 : ∀ f, ‖π' f‖ ≤ 1) {θ : ℝ} (h0 : 0 ≤ θ)
    (hθ : ∀ f : R, (f : Ω) ∈ s → ‖π' f - π f‖ ≤ θ) (f : R) : ‖π' f - π f‖ ≤ θ := by
  subst hR
  have hs := le_centerSubalgebra (w := normValuation Ω) (Algebra.adjoin k s)
  obtain ⟨g, hg, h, hh, wh, e⟩ := f.2
  have hh0 : h ≠ 0 := by rintro rfl; simp at wh
  have hi : h⁻¹ ∈ centerSubalgebra (normValuation Ω) (Algebra.adjoin k s) := ⟨1, one_mem _, h, hh, wh, by rw [one_div]⟩
  let G : centerSubalgebra (normValuation Ω) (Algebra.adjoin k s) := ⟨g, hs hg⟩
  let H : centerSubalgebra (normValuation Ω) (Algebra.adjoin k s) := ⟨h, hs hh⟩
  let I : centerSubalgebra (normValuation Ω) (Algebra.adjoin k s) := ⟨h⁻¹, hi⟩
  have eHI : H * I = 1 := Subtype.ext (mul_inv_cancel₀ hh0)
  have ef : f = G * I := Subtype.ext (by show (f : Ω) = g * h⁻¹; rw [e, div_eq_mul_inv])
  have a1 : π H * π I = 1 := by rw [← map_mul, eHI, map_one]
  have a2 : π' H * π' I = 1 := by rw [← map_mul, eHI, map_one]
  have hG := norm_sub_le_of_mem_adjoin π π' h1 h2 hs h0 hθ g hg
  have hH := norm_sub_le_of_mem_adjoin π π' h1 h2 hs h0 hθ h hh
  have e3 : π' f - π f = π' I * (π' G - π G) + -(π G * π I * π' I * (π' H - π H)) := by
    rw [ef, map_mul, map_mul]
    linear_combination (π G * π I) * a2 - (π G * π' I) * a1
  rw [e3]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (h2 _)).trans hG
  · rw [norm_neg, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hH
    rw [norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (h1 _) (norm_nonneg _) (h1 _)) (norm_nonneg _) (h2 _)

theorem exists_lt_one_norm_sub_le_on_union_finite {R : Subalgebra k Ω} (π π' : R →ₐ[k] Ω) (hc : ∀ f, ‖π' f - π f‖ < 1) {κ : Set Ω}
    (hκ : ∃ θ : ℝ, θ < 1 ∧ ∀ f : R, (f : Ω) ∈ κ → ‖π' f - π f‖ ≤ θ) {F : Set Ω} (hF : F.Finite) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ f : R, (f : Ω) ∈ κ ∪ F → ‖π' f - π f‖ ≤ θ := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    obtain ⟨θ, h1, h2⟩ := hκ
    exact ⟨max θ 0, le_max_right _ _, max_lt h1 one_pos,
      fun f hf => (h2 f (by simpa using hf)).trans (le_max_left _ _)⟩
  | @insert x s _ _ ih =>
    obtain ⟨θ, h0, h1, h2⟩ := ih
    by_cases hx : x ∈ R
    · refine ⟨max θ ‖π' ⟨x, hx⟩ - π ⟨x, hx⟩‖, h0.trans (le_max_left _ _), max_lt h1 (hc _), fun f hf => ?_⟩
      rcases hf with hf | hf | hf
      · exact (h2 f (Or.inl hf)).trans (le_max_left _ _)
      · have : f = ⟨x, hx⟩ := Subtype.ext hf
        rw [this]; exact le_max_right _ _
      · exact (h2 f (Or.inr hf)).trans (le_max_left _ _)
    · refine ⟨θ, h0, h1, fun f hf => ?_⟩
      rcases hf with hf | hf | hf
      · exact h2 f (Or.inl hf)
      · exact absurd (hf ▸ f.2) hx
      · exact h2 f (Or.inr hf)

variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem mem_groundField_iff_exists_extendedPoint (Z : GaussExtension Y) {y : Ω} :
    y ∈ Y.pushedGround ↔ ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ κg ∧ Z.Qb f = y := by
  rw [← Z.movedGround_extendedPoint]; exact mem_movedGround

theorem isUniformlyNearId_of_isCompatibleAutomorphism {Z : GaussExtension Y} {g : Ω ≃ₐ[k] Ω} (hg : CompatibleAutomorphisms.IsCompatibleAutomorphism Z g) : IsUniformlyNearId Y.pushedGround g :=
  Y.Θp.isUniformlyNearId_toAlgEquiv.congr fun c hc => hg.2.1 c ((le_sup_left : Y.Q.fieldRange ≤ _) (movedGround_subset_fieldRange Y.Q c hc))

end Desingularization.LogResolution.PushedBall.UniformNearness
