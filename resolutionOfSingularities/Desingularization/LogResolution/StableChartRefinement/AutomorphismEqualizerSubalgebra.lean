import Desingularization.LogResolution.StableChartRefinement.BallNormsOfFamilyMap
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def equalizerSubalgebra {T : Subalgebra k Ω} (φ₁ φ₂ : T →ₐ[k] Ω) : Subalgebra k Ω where
  carrier := {b | ∃ hb : b ∈ T, φ₁ ⟨b, hb⟩ = φ₂ ⟨b, hb⟩}
  mul_mem' := by
    rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
    refine ⟨mul_mem hx hy, ?_⟩
    have : (⟨x * y, mul_mem hx hy⟩ : T) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, map_mul, map_mul, ex, ey]
  add_mem' := by
    rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
    refine ⟨add_mem hx hy, ?_⟩
    have : (⟨x + y, add_mem hx hy⟩ : T) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, map_add, map_add, ex, ey]
  algebraMap_mem' c := ⟨T.algebraMap_mem c, by
    have : (⟨algebraMap k Ω c, T.algebraMap_mem c⟩ : T) = algebraMap k T c := rfl
    rw [this, AlgHom.commutes, AlgHom.commutes]⟩

theorem centerSubalgebra_algHom_ext (w : Valuation Ω ℝ≥0) (B : Subalgebra k Ω) (φ₁ φ₂ : centerSubalgebra w B →ₐ[k] Ω)
    (h : ∀ b (hb : b ∈ B), φ₁ ⟨b, le_centerSubalgebra w B hb⟩ = φ₂ ⟨b, le_centerSubalgebra w B hb⟩) : φ₁ = φ₂ := by
  ext ⟨f, hf⟩
  obtain ⟨x, hx, y, hy, h1, rfl⟩ := hf
  have hyi : y⁻¹ ∈ centerSubalgebra w B := ⟨1, one_mem _, y, hy, h1, by simp⟩
  let Y' : centerSubalgebra w B := ⟨y, le_centerSubalgebra w B hy⟩
  let Yi : centerSubalgebra w B := ⟨y⁻¹, hyi⟩
  have y0 : y ≠ 0 := by rintro rfl; simp at h1
  have hYY : Y' * Yi = 1 := Subtype.ext (mul_inv_cancel₀ y0)
  have inv : ∀ φ : centerSubalgebra w B →ₐ[k] Ω, φ Yi = (φ Y')⁻¹ := fun φ =>
    (eq_inv_of_mul_eq_one_right (by rw [← map_mul, hYY, map_one]))
  have e1 : (⟨x / y, ⟨x, hx, y, hy, h1, rfl⟩⟩ : centerSubalgebra w B) = ⟨x, le_centerSubalgebra w B hx⟩ * Yi :=
    Subtype.ext (div_eq_mul_inv x y)
  rw [e1, map_mul, map_mul, inv, inv, h x hx, h y hy]

theorem sup_adjoin_range_le_equalizer (B₀ : Subalgebra k Ω) {ι : Type} (z : ι → Ω) (T : Subalgebra k Ω)
    (hT : B₀ ⊔ Algebra.adjoin k (Set.range z) ≤ T) (φ₁ φ₂ : T →ₐ[k] Ω)
    (h₀ : ∀ f : T, (f : Ω) ∈ B₀ → φ₁ f = φ₂ f) (hz : ∀ i (f : T), (f : Ω) = z i → φ₁ f = φ₂ f) :
    B₀ ⊔ Algebra.adjoin k (Set.range z) ≤ equalizerSubalgebra φ₁ φ₂ :=
  sup_le (fun f hf => ⟨hT (le_sup_left (a := B₀) hf), h₀ ⟨f, _⟩ hf⟩)
    (Algebra.adjoin_le (by
      rintro _ ⟨i, rfl⟩
      exact ⟨hT (le_sup_right (b := Algebra.adjoin k (Set.range z))
        (Algebra.subset_adjoin ⟨i, rfl⟩)), hz i _ rfl⟩))
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem centerSubalgebraAdjoin_ext_of_apply_eq {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') {N : ℕ} (a : Fin N → Ω) (φ₁ φ₂ : centerSubalgebraSupAdjoin C a →ₐ[k] Ω)
    (hC : ∀ f : centerSubalgebraSupAdjoin C a, (f : Ω) ∈ C.R → φ₁ f = φ₂ f) (ha : ∀ i (f : centerSubalgebraSupAdjoin C a), (f : Ω) = a i → φ₁ f = φ₂ f) :
    φ₁ = φ₂ := by
  have hle := sup_adjoin_range_le_equalizer C.R a (centerSubalgebraSupAdjoin C a) (le_centerSubalgebra _ _) φ₁ φ₂ hC ha
  refine centerSubalgebra_algHom_ext _ _ φ₁ φ₂ fun b hb => ?_
  obtain ⟨_, e⟩ := hle hb
  exact e

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem isGenericParam_map_aut (Z : GaussExtension Y) (h : Ω ≃ₐ[k] Ω) (hi : ∀ y, ‖h y‖ = ‖y‖) (P : ChartDynamics.Point Z) (s : Fin X.e → Ω)
    (hg : ChartDynamics.IsGenericParam Z P s) : ChartDynamics.IsGenericParam Z (mapByAut Z h P) (fun i => h (s i)) := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨?_, fun i => ?_, fun q d => ?_⟩
  · show ‖h (P.2 0)‖ = ‖Y.u‖
    rw [hi]
    exact h1
  · show ‖h (s i) * h (P.2 0)‖ ≤ 1
    rw [← map_mul, hi]
    exact h2 i
  · have eH : ((mapByAut Z h P).1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) = (h : Ω →+* Ω).comp (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) := rfl
    have e2 : (mapByAut Z h P).2 = (h : Ω →+* Ω) ∘ P.2 := rfl
    have eR : eval₂Hom ((mapByAut Z h P).1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) (mapByAut Z h P).2 =
        (h : Ω →+* Ω).comp (eval₂Hom (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [eH]
      · intro i; simp [e2]
    have e1 : eval₂ ((mapByAut Z h P).1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) (mapByAut Z h P).2 (q.coeff d) =
        (h : Ω →+* Ω) (eval₂ (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2 (q.coeff d)) := by
      rw [MvPolynomial.eval₂_comp_left, eH, e2]
    have e3 : eval₂ (eval₂Hom ((mapByAut Z h P).1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) (mapByAut Z h P).2)
        (fun i => h (s i) * (mapByAut Z h P).2 0) q =
        (h : Ω →+* Ω) (eval₂ (eval₂Hom (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2) (fun i => s i * P.2 0) q) := by
      rw [MvPolynomial.eval₂_comp_left, eR]
      congr 1
      funext i; simp [e2]
    rw [e1, e3]
    exact (hi _).trans_le ((h3 q d).trans (hi _).symm.le)

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
