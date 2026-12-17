import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PolynomialSubalgebraMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}
variable {i : K →ₐ[k] K'} {v : Fin s → K'} {b : Fin s} {τ' : PowerSeriesHom vk K' Unit}

def rationalPreimage (τ : PowerSeriesHom vk K' (Fin 1)) : Subalgebra vk.integer K' where
  carrier := {f | ∃ a ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K') (Fin 1), ∃ b ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K') (Fin 1),
    b ≠ 0 ∧ b * τ f = a}
  mul_mem' := by
    rintro f g ⟨a₁, ha₁, b₁, hb₁, hb₁0, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂0, h₂⟩
    refine ⟨a₁ * a₂, Subalgebra.mul_mem _ ha₁ ha₂, b₁ * b₂, Subalgebra.mul_mem _ hb₁ hb₂,
      mul_ne_zero hb₁0 hb₂0, ?_⟩
    rw [map_mul]; linear_combination (b₂ * τ g) * h₁ + a₁ * h₂
  add_mem' := by
    rintro f g ⟨a₁, ha₁, b₁, hb₁, hb₁0, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂0, h₂⟩
    refine ⟨a₁ * b₂ + a₂ * b₁, Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha₁ hb₂) (Subalgebra.mul_mem _ ha₂ hb₁),
      b₁ * b₂, Subalgebra.mul_mem _ hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, ?_⟩
    rw [map_add]; linear_combination b₂ * h₁ + b₁ * h₂
  algebraMap_mem' c := ⟨τ (algebraMap k K' c), by
      rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]; exact C_mem_polynomialSubalgebra trivial,
    1, Subalgebra.one_mem _, one_ne_zero, one_mul _⟩

theorem inv_mem_rationalPreimage (τ : PowerSeriesHom vk K' (Fin 1)) (x : K') (hx : x ∈ rationalPreimage τ) : x⁻¹ ∈ rationalPreimage τ := by
  obtain ⟨a, ha, b, hb, hb0, h⟩ := hx
  by_cases h0 : x = 0
  · rw [h0, inv_zero]; exact Subalgebra.zero_mem _
  · have hτ0 : τ x ≠ 0 := fun h' => h0 ((map_eq_zero_iff τ τ.toRingHom.injective).1 h')
    have ha0 : a ≠ 0 := by rw [← h]; exact mul_ne_zero hb0 hτ0
    refine ⟨b, hb, a, ha, ha0, ?_⟩
    rw [← h, mul_assoc, ← map_mul, mul_inv_cancel₀ h0, map_one, mul_one]

section
variable (hi : ∀ f, τ' (i f) = C (i f))
  (hv : ∀ b', τ' (v b') = if b' = b then C (v b') * (1 + X ()) else C (v b'))
include hi hv

theorem compRenameFinOne_mem_boundedAlgebraicSeriesAlgebra {η' : SeminormPoint vk K'} (hR' : η'.R = ⊤) (hV : IsPurelyTranscendentalBy i v) (hfix : IsInvariantUnderUnitPolydisc η' (compRenameFinOne τ')) (f : K') :
    compRenameFinOne τ' f ∈ boundedAlgebraicSeriesAlgebra η' (Fin 1) := by
  refine Algebra.subset_adjoin (mem_boundedAlgebraicSeries_of_bounded_of_mul_eq ⟨η'.v f, hfix f (by rw [hR']; trivial)⟩ ?_)
  refine mem_integerSubalgebra_of_adjoin_eq_top hV.2 (rationalPreimage (compRenameFinOne τ')) (inv_mem_rationalPreimage _) (fun f => ?_) (fun b' => ?_) f
  · exact ⟨compRenameFinOne τ' (i f), by rw [compRenameFinOne_map_eq_C hi hv]; exact C_mem_polynomialSubalgebra trivial, 1, Subalgebra.one_mem _,
      one_ne_zero, one_mul _⟩
  · exact ⟨compRenameFinOne τ' (v b'), compRenameFinOne_var_mem_polynomialSubalgebra_top hi hv b', 1, Subalgebra.one_mem _, one_ne_zero, one_mul _⟩

theorem represents_compRenameFinOne {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {N : ℕ} {η' : SeminormPoint vk K'}
    (hR' : η'.R = ⊤) (hV : IsPurelyTranscendentalBy i v) (hfix : IsInvariantUnderUnitPolydisc η' (compRenameFinOne τ')) (P' : K' →ₐ[k] Ω) (a : Fin N → Ω) (l : Fin N)
    (g : Ω ≃ₐ[k] Ω) (hgi : ∀ f, g (P' (i f)) = P' (i f))
    (hgv : ∀ b', g (P' (v b')) = if b' = b then P' (v b') * (1 + a l) else P' (v b')) :
    Represents η' P' (fun _ => a l) (compRenameFinOne τ') g := by
  have hmem := compRenameFinOne_mem_boundedAlgebraicSeriesAlgebra hi hv hR' hV hfix
  have hCm : ∀ x : K', (C x : MvPowerSeries (Fin 1) K') ∈ boundedAlgebraicSeriesAlgebra η' (Fin 1) := fun x =>
    Algebra.subset_adjoin (mem_boundedAlgebraicSeries_of_bounded_of_mul_eq ⟨_, isBoundedOnPolydisc_C hR' x⟩ ⟨C x, C_mem_polynomialSubalgebra trivial, 1, Subalgebra.one_mem _,
      one_ne_zero, one_mul _⟩)
  have hXm : (X 0 : MvPowerSeries (Fin 1) K') ∈ boundedAlgebraicSeriesAlgebra η' (Fin 1) :=
    Algebra.subset_adjoin (mem_boundedAlgebraicSeries_of_bounded_of_mul_eq ⟨_, isBoundedOnPolydisc_X hR'⟩ ⟨X 0, X_mem_polynomialSubalgebra _ _, 1, Subalgebra.one_mem _,
      one_ne_zero, one_mul _⟩)
  refine ⟨hmem, fun ι hι f h => ?_⟩
  let χ : K' →ₐ[k] Ω := ι.comp ((compRenameFinOne τ').codRestrict (boundedAlgebraicSeriesAlgebra η' (Fin 1)) hmem)
  let ψ : K' →ₐ[k] Ω := (g : Ω →ₐ[k] Ω).comp P'
  have hχ : ∀ f, χ f = ι ⟨compRenameFinOne τ' f, hmem f⟩ := fun f => rfl
  have key := algHom_apply_eq_of_adjoin_eq_top hV.2 ψ χ (fun f => ?_) (fun b' => ?_) f
  · exact key.trans (hχ f)
  · change g (P' (i f)) = χ (i f)
    rw [hgi, hχ]
    have e : (⟨compRenameFinOne τ' (i f), hmem _⟩ : boundedAlgebraicSeriesAlgebra η' (Fin 1)) = ⟨C (i f), hCm _⟩ := Subtype.ext (compRenameFinOne_map_eq_C hi hv f)
    rw [e, hι.1]
  · change g (P' (v b')) = χ (v b')
    rw [hgv, hχ]
    split_ifs with hb
    · have e : (⟨compRenameFinOne τ' (v b'), hmem _⟩ : boundedAlgebraicSeriesAlgebra η' (Fin 1)) = ⟨C (v b'), hCm _⟩ * (1 + ⟨X 0, hXm⟩) := by
        apply Subtype.ext
        show compRenameFinOne τ' (v b') = C (v b') * (1 + X 0)
        rw [compRenameFinOne_apply_var hi hv, if_pos hb]
      rw [e, map_mul, map_add, map_one, hι.1, hι.2.1]
    · have e : (⟨compRenameFinOne τ' (v b'), hmem _⟩ : boundedAlgebraicSeriesAlgebra η' (Fin 1)) = ⟨C (v b'), hCm _⟩ :=
        Subtype.ext (show compRenameFinOne τ' (v b') = C (v b') by rw [compRenameFinOne_apply_var hi hv, if_neg hb])
      rw [e, hι.1]

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
