import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsAlgHomExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ValuationRingToField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselizationTranscendenceDegree
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricAlgEquivExtension
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem eval₂Hom_injective_of_isGaussTuple {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val b r) (hr : ∀ i, 0 < r i) :
    Function.Injective (eval₂Hom (L.val : L →+* Ω) b) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  ext d
  have h := (norm_le_norm_eval₂_of_isGaussTuple hG).2 q d
  rw [show eval₂ (L.val : L →+* Ω) b q = 0 from hq, norm_zero] at h
  have hpos : 0 < ‖∏ i, b i ^ d i‖ := by
    rw [norm_prod]
    exact Finset.prod_pos fun i _ => by
      rw [norm_pow, (norm_le_norm_eval₂_of_isGaussTuple hG).1 i]; exact pow_pos (by exact_mod_cast hr i) _
  have h' : ‖((q.coeff d : L) : Ω)‖ * ‖∏ i, b i ^ d i‖ ≤ 0 := h
  have h0 : ‖((q.coeff d : L) : Ω)‖ = 0 := by
    by_contra hne
    have := mul_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) hpos
    linarith
  rw [MvPolynomial.coeff_zero_apply]
  simpa using h0

def fieldRangeRestrict (Q₀ : K →ₐ[k] Ω) : K →ₐ[k] Q₀.fieldRange where
  toFun x := ⟨Q₀ x, AlgHom.mem_fieldRange.2 ⟨x, rfl⟩⟩
  map_one' := Subtype.ext (map_one Q₀)
  map_mul' x y := Subtype.ext (map_mul Q₀ x y)
  map_zero' := Subtype.ext (map_zero Q₀)
  map_add' x y := Subtype.ext (map_add Q₀ x y)
  commutes' c := Subtype.ext (Q₀.commutes c)

theorem fieldRangeRestrict_apply (Q₀ : K →ₐ[k] Ω) (x : K) : ((fieldRangeRestrict Q₀ x : Q₀.fieldRange) : Ω) = Q₀ x := rfl

theorem fieldRangeRestrict_injective (Q₀ : K →ₐ[k] Ω) : Function.Injective (fieldRangeRestrict Q₀) := fun x y h =>
  (Q₀ : K →+* Ω).injective (congrArg Subtype.val h)

theorem fieldRangeRestrict_surjective (Q₀ : K →ₐ[k] Ω) : Function.Surjective (fieldRangeRestrict Q₀) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  exact ⟨x, rfl⟩

theorem eval₂Hom_injective_of_isGaussTuple_fieldRange (Q₀ : K →ₐ[k] Ω) {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) Q₀.fieldRange.val b r) (hr : ∀ i, 0 < r i) :
    Function.Injective (eval₂Hom (Q₀ : K →+* Ω) b) := by
  let f : K →+* Q₀.fieldRange := (fieldRangeRestrict Q₀ : K →+* Q₀.fieldRange)
  have hf : Function.Injective f := fieldRangeRestrict_injective Q₀
  have e : ∀ q, eval₂Hom (Q₀ : K →+* Ω) b q = eval₂Hom (Q₀.fieldRange.val : Q₀.fieldRange →+* Ω) b (map f q) := by
    intro q
    simp only [coe_eval₂Hom, eval₂_map]
    rfl
  intro q q' h
  rw [e, e] at h
  exact map_injective f hf (eval₂Hom_injective_of_isGaussTuple hG hr h)

theorem trdeg_sup_finite_of_fg (M G : IntermediateField k Ω) (hM : Algebra.trdeg k M < Cardinal.aleph0) (hG : G.FG) :
    Algebra.trdeg k (M ⊔ G : IntermediateField k Ω) < Cardinal.aleph0 := by
  obtain ⟨t, rfl⟩ := hG
  exact trdeg_sup_adjoin_finset_finite M hM t

theorem fieldRange_fg_of_essFiniteType (Q₀ : K →ₐ[k] Ω) (hK : Algebra.EssFiniteType k K) : Q₀.fieldRange.FG := by
  have : Algebra.EssFiniteType k Q₀.fieldRange :=
    Algebra.EssFiniteType.of_surjective (fieldRangeRestrict Q₀) (fieldRangeRestrict_surjective Q₀)
  exact essFiniteType_iff.1 this

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
