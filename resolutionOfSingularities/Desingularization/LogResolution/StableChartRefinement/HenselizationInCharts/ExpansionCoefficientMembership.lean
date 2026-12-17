import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ExtendedCoordinates
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem expansionCoeff_algebraMap {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E) (e : ℕ) (c : k) :
    expansionCoeff τ e (algebraMap k E c) = if e = 0 then algebraMap k Ω c else 0 := by
  simp only [expansionCoeff, AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs <;> simp

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem norm_le_one_of_isGaussPoint (hG : IsGaussPoint (normValuation Ω) L.val b r) (hr1 : ∀ i, r i ≤ 1) (i : Fin m) : ‖b i‖ ≤ 1 :=
  normValuation_le_one_iff.1 ((hG.1 i).le.trans (hr1 i))

theorem expansionCoeff_mem_centerSubalgebra_supAdjoinFamily (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (y : adjoinFamily L b)
    (hy : (y : Ω) ∈ supAdjoinFamily A b) (e : ℕ) : expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e y ∈ centerSubalgebra (normValuation Ω) (supAdjoinFamily A b) := by
  set T := extendedTaylorAlgHom A.τ hr hG A.τ0
  let U : Subalgebra k Ω :=
    { carrier := {x | ∃ hx : x ∈ adjoinFamily L b, ∀ e, expansionCoeff T e ⟨x, hx⟩ ∈ centerSubalgebra (normValuation Ω) (supAdjoinFamily A b)}
      mul_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨mul_mem hx hy, fun e => ?_⟩
        have : (⟨x * y, mul_mem hx hy⟩ : adjoinFamily L b) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [this, expansionCoeff_mul]
        exact sum_mem fun p _ => mul_mem (hx' _) (hy' _)
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨add_mem hx hy, fun e => ?_⟩
        have : (⟨x + y, add_mem hx hy⟩ : adjoinFamily L b) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [this, expansionCoeff_add]
        exact add_mem (hx' _) (hy' _)
      algebraMap_mem' := fun c => ⟨_root_.algebraMap_mem (adjoinFamily L b) c, fun e => by
        have : (⟨algebraMap k Ω c, _root_.algebraMap_mem (adjoinFamily L b) c⟩ : adjoinFamily L b) =
            algebraMap k (adjoinFamily L b) c := rfl
        rw [this, expansionCoeff_algebraMap]
        split_ifs
        · exact _root_.algebraMap_mem _ c
        · exact zero_mem _⟩ }
  have hSg : A.Sg ≤ U := fun x hx => by
    have hL := mem_of_mem_axisRing A hx
    refine ⟨(le_sup_left : L ≤ adjoinFamily L b) hL, fun e => ?_⟩
    have : (⟨x, (le_sup_left : L ≤ adjoinFamily L b) hL⟩ : adjoinFamily L b) = inclusion b ⟨x, hL⟩ := rfl
    rw [this, expansionCoeff_extendedTaylorAlgHom_inclusion]
    exact le_centerSubalgebra _ ((le_sup_left : A.Sg ≤ supAdjoinFamily A b) (A.Sg_co ⟨x, hL⟩ e hx))
  have hb : Algebra.adjoin k (Set.range b) ≤ U := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨apply_mem_adjoinFamily b i, fun e => ?_⟩
    have : (⟨b i, apply_mem_adjoinFamily b i⟩ : adjoinFamily L b) = familyElem b i := rfl
    rw [this, expansionCoeff_extendedTaylorAlgHom_familyElem]
    split_ifs
    · exact le_centerSubalgebra _ ((le_sup_right : _ ≤ supAdjoinFamily A b) (Algebra.subset_adjoin ⟨i, rfl⟩))
    · exact zero_mem _
  obtain ⟨hx, h⟩ := (sup_le hSg hb : supAdjoinFamily A b ≤ U) hy
  exact h e

end

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
