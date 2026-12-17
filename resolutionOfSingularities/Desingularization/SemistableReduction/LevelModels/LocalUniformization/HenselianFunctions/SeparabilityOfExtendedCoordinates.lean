import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtendedCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace LawPowerSeriesCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem seriesCoeff_algebraMap {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E) (e : ℕ) (c : k) :
    seriesCoeff τ e (algebraMap k E c) = if e = 0 then algebraMap k Ω c else 0 := by
  simp only [seriesCoeff, AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs <;> simp

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem norm_le_one_of_isGaussTuple (hG : IsGaussTuple (normValuation Ω) L.val b r) (hr1 : ∀ i, r i ≤ 1) (i : Fin m) : ‖b i‖ ≤ 1 :=
  normValuation_le_one_iff.1 ((hG.1 i).le.trans (hr1 i))

theorem seriesCoeff_mem_centerSubalgebra_supAdjoinRange (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (y : adjoinParams L b)
    (hy : (y : Ω) ∈ supAdjoinRange A b) (e : ℕ) : seriesCoeff (extendedSeriesAlgHom A.τ hr hG A.τ0) e y ∈ localizationAtCenterSubalgebra (normValuation Ω) (supAdjoinRange A b) := by
  set T := extendedSeriesAlgHom A.τ hr hG A.τ0
  let U : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω :=
    { carrier := {x | ∃ hx : x ∈ adjoinParams L b, ∀ e, seriesCoeff T e ⟨x, hx⟩ ∈ localizationAtCenterSubalgebra (normValuation Ω) (supAdjoinRange A b)}
      mul_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨mul_mem hx hy, fun e => ?_⟩
        have : (⟨x * y, mul_mem hx hy⟩ : adjoinParams L b) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [this, seriesCoeff_mul]
        exact sum_mem fun p _ => mul_mem (hx' _) (hy' _)
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨add_mem hx hy, fun e => ?_⟩
        have : (⟨x + y, add_mem hx hy⟩ : adjoinParams L b) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [this, seriesCoeff_add]
        exact add_mem (hx' _) (hy' _)
      algebraMap_mem' := fun c => ⟨(adjoinParams L b).algebraMap_mem c.1, fun e => by
        have : (⟨algebraMap k Ω c, (adjoinParams L b).algebraMap_mem c.1⟩ : adjoinParams L b) =
            algebraMap k (adjoinParams L b) c := rfl
        change seriesCoeff T e ⟨algebraMap k Ω c, (adjoinParams L b).algebraMap_mem c.1⟩ ∈ _
        rw [this, seriesCoeff_algebraMap]
        split_ifs
        · exact Subalgebra.algebraMap_mem _ c
        · exact zero_mem _⟩ }
  have hSg : A.Sg ≤ U := fun x hx => by
    have hL := mem_of_mem_axisRing A hx
    refine ⟨(le_sup_left : L ≤ adjoinParams L b) hL, fun e => ?_⟩
    have : (⟨x, (le_sup_left : L ≤ adjoinParams L b) hL⟩ : adjoinParams L b) = baseInclusion b ⟨x, hL⟩ := rfl
    rw [this, seriesCoeff_extendedSeriesAlgHom_baseInclusion]
    exact le_centerSubalgebra _ ((le_sup_left : A.Sg ≤ supAdjoinRange A b) (A.Sg_co ⟨x, hL⟩ e hx))
  have hb : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b) ≤ U := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨mem_adjoinParams b i, fun e => ?_⟩
    have : (⟨b i, mem_adjoinParams b i⟩ : adjoinParams L b) = adjoinedElem b i := rfl
    rw [this, seriesCoeff_extendedSeriesAlgHom_adjoinedElem]
    split_ifs
    · exact le_centerSubalgebra _ ((le_sup_right : _ ≤ supAdjoinRange A b) (Algebra.subset_adjoin ⟨i, rfl⟩))
    · exact zero_mem _
  obtain ⟨_, h⟩ := (sup_le hSg hb : supAdjoinRange A b ≤ U) hy
  exact h e

theorem isSeparable_adjoin_extendedCoords (A : FormalFlow L) (f : adjoinParams L b) :
    IsSeparable (IntermediateField.adjoin k (Set.range fun i => ((extendedCoords A b i : adjoinParams L b) : Ω)))
      (f : Ω) := by
  set K1 := IntermediateField.adjoin k (Set.range fun i => ((extendedCoords A b i : adjoinParams L b) : Ω))
  have h01 : IntermediateField.adjoin k (Set.range fun i => ((A.tt i : L) : Ω)) ≤ K1 := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    intro x hx
    refine IntermediateField.subset_adjoin _ _ ?_
    rw [range_extendedCoords]
    exact Or.inl hx
  let S : IntermediateField k Ω := (separableClosure K1 Ω).restrictScalars k
  have hL : L ≤ S := fun x hx => by
    rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff]
    exact isSeparable_mono h01 (A.sepAlg ⟨x, hx⟩)
  have hb : IntermediateField.adjoin k (Set.range b) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    show b i ∈ S
    rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff]
    refine isSeparable_of_mem (IntermediateField.subset_adjoin _ _ ?_)
    rw [range_extendedCoords]
    exact Or.inr ⟨i, rfl⟩
  have := (sup_le hL hb : adjoinParams L b ≤ S) f.2
  rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff] at this
  exact this

end

end LawPowerSeriesCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
