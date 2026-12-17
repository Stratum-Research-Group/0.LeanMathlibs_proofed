import Desingularization.SemistableReduction.StableCharts.ExtendedCoordinates
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace LawPowerSeries
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem powerSeriesCoeff_algebraMap {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E) (e : ℕ) (c : k) :
    powerSeriesCoeff τ e (algebraMap k E c) = if e = 0 then algebraMap k Ω c else 0 := by
  simp only [powerSeriesCoeff, AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs <;> simp

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem norm_le_one_of_isGaussTuple (hG : IsGaussTuple (normValuation Ω) L.val b r) (hr1 : ∀ i, r i ≤ 1) (i : Fin m) : ‖b i‖ ≤ 1 :=
  normValuation_le_one_iff.1 ((hG.1 i).le.trans (hr1 i))

theorem powerSeriesCoeff_mem_centerSubalgebra_axisRingSupAdjoin (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (y : adjoinTuple L b)
    (hy : (y : Ω) ∈ axisRingSupAdjoin A b) (e : ℕ) : powerSeriesCoeff (seriesExtensionAlgHom A.τ hr hG A.τ0) e y ∈ localizationAtCenterSubalgebra (normValuation Ω) (axisRingSupAdjoin A b) := by
  set T := seriesExtensionAlgHom A.τ hr hG A.τ0
  let U : Subalgebra k Ω :=
    { carrier := {x | ∃ hx : x ∈ adjoinTuple L b, ∀ e, powerSeriesCoeff T e ⟨x, hx⟩ ∈ localizationAtCenterSubalgebra (normValuation Ω) (axisRingSupAdjoin A b)}
      mul_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨mul_mem hx hy, fun e => ?_⟩
        have : (⟨x * y, mul_mem hx hy⟩ : adjoinTuple L b) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [this, powerSeriesCoeff_mul]
        exact sum_mem fun p _ => mul_mem (hx' _) (hy' _)
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨add_mem hx hy, fun e => ?_⟩
        have : (⟨x + y, add_mem hx hy⟩ : adjoinTuple L b) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [this, powerSeriesCoeff_add]
        exact add_mem (hx' _) (hy' _)
      algebraMap_mem' := fun c => ⟨_root_.algebraMap_mem (adjoinTuple L b) c, fun e => by
        have : (⟨algebraMap k Ω c, _root_.algebraMap_mem (adjoinTuple L b) c⟩ : adjoinTuple L b) =
            algebraMap k (adjoinTuple L b) c := rfl
        rw [this, powerSeriesCoeff_algebraMap]
        split_ifs
        · exact _root_.algebraMap_mem _ c
        · exact zero_mem _⟩ }
  have hSg : A.Sg ≤ U := fun x hx => by
    have hL := mem_of_mem_localSubalgebra A hx
    refine ⟨(le_sup_left : L ≤ adjoinTuple L b) hL, fun e => ?_⟩
    have : (⟨x, (le_sup_left : L ≤ adjoinTuple L b) hL⟩ : adjoinTuple L b) = baseInclusion b ⟨x, hL⟩ := rfl
    rw [this, powerSeriesCoeff_seriesExtensionAlgHom_baseInclusion]
    exact le_centerSubalgebra _ ((le_sup_left : A.Sg ≤ axisRingSupAdjoin A b) (A.Sg_co ⟨x, hL⟩ e hx))
  have hb : Algebra.adjoin k (Set.range b) ≤ U := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨mem_adjoinTuple b i, fun e => ?_⟩
    have : (⟨b i, mem_adjoinTuple b i⟩ : adjoinTuple L b) = adjoinedElement b i := rfl
    rw [this, powerSeriesCoeff_seriesExtensionAlgHom_adjoinedElement]
    split_ifs
    · exact le_centerSubalgebra _ ((le_sup_right : _ ≤ axisRingSupAdjoin A b) (Algebra.subset_adjoin ⟨i, rfl⟩))
    · exact zero_mem _
  obtain ⟨hx, h⟩ := (sup_le hSg hb : axisRingSupAdjoin A b ≤ U) hy
  exact h e

theorem isSeparable_adjoin_extendedCoordinates (A : FormalFlow L) (f : adjoinTuple L b) :
    IsSeparable (IntermediateField.adjoin k (Set.range fun i => ((extendedCoordinates A b i : adjoinTuple L b) : Ω))) (f : Ω) := by
  set K1 := IntermediateField.adjoin k (Set.range fun i => ((extendedCoordinates A b i : adjoinTuple L b) : Ω))
  have h01 : IntermediateField.adjoin k (Set.range fun i => ((A.tt i : L) : Ω)) ≤ K1 := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    intro x hx
    refine IntermediateField.subset_adjoin _ _ ?_
    rw [range_extendedCoordinates]; exact Or.inl hx
  let S : IntermediateField k Ω := (separableClosure K1 Ω).restrictScalars k
  have hL : L ≤ S := fun x hx => by
    rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff]
    exact isSeparable_of_le h01 (A.sepAlg ⟨x, hx⟩)
  have hb : IntermediateField.adjoin k (Set.range b) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    show b i ∈ S
    rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff]
    refine isSeparable_of_mem (IntermediateField.subset_adjoin _ _ ?_)
    rw [range_extendedCoordinates]; exact Or.inr ⟨i, rfl⟩
  have := (sup_le hL hb : adjoinTuple L b ≤ S) f.2
  rw [IntermediateField.mem_restrictScalars, mem_separableClosure_iff] at this
  exact this

end

end LawPowerSeries
end Desingularization.SemistableReduction.FormalFlows
