import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace LawPowerSeriesCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem seriesCoeff_mem_centerSubalgebra {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E)
    (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (Y : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hYE : (Y : Set Ω) ⊆ E)
    (hY : ∀ y : E, (y : Ω) ∈ Y → ∀ e, seriesCoeff τ e y ∈ localizationAtCenterSubalgebra (normValuation Ω) Y) (x : E) (hx : (x : Ω) ∈ localizationAtCenterSubalgebra (normValuation Ω) Y) (e : ℕ) :
    seriesCoeff τ e x ∈ localizationAtCenterSubalgebra (normValuation Ω) Y := by
  obtain ⟨g, hg, h, hh, h1, hxe⟩ := hx
  set gE : E := ⟨g, hYE hg⟩
  set hE : E := ⟨h, hYE hh⟩
  have hh0 : h ≠ 0 := by rintro rfl; simp at h1
  have hE0 : hE ≠ 0 := fun h' => hh0 (congrArg Subtype.val h')
  have hx' : x = gE * hE⁻¹ := Subtype.ext (by simp [gE, hE, hxe, div_eq_mul_inv])
  have hinv : ∀ n, seriesCoeff τ n hE⁻¹ ∈ localizationAtCenterSubalgebra (normValuation Ω) Y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · rw [seriesCoeff_zero τ hτ0]; simpa [hE] using inv_mem_centerSubalgebra hh h1
      have hrec := mul_seriesCoeff_inv_succ τ hτ0 hE0 n
      have : seriesCoeff τ (n + 1) hE⁻¹ = h⁻¹ * -∑ i ∈ Finset.range (n + 1), seriesCoeff τ (i + 1) hE * seriesCoeff τ (n - i) hE⁻¹ := by
        rw [← hrec]; simp only [hE]; field_simp
      rw [this]
      refine mul_mem (inv_mem_centerSubalgebra hh h1) (neg_mem (sum_mem fun i hi => mul_mem (hY hE hh _) (ih _ ?_)))
      have := Finset.mem_range.mp hi; omega
  rw [hx', seriesCoeff_mul_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hY gE hg i) (hinv _)

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω}

theorem mem_of_mem_axisRing (A : FormalFlow L) {x : Ω} (hx : x ∈ A.Sg) : x ∈ L := by
  obtain ⟨B, hB, hS⟩ := A.Sg_aff
  have hx' : x ∈ localizationAtCenter (normValuation Ω) B := by rw [← hS]; exact hx
  obtain ⟨g, hg, h, hh, _, rfl⟩ := hx'
  have hBL : ∀ y ∈ B, y ∈ L := fun y hy => (hB.2.2 y).2 ⟨y, hy, 1, one_mem _, by simp⟩
  exact div_mem (hBL g hg) (hBL h hh)

theorem norm_le_one_of_mem_axisRing (A : FormalFlow L) {x : Ω} (hx : x ∈ A.Sg) : ‖x‖ ≤ 1 := by
  obtain ⟨B, hB, hS⟩ := A.Sg_aff
  have hx' : x ∈ localizationAtCenterSubalgebra (normValuation Ω) B := by rw [mem_centerSubalgebra_iff, ← hS]; exact hx
  exact norm_le_one_of_mem_centerSubalgebra (fun y hy => normValuation_le_one_iff.1 (hB.2.1 y hy)) hx'

theorem axisRing_eq_centerSubalgebra (A : FormalFlow L) :
    A.Sg = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert ((A.θ : L) : Ω) (insert ((A.x0 : L) : Ω) (Set.range fun i => ((A.tt i : L) : Ω))))) :=
  SetLike.coe_injective A.Sg_std

def supAdjoinRange (A : FormalFlow L) (b : Fin m → Ω) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := A.Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b)

theorem norm_le_one_of_mem_supAdjoinRange (A : FormalFlow L) (hb : ∀ i, ‖b i‖ ≤ 1) {x : Ω} (hx : x ∈ supAdjoinRange A b) : ‖x‖ ≤ 1 := by
  have h1 : A.Sg ≤ unitBall := fun y hy => norm_le_one_of_mem_axisRing A hy
  have h2 : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b) ≤ unitBall := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hb i)
  exact (sup_le h1 h2) hx

theorem supAdjoinRange_subset_adjoinParams (A : FormalFlow L) : (supAdjoinRange A b : Set Ω) ⊆ adjoinParams L b := by
  have h1 : A.Sg ≤ (adjoinParams L b).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := fun y hy => (le_sup_left : L ≤ adjoinParams L b) (mem_of_mem_axisRing A hy)
  have h2 : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b) ≤ (adjoinParams L b).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact mem_adjoinParams b i)
  exact sup_le h1 h2

noncomputable def extendedCoords (A : FormalFlow L) (b : Fin m → Ω) : Fin (A.D + m) → adjoinParams L b :=
  Fin.append (fun i => baseInclusion b (A.tt i)) (adjoinedElem b)

theorem range_extendedCoords (A : FormalFlow L) :
    Set.range (fun i => ((extendedCoords A b i : adjoinParams L b) : Ω)) = Set.range (fun i => ((A.tt i : L) : Ω)) ∪ Set.range b := by
  ext x
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨j, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · left; exact ⟨i, by simp [extendedCoords]⟩
    · right; exact ⟨i, by simp [extendedCoords]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd m i, by simp [extendedCoords]⟩
    · exact ⟨Fin.natAdd A.D i, by simp [extendedCoords]⟩

def adjoinGenerators (A : FormalFlow L) (b : Fin m → Ω) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω :=
  Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert ((baseInclusion b A.θ : adjoinParams L b) : Ω)
    (insert ((baseInclusion b A.x0 : adjoinParams L b) : Ω) (Set.range fun i => ((extendedCoords A b i : adjoinParams L b) : Ω))))

theorem etaleGenerator_mem_axisRing (A : FormalFlow L) : ((A.θ : L) : Ω) ∈ A.Sg := by
  rw [axisRing_eq_centerSubalgebra A]; exact le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))

theorem adjoinGenerators_le_supAdjoinRange (A : FormalFlow L) : adjoinGenerators A b ≤ supAdjoinRange A b := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | rfl | hx)
  · exact (le_sup_left : A.Sg ≤ supAdjoinRange A b) (etaleGenerator_mem_axisRing A)
  · exact (le_sup_left : A.Sg ≤ supAdjoinRange A b) A.x0_mem
  · rw [range_extendedCoords] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (le_sup_left : A.Sg ≤ supAdjoinRange A b) (A.tt_mem i)
    · exact (le_sup_right : _ ≤ supAdjoinRange A b) (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem supAdjoinRange_le_centerSubalgebra (A : FormalFlow L) : supAdjoinRange A b ≤ localizationAtCenterSubalgebra (normValuation Ω) (adjoinGenerators A b) := by
  refine sup_le ?_ ?_
  · rw [axisRing_eq_centerSubalgebra A]
    refine centerSubalgebra_mono (Algebra.adjoin_le ?_)
    rintro x (rfl | rfl | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · refine Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ?_))
      rw [range_extendedCoords]; exact Or.inl ⟨i, rfl⟩
  · refine (Algebra.adjoin_le ?_).trans (le_centerSubalgebra _)
    rintro _ ⟨i, rfl⟩
    refine Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ?_))
    rw [range_extendedCoords]; exact Or.inr ⟨i, rfl⟩

theorem centerSubalgebra_supAdjoinRange (A : FormalFlow L) : localizationAtCenterSubalgebra (normValuation Ω) (supAdjoinRange A b) = localizationAtCenterSubalgebra (normValuation Ω) (adjoinGenerators A b) := centerSubalgebra_eq_of_le_of_le (adjoinGenerators_le_supAdjoinRange A) (supAdjoinRange_le_centerSubalgebra A)

end

end LawPowerSeriesCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
