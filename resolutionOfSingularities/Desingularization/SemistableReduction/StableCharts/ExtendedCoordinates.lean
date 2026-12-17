import Desingularization.SemistableReduction.StableCharts.CenterSubalgebra
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace LawPowerSeries
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem powerSeriesCoeff_mem_centerSubalgebra {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E)
    (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (Y : Subalgebra k Ω) (hYE : (Y : Set Ω) ⊆ E)
    (hY : ∀ y : E, (y : Ω) ∈ Y → ∀ e, powerSeriesCoeff τ e y ∈ localizationAtCenterSubalgebra (normValuation Ω) Y) (x : E) (hx : (x : Ω) ∈ localizationAtCenterSubalgebra (normValuation Ω) Y) (e : ℕ) :
    powerSeriesCoeff τ e x ∈ localizationAtCenterSubalgebra (normValuation Ω) Y := by
  obtain ⟨g, hg, h, hh, h1, hxe⟩ := hx
  set gE : E := ⟨g, hYE hg⟩
  set hE : E := ⟨h, hYE hh⟩
  have hh0 : h ≠ 0 := by rintro rfl; simp at h1
  have hE0 : hE ≠ 0 := fun h' => hh0 (congrArg Subtype.val h')
  have hx' : x = gE * hE⁻¹ := Subtype.ext (by simp [gE, hE, hxe, div_eq_mul_inv])
  have hinv : ∀ n, powerSeriesCoeff τ n hE⁻¹ ∈ localizationAtCenterSubalgebra (normValuation Ω) Y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · rw [powerSeriesCoeff_zero τ hτ0]; simpa [hE] using inv_mem_centerSubalgebra_of_normValuation_eq_one hh h1
      have hrec := mul_powerSeriesCoeff_inv_succ τ hτ0 hE0 n
      have : powerSeriesCoeff τ (n + 1) hE⁻¹ = h⁻¹ * -∑ i ∈ Finset.range (n + 1), powerSeriesCoeff τ (i + 1) hE * powerSeriesCoeff τ (n - i) hE⁻¹ := by
        rw [← hrec]; simp only [hE]; field_simp
      rw [this]
      refine mul_mem (inv_mem_centerSubalgebra_of_normValuation_eq_one hh h1) (neg_mem (sum_mem fun i hi => mul_mem (hY hE hh _) (ih _ ?_)))
      have := Finset.mem_range.mp hi; omega
  rw [hx', powerSeriesCoeff_mul_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hY gE hg i) (hinv _)

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω}

theorem mem_of_mem_localSubalgebra (A : FormalFlow L) {x : Ω} (hx : x ∈ A.Sg) : x ∈ L := by
  obtain ⟨B, hB, hS⟩ := A.Sg_aff
  have hx' : x ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hS]; exact hx
  obtain ⟨g, hg, h, hh, _, rfl⟩ := hx'
  have hBL : ∀ y ∈ B, y ∈ L := fun y hy => (hB.2.2 y).2 ⟨y, hy, 1, one_mem _, by simp⟩
  exact div_mem (hBL g hg) (hBL h hh)

theorem norm_le_one_of_mem_localSubalgebra (A : FormalFlow L) {x : Ω} (hx : x ∈ A.Sg) : ‖x‖ ≤ 1 := by
  obtain ⟨B, hB, hS⟩ := A.Sg_aff
  have hx' : x ∈ localizationAtCenterSubalgebra (normValuation Ω) B := by rw [mem_centerSubalgebra_iff, ← hS]; exact hx
  exact norm_le_one_of_mem_centerSubalgebra (fun y hy => normValuation_le_one_iff.1 (hB.2.1 y hy)) hx'

theorem localSubalgebra_eq_centerSubalgebra (A : FormalFlow L) :
    A.Sg = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k (insert ((A.θ : L) : Ω) (Set.range fun i => ((A.tt i : L) : Ω)))) :=
  SetLike.coe_injective A.Sg_std

def axisRingSupAdjoin (A : FormalFlow L) (b : Fin m → Ω) : Subalgebra k Ω := A.Sg ⊔ Algebra.adjoin k (Set.range b)

theorem norm_le_one_of_mem_axisRingSupAdjoin (A : FormalFlow L) (hb : ∀ i, ‖b i‖ ≤ 1) {x : Ω} (hx : x ∈ axisRingSupAdjoin A b) : ‖x‖ ≤ 1 := by
  have hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := fun c => norm_le_one_of_mem_localSubalgebra A (A.Sg.algebraMap_mem c)
  have h1 : A.Sg ≤ closedUnitBall hk := fun y hy => norm_le_one_of_mem_localSubalgebra A hy
  have h2 : Algebra.adjoin k (Set.range b) ≤ closedUnitBall hk := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hb i)
  exact (sup_le h1 h2) hx

theorem axisRingSupAdjoin_subset_adjoinTuple (A : FormalFlow L) : (axisRingSupAdjoin A b : Set Ω) ⊆ adjoinTuple L b := by
  have h1 : A.Sg ≤ (adjoinTuple L b).toSubalgebra := fun y hy => (le_sup_left : L ≤ adjoinTuple L b) (mem_of_mem_localSubalgebra A hy)
  have h2 : Algebra.adjoin k (Set.range b) ≤ (adjoinTuple L b).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact mem_adjoinTuple b i)
  exact sup_le h1 h2

noncomputable def extendedCoordinates (A : FormalFlow L) (b : Fin m → Ω) : Fin (A.D + m) → adjoinTuple L b :=
  Fin.append (fun i => baseInclusion b (A.tt i)) (adjoinedElement b)

theorem range_extendedCoordinates (A : FormalFlow L) :
    Set.range (fun i => ((extendedCoordinates A b i : adjoinTuple L b) : Ω)) = Set.range (fun i => ((A.tt i : L) : Ω)) ∪ Set.range b := by
  ext x
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨j, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · left; exact ⟨i, by simp [extendedCoordinates]⟩
    · right; exact ⟨i, by simp [extendedCoordinates]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd m i, by simp [extendedCoordinates]⟩
    · exact ⟨Fin.natAdd A.D i, by simp [extendedCoordinates]⟩

noncomputable def adjoinCoordinates (A : FormalFlow L) (b : Fin m → Ω) : Subalgebra k Ω :=
  Algebra.adjoin k (insert ((baseInclusion b A.θ : adjoinTuple L b) : Ω) (Set.range fun i => ((extendedCoordinates A b i : adjoinTuple L b) : Ω)))

theorem etaleGen_mem_localSubalgebra (A : FormalFlow L) : ((A.θ : L) : Ω) ∈ A.Sg := by
  rw [localSubalgebra_eq_centerSubalgebra A]; exact le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))

theorem adjoinCoordinates_le_axisRingSupAdjoin (A : FormalFlow L) : adjoinCoordinates A b ≤ axisRingSupAdjoin A b := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | hx)
  · exact (le_sup_left : A.Sg ≤ axisRingSupAdjoin A b) (etaleGen_mem_localSubalgebra A)
  · rw [range_extendedCoordinates] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (le_sup_left : A.Sg ≤ axisRingSupAdjoin A b) (A.tt_mem i)
    · exact (le_sup_right : _ ≤ axisRingSupAdjoin A b) (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem axisRingSupAdjoin_le_centerSubalgebra (A : FormalFlow L) : axisRingSupAdjoin A b ≤ localizationAtCenterSubalgebra (normValuation Ω) (adjoinCoordinates A b) := by
  refine sup_le ?_ ?_
  · rw [localSubalgebra_eq_centerSubalgebra A]
    refine centerSubalgebra_mono (Algebra.adjoin_le ?_)
    rintro x (rfl | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · refine Algebra.subset_adjoin (Set.mem_insert_of_mem _ ?_)
      rw [range_extendedCoordinates]; exact Or.inl ⟨i, rfl⟩
  · refine (Algebra.adjoin_le ?_).trans (le_centerSubalgebra _)
    rintro _ ⟨i, rfl⟩
    refine Algebra.subset_adjoin (Set.mem_insert_of_mem _ ?_)
    rw [range_extendedCoordinates]; exact Or.inr ⟨i, rfl⟩

theorem centerSubalgebra_axisRingSupAdjoin (A : FormalFlow L) : localizationAtCenterSubalgebra (normValuation Ω) (axisRingSupAdjoin A b) = localizationAtCenterSubalgebra (normValuation Ω) (adjoinCoordinates A b) := centerSubalgebra_eq_of_le_of_le_centerSubalgebra (adjoinCoordinates_le_axisRingSupAdjoin A) (axisRingSupAdjoin_le_centerSubalgebra A)

end

end LawPowerSeries
end Desingularization.SemistableReduction.FormalFlows
