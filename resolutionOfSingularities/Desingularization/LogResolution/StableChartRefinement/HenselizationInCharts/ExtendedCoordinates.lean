import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.CenterSubalgebra
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem expansionCoeff_mem_centerSubalgebra {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E)
    (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (Y : Subalgebra k Ω) (hYE : (Y : Set Ω) ⊆ E)
    (hY : ∀ y : E, (y : Ω) ∈ Y → ∀ e, expansionCoeff τ e y ∈ centerSubalgebra (normValuation Ω) Y) (x : E) (hx : (x : Ω) ∈ centerSubalgebra (normValuation Ω) Y) (e : ℕ) :
    expansionCoeff τ e x ∈ centerSubalgebra (normValuation Ω) Y := by
  obtain ⟨g, hg, h, hh, h1, hxe⟩ := hx
  set gE : E := ⟨g, hYE hg⟩
  set hE : E := ⟨h, hYE hh⟩
  have hh0 : h ≠ 0 := by rintro rfl; simp at h1
  have hE0 : hE ≠ 0 := fun h' => hh0 (congrArg Subtype.val h')
  have hx' : x = gE * hE⁻¹ := Subtype.ext (by simp [gE, hE, hxe, div_eq_mul_inv])
  have hinv : ∀ n, expansionCoeff τ n hE⁻¹ ∈ centerSubalgebra (normValuation Ω) Y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · rw [expansionCoeff_zero τ hτ0]; simpa [hE] using inv_mem_centerSubalgebra hh h1
      have hrec := mul_expansionCoeff_inv_succ τ hτ0 hE0 n
      have : expansionCoeff τ (n + 1) hE⁻¹ = h⁻¹ * -∑ i ∈ Finset.range (n + 1), expansionCoeff τ (i + 1) hE * expansionCoeff τ (n - i) hE⁻¹ := by
        rw [← hrec]; simp only [hE]; field_simp
      rw [this]
      refine mul_mem (inv_mem_centerSubalgebra hh h1) (neg_mem (sum_mem fun i hi => mul_mem (hY hE hh _) (ih _ ?_)))
      have := Finset.mem_range.mp hi; omega
  rw [hx', expansionCoeff_mul_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hY gE hg i) (hinv _)

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω}

theorem mem_of_mem_axisRing (A : PowerSeriesFlow L) {x : Ω} (hx : x ∈ A.Sg) : x ∈ L := by
  obtain ⟨κg, B, hB, hS⟩ := A.Sg_aff
  have hx' : x ∈ centerLocalization (normValuation Ω) B := by rw [← hS]; exact hx
  obtain ⟨g, hg, h, hh, _, rfl⟩ := hx'
  have hBL : ∀ y ∈ B, y ∈ L := fun y hy => (hB.2.2 y).2 ⟨y, hy, 1, one_mem _, by simp⟩
  exact div_mem (hBL g hg) (hBL h hh)

theorem norm_le_one_of_mem_axisRing (A : PowerSeriesFlow L) {x : Ω} (hx : x ∈ A.Sg) : ‖x‖ ≤ 1 := by
  obtain ⟨κg, B, hB, hS⟩ := A.Sg_aff
  have hx' : x ∈ centerSubalgebra (normValuation Ω) B := by rw [mem_centerSubalgebra_iff, ← hS]; exact hx
  exact norm_le_one_of_mem_centerSubalgebra (fun y hy => normValuation_le_one_iff.1 (hB.2.1 y hy)) hx'

def supAdjoinFamily (A : PowerSeriesFlow L) (b : Fin m → Ω) : Subalgebra k Ω := A.Sg ⊔ Algebra.adjoin k (Set.range b)

theorem norm_le_one_of_mem_supAdjoinFamily (A : PowerSeriesFlow L) (hb : ∀ i, ‖b i‖ ≤ 1) {x : Ω} (hx : x ∈ supAdjoinFamily A b) : ‖x‖ ≤ 1 := by
  have hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := fun c => norm_le_one_of_mem_axisRing A (A.Sg.algebraMap_mem c)
  have h1 : A.Sg ≤ unitBall hk := fun y hy => norm_le_one_of_mem_axisRing A hy
  have h2 : Algebra.adjoin k (Set.range b) ≤ unitBall hk := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hb i)
  exact (sup_le h1 h2) hx

theorem supAdjoinFamily_subset (A : PowerSeriesFlow L) : (supAdjoinFamily A b : Set Ω) ⊆ adjoinFamily L b := by
  have h1 : A.Sg ≤ (adjoinFamily L b).toSubalgebra := fun y hy => (le_sup_left : L ≤ adjoinFamily L b) (mem_of_mem_axisRing A hy)
  have h2 : Algebra.adjoin k (Set.range b) ≤ (adjoinFamily L b).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact apply_mem_adjoinFamily b i)
  exact sup_le h1 h2

noncomputable def extendedCoordinates (A : PowerSeriesFlow L) (b : Fin m → Ω) : Fin (A.D + m) → adjoinFamily L b :=
  Fin.append (fun i => inclusion b (A.tt i)) (familyElem b)

theorem range_extendedCoordinates (A : PowerSeriesFlow L) :
    Set.range (fun i => ((extendedCoordinates A b i : adjoinFamily L b) : Ω)) = Set.range (fun i => ((A.tt i : L) : Ω)) ∪ Set.range b := by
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

end

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
