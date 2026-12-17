import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UnitSeries
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialityOfInvariantIdeals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.HomogeneousSeriesExpansion
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

lemma coeff_character_mem (A : Subalgebra k K) {n : ℕ} (L : Fin n → ℤ) (d : Fin n →₀ ℕ) :
    coeff d (Desingularization.LogResolution.Torification.TorusCharacters.character K L) ∈ A := by
  rw [Desingularization.LogResolution.Torification.TorusCharacters.coeff_character]; exact intCast_mem A _

theorem preservesCoeffs_torusSeries_of_isHomogeneous (hG : GradingProperties k) [FaithfulSMul k K] (G : TorusGrading k K j) {A : Subalgebra k K} (hA : G.IsHomogeneous A) :
    PreservesCoeffs (torusSeries G) (A : Set K) := by
  intro a ha d
  obtain ⟨s, c, hc, rfl⟩ := hG.decomp hA ha
  rw [map_sum, map_sum]
  refine Subalgebra.sum_mem _ fun l _ => ?_
  rw [torusSeries_of_mem_piece G l _ (hc l).1, coeff_C_mul]
  exact Subalgebra.mul_mem _ (hc l).2 (coeff_character_mem A _ d)

lemma spanIn_spanIn {A R : Subalgebra k K} (h : A ≤ R) (S : Set K) : spanIn R (spanIn A S) = spanIn R S := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ (Submodule.span R S : Set K))
      (fun y hy => Submodule.subset_span hy) (by simp) (fun _ _ _ _ h1 h2 => add_mem h1 h2) ?_ hx
    intro a y _ hy
    have : a • y = (⟨a, h a.2⟩ : R) • y := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono Submodule.subset_span

lemma spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add y y' _ _ hy hy' => exact R.add_mem hy hy'
  | smul a y _ hy => exact R.mul_mem a.2 hy

end

variable {k : Type u} [CommRing k]

theorem homogeneousComponentsMemMonomialIdeal (hB : ChartAxioms k) (hG : GradingProperties k) (hVar : VarietyProperties k) (hK : KrullDomainProperty k) : HomogeneousComponentsMemMonomialIdeal k := by
  intro K _ _ _ j F W V m hW hVW hInv hGood hI hMono A hA hGA hsub s c hc hsec l hl R hR
  have hRA := hB.spec_iff.mp hR
  have hkR : PreservesCoeffs (torusSeries F.G) (R : Set K) := preservesCoeffs_of_isLocalizationOf (torusSeries F.G) (constantCoeff_torusSeries F.G) (preservesCoeffs_torusSeries_of_isHomogeneous hG F.G hGA) hRA.2
  have hRV : R ∈ V := hsub hR
  obtain ⟨J, -, hWJ⟩ := hW
  have hRW : R ∈ normalizedBlowup F.X J := hWJ ▸ hVW.1 hRV
  obtain ⟨R0, hR0X, -, -, -, -, -, -, hdom⟩ := hRW
  obtain ⟨degZeroChart, hA0, -, hR0A0, hA0X, S, hSA0, hS0, hSπ⟩ := F.πdeg0 R0 hR0X
  have hA0R0 : degZeroChart ≤ R0 := (hB.spec_iff.mp hR0A0).2.1
  have hset : {f | ∃ R' ∈ F.X, Dominates R R' ∧ f ∈ F.π R'} = F.π R0 := by
    ext f
    constructor
    · rintro ⟨R', hR'X, hdom', hf⟩
      rwa [hVar.dom_eq F.var hR0X hR'X hRA.1 hdom hdom']
    · intro hf; exact ⟨R0, hR0X, hdom, hf⟩
  have hpull : pullback F.X F.π R = spanIn R S := by
    rw [pullback, hset, hSπ R0 hR0A0, spanIn_spanIn hdom.1]
  have hSR : S ⊆ R := fun x hx => hdom.1 (hA0R0 (hSA0 hx))
  have hπR : pullback F.X F.π R ⊆ R := by rw [hpull]; exact spanIn_subset hSR
  have hne : ∃ f ∈ pullback F.X F.π R, f ≠ 0 := by
    obtain ⟨S', -, hS'A0, ⟨f, hfS', hf0⟩, hS'⟩ := F.idl degZeroChart hA0 hA0X
    refine ⟨f, Submodule.subset_span ⟨R0, hR0X, hdom, ?_⟩, hf0⟩
    rw [hS' R0 hR0A0]; exact Submodule.subset_span hfS'
  have hrad : ∀ f ∈ pullback F.X F.π R, CoeffsMem (radicalIn R (pullback F.X F.π R)) (torusSeries F.G f) := by
    intro f hf d
    have hspan : ∀ f ∈ spanIn R S, CoeffsMem (spanIn R S) (torusSeries F.G f) := by
      refine coeffsMem_spanIn_of_mem_spanIn (torusSeries F.G) hkR fun x hx d => ?_
      rw [torusSeries_of_mem_piece F.G 0 x (hS0 x hx), Desingularization.LogResolution.Torification.TorusCharacters.character_zero, mul_one, coeff_C]
      split_ifs
      · exact Submodule.subset_span hx
      · exact Submodule.zero_mem _
    rw [hpull] at hf ⊢
    have h1 := hspan f hf d
    exact ⟨spanIn_subset hSR h1, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
  set T := m R ∩ boundaryMonoid (pullback F.X F.π) R with hT
  have hmR : m R = spanIn R T := hMono R hRV
  have hkT : ∀ f ∈ spanIn R T, CoeffsMem (spanIn R T) (torusSeries F.G f) := by
    refine coeffsMem_spanIn_of_mem_spanIn (torusSeries F.G) hkR fun μ hμ d => ?_
    obtain ⟨hμm, hμR, hμ0, hμπ⟩ := hμ
    obtain ⟨w, hw, -, hτμ⟩ := eqConstMulUnitSeries_of_subset_radicalIn hB hK (torusSeries F.G) (constantCoeff_torusSeries F.G) ⟨A, hA, hR⟩ hkR hπR hne hrad hμR hμ0 hμπ
    rw [hτμ, coeff_C_mul]
    have e : μ * coeff d w = (⟨coeff d w, hw d⟩ : R) • μ := by
      change μ * coeff d w = coeff d w * μ; ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hμm, hμR, hμ0, hμπ⟩)
  have hx : (∑ l ∈ s, c l) ∈ spanIn R T := by rw [← hmR]; exact hsec R hR
  have hcoef := hkT _ hx
  have hmem : ∀ l ∈ s, c l ∈ (Submodule.span R T).toAddSubgroup := by
    refine Desingularization.LogResolution.Torification.TorusCharacters.mem_of_coeff_sum_C_mul_character_mem _ s c (fun l => l) (fun a _ b _ h => h) (fun d => ?_)
    have := hcoef d
    rw [map_sum, Finset.sum_congr rfl (fun l _ => torusSeries_of_mem_piece F.G l _ (hc l).1)] at this
    exact this
  rw [hmR]
  exact hmem l hl

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.HomogeneousSeriesExpansion

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe v

theorem monomialIdealInvariant {k : Type v} [CommRing k] (hB : ChartAxioms k) (hG : GradingProperties k) (hVar : VarietyProperties k) (hK : KrullDomainProperty k) :
    MonomialIdealInvariant k :=
  monomialIdealInvariant_of_homogeneousComponents hG (HomogeneousSeriesExpansion.homogeneousComponentsMemMonomialIdeal hB hG hVar hK)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
