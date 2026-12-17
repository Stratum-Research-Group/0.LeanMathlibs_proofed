import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussTupleIntegrallyClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

abbrev supAdjoinRange (K : IntermediateField k Ω) (a : Fin N → Ω) : IntermediateField k Ω := K ⊔ adjoin k (Set.range a)

def chartRingAdjoin (C : ValuationChart w K) (a : Fin N → Ω) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω := localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a))

noncomputable def evalAt (K : IntermediateField k Ω) (a : Fin N → Ω) (p : MvPolynomial (Fin N) K) : Ω :=
  MvPolynomial.eval₂ (K.val : K →+* Ω) a p

theorem apply_mem_supAdjoinRange (i : Fin N) : a i ∈ supAdjoinRange K a :=
  (le_sup_right : adjoin k (Set.range a) ≤ supAdjoinRange K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem mem_supAdjoinRange_of_mem_chartRingAdjoin (C : ValuationChart w K) : ∀ f ∈ chartRingAdjoin C a, f ∈ supAdjoinRange K a := by
  intro f hf
  refine centerSubalgebra_le_restrictScalars (K := supAdjoinRange K a) (sup_le (fun g hg => ?_) (Algebra.adjoin_le ?_)) hf
  · exact (le_sup_left : K ≤ supAdjoinRange K a) (C.mem_field_of_mem_ring hg)
  · rintro _ ⟨i, rfl⟩
    exact apply_mem_supAdjoinRange i

theorem valuation_le_one_of_mem_chartRingAdjoin (hw : HenselianValuations.IsAdmissibleBase k Ω w) (ha : ∀ i, w (a i) = 1) (C : ValuationChart w K) :
    ∀ f ∈ chartRingAdjoin C a, w f ≤ 1 :=
  valuation_le_one_of_mem_centerSubalgebra (valuation_le_one_of_mem_sup_adjoin (fun f hf => C.valuation_le_one hf) (by rintro _ ⟨i, rfl⟩; exact (ha i).le))

theorem sup_adjoin_le_chartRingAdjoin (C : ValuationChart w K) : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a) ≤ chartRingAdjoin C a := le_centerSubalgebra _

theorem ring_le_chartRingAdjoin (C : ValuationChart w K) : C.R ≤ chartRingAdjoin C a := le_sup_left.trans (sup_adjoin_le_chartRingAdjoin C)

theorem chartRingAdjoin_mono {C C' : ValuationChart w K} (h : C.R ≤ C'.R) : chartRingAdjoin C a ≤ chartRingAdjoin C' a := centerSubalgebra_mono (sup_le_sup_right h _)

theorem exists_finset_eq_div_of_mem_chartRingAdjoin (C : ValuationChart w K) : ∃ S : Finset Ω, (↑S ⊆ (chartRingAdjoin C a : Set Ω)) ∧
    ∀ f ∈ chartRingAdjoin C a, ∃ g ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (S : Set Ω), ∃ h ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (S : Set Ω), w h = 1 ∧ f = g / h := by
  classical
  obtain ⟨B, hB, hR⟩ := C.exists_isAffineModel_eq_centerSubalgebra
  obtain ⟨s0, hs0⟩ := hB.1
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra B
  refine ⟨s0 ∪ Finset.univ.image a, fun x hx => ?_, fun f hf => ?_⟩
  · rw [Finset.coe_union, Set.mem_union] at hx
    rcases hx with hx | hx
    · exact ring_le_chartRingAdjoin C (hBR (hs0 ▸ Algebra.subset_adjoin hx))
    · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
      exact sup_adjoin_le_chartRingAdjoin C ((le_sup_right : _ ≤ C.R ⊔ _) (Algebra.subset_adjoin hx))
  · have hle : chartRingAdjoin C a ≤ localizationAtCenterSubalgebra w (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) ((s0 ∪ Finset.univ.image a : Finset Ω) : Set Ω)) := by
      refine centerSubalgebra_le_centerSubalgebra (sup_le ?_ ?_)
      · rw [hR, ← hs0]
        exact centerSubalgebra_mono (Algebra.adjoin_mono (by simp))
      · exact (Algebra.adjoin_mono (by simp)).trans (le_centerSubalgebra _)
    exact mem_centerSubalgebra.1 (hle hf)

theorem exists_mul_mem_chartRingAdjoin_of_isRefinedBy {C C' : ValuationChart w K} (hle : C.IsRefinedBy C') : ∀ f ∈ chartRingAdjoin C' a, ∃ b ∈ chartRingAdjoin C a, f * b ∈ chartRingAdjoin C a ∧
    ∃ γ : k, γ ≠ 0 ∧ ∃ u ∈ chartRingAdjoin C' a, w u = 1 ∧ ∃ m : Fin C'.r → ℤ, b = algebraMap k Ω γ * u * laurentMonomial C'.x m := by
  let A := C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a)
  let T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω :=
    { carrier := {g | C'.HasMonomialDenominator A g}
      mul_mem' := fun hf hg => ValuationChart.HasMonomialDenominator.mul hf hg
      add_mem' := fun hf hg => ValuationChart.HasMonomialDenominator.add hf hg
      algebraMap_mem' := fun c => ValuationChart.HasMonomialDenominator.of_mem (A.algebraMap_mem c) }
  have hT : C'.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a) ≤ T := by
    refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
    · obtain ⟨b, hb, hm, hfb⟩ := hle.1.2 f hf
      exact ⟨b, (le_sup_left : C.R ≤ A) hb, hm, (le_sup_left : C.R ≤ A) hfb⟩
    · rintro _ ⟨i, rfl⟩
      exact ValuationChart.HasMonomialDenominator.of_mem ((le_sup_right : _ ≤ A) (Algebra.subset_adjoin ⟨i, rfl⟩))
  intro f hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := mem_centerSubalgebra.1 hf
  have h0 : h ≠ 0 := by
    intro h'
    rw [h', map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨bg, hbg, mg, hg'⟩ := hT hg
  obtain ⟨bh, hbh, mh, hh'⟩ := hT hh
  obtain ⟨γ, hγ, e, he, he1, m, hm⟩ := (C'.isMonomial_iff).1 (mh.mul mg)
  refine ⟨h * bh * bg, sup_adjoin_le_chartRingAdjoin C (mul_mem hh' hbg), ?_, γ, hγ, h * e, mul_mem (sup_adjoin_le_chartRingAdjoin C' hh) (ring_le_chartRingAdjoin C' he),
    by rw [map_mul, h1, he1, one_mul], m, ?_⟩
  · have : g / h * (h * bh * bg) = g * bg * bh := by field_simp
    rw [this]
    exact sup_adjoin_le_chartRingAdjoin C (mul_mem hg' hbh)
  · rw [mul_assoc, hm]
    ring

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings
