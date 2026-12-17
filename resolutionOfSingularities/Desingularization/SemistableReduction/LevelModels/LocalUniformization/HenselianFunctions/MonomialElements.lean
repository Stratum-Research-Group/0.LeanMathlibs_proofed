import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem normValuation_eq_nnnorm (f : Ω) : normValuation Ω f = ‖f‖₊ := rfl

theorem exists_eq_div_of_mem_chart_ring (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) :
    ∃ B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, IsAffineModel (normValuation Ω) L B ∧ ∃ g ∈ B, ∃ h ∈ B, ‖h‖₊ = 1 ∧ f = g / h := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have : f ∈ localizationAtCenter (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := this
  exact ⟨B, hB, g, hg, h, hh, h1, rfl⟩

theorem nnnorm_le_one_of_mem_chart_ring (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) : ‖f‖₊ ≤ 1 := by
  obtain ⟨B, hB, g, hg, h, hh, h1, rfl⟩ := exists_eq_div_of_mem_chart_ring C hf
  rw [nnnorm_div, h1, div_one]
  exact hB.2.1 g hg

theorem inv_mem_chart_ring_of_norm_eq_one (C : ValuationChart (normValuation Ω) L) {e : Ω} (he : e ∈ C.R) (h1 : ‖e‖₊ = 1) : e⁻¹ ∈ C.R := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have : e ∈ localizationAtCenter (normValuation Ω) B := by rw [← hR]; exact he
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := this
  have hg1 : ‖g‖₊ = 1 := by
    rw [nnnorm_div] at h1
    rw [normValuation_eq_nnnorm] at hh1
    rwa [hh1, div_one] at h1
  show (g / h)⁻¹ ∈ (C.R : Set Ω)
  rw [hR, inv_div]
  exact ⟨h, hh, g, hg, hg1, rfl⟩

theorem le_centerSubalgebra (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : B ≤ localizationAtCenterSubalgebra (normValuation Ω) B := fun f hf =>
  ⟨f, hf, 1, one_mem _, by simp, by simp⟩

theorem chart_ring_le_productChartRing (C : ValuationChart (normValuation Ω) L) {N : ℕ} (a : Fin N → Ω) : C.R ≤ productChartRing C a :=
  le_sup_left.trans (le_centerSubalgebra _)

theorem boundaryCoord_ne_zero (C : ValuationChart (normValuation Ω) L) (i : Fin C.r) : C.x i ≠ 0 := C.valIndep.1 i

theorem isMonomial_of_norm_eq_one (C : ValuationChart (normValuation Ω) L) {e : Ω} (he : e ∈ C.R) (h1 : ‖e‖₊ = 1) : C.IsMonomial e :=
  ⟨1, one_ne_zero, e, he, h1, 0, by simp⟩

theorem isMonomial_mul (C : ValuationChart (normValuation Ω) L) {f g : Ω} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) :=
  ValuationChart.IsMonomial.mul hf hg

theorem isMonomial_inv (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : C.IsMonomial f) : C.IsMonomial f⁻¹ :=
  ValuationChart.IsMonomial.inv hf

theorem isMonomial_zpow (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : C.IsMonomial f) (n : ℤ) : C.IsMonomial (f ^ n) := by
  have hn : ∀ m : ℕ, C.IsMonomial (f ^ m) := by
    intro m
    induction m with
    | zero => simpa using isMonomial_of_norm_eq_one C (one_mem C.R) (by simp)
    | succ m ih =>
      rw [pow_succ]
      exact isMonomial_mul C ih hf
  cases n with
  | ofNat m => simpa using hn m
  | negSucc m =>
    rw [zpow_negSucc]
    exact isMonomial_inv C (hn _)

theorem isMonomial_prod (C : ValuationChart (normValuation Ω) L) {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, C.IsMonomial (f i)) :
    C.IsMonomial (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMonomial_of_norm_eq_one C (one_mem C.R) (by simp)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isMonomial_mul C (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem isMonomial_of_isRefinedBy {C C' : ValuationChart (normValuation Ω) L} (h : C.IsRefinedBy C') {f : Ω} (hf : C.IsMonomial f) : C'.IsMonomial f := by
  obtain ⟨γ, hγ, e, he, he1, a, rfl⟩ := hf
  exact isMonomial_mul C'
    (isMonomial_mul C' ⟨γ, hγ, 1, one_mem _, by simp, 0, by simp⟩ (isMonomial_of_norm_eq_one C' (h.1.1 he) he1))
    (isMonomial_prod C' _ _ fun i _ => isMonomial_zpow C' (h.2 i) _)

end MonomialElements
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
