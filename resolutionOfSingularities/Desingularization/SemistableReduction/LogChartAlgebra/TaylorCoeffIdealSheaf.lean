import Desingularization.SemistableReduction.LogChartAlgebra.TaylorCoeffSpanMonomial
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdeals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace TaylorCoeffSpans
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_singleton_one (R : Subalgebra k K) : Desingularization.LogRegularModels.spanIn R {1} = (R : Set K) := by
  ext x
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Algebra.smul_def, mul_one]
    exact a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by rw [Algebra.smul_def, mul_one]; rfl⟩

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) :
    Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R A) = Desingularization.LogRegularModels.spanIn S A := by
  apply subset_antisymm
  · apply Submodule.span_le.2
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ Desingularization.LogRegularModels.spanIn S A)
      (fun y hy => Submodule.subset_span hy)
      (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun a z _ hz => ?_) hx
    have e1 : a • z = ((⟨(a : K), h a.2⟩ : S) • z) := by
      rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [e1]
    exact Submodule.smul_mem _ _ hz
  · exact Submodule.span_mono Submodule.subset_span

theorem hasCoeffsIn_of_subst (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {R : Subalgebra k K} {σ σ' : Type} [Finite σ]
    {τ : K → MvPowerSeries σ' K} {τ' : K → MvPowerSeries σ K} {cc : σ → MvPowerSeries σ' K}
    (hc : Desingularization.SemistableReduction.BallFamilies.HasZeroConstantCoeffIn (R : Set K) cc) (h : ∀ f, τ f = subst cc (τ' f))
    (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ' f)) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  intro f hf
  have := hSA.coefIn_subst (S := {1}) hc (by rw [spanIn_singleton_one]; exact hk f hf)
  rw [spanIn_singleton_one] at this
  rw [h]
  exact this

theorem exists_subset_taylorCoeffSpan_eq_spanIn_on_logChart (hB : SubalgebraSpectrumProperties k) (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hDeformationExtension : Desingularization.SemistableReduction.BallFamilies.DeformationExtensionProperties k) (hTP : ExistsUniqueTaylorMapAtPoint k)
    (hTC : TaylorMapUniqueUpToReparametrization k) (hCG : LogChartPointHasLogCoord k) (hLogChartTaylorExistsUnique : LogChartTaylorExistsUnique k) {π I : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K}
    {A' : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
    {W : Fin d → K} {a₀ : Fin r → ℤ} (hLC : IsEtaleLogChart π A' e Q y W a₀) (hA'V : Desingularization.LogRegularModels.spec A' ⊆ V)
    (hpt : ∀ R ∈ V, IsPoint R) (hπ : ∀ R, π R ⊆ R) (hIV : Desingularization.LogRegularModels.IsCoherentIdeal V I) :
    ∃ T : Set K, T ⊆ A' ∧ ∀ R' ∈ Desingularization.LogRegularModels.spec A', taylorCoeffSpan π I R' = Desingularization.LogRegularModels.spanIn R' T := by
  have hA' : Desingularization.LogRegularModels.IsAffineChart A' := hLC.1
  obtain ⟨τA, hτA, hkA⟩ := (hLogChartTaylorExistsUnique K π A' r c d e Q y W a₀ hLC).1 1
  have hkA' : ∀ f ∈ A', HasCoeffsIn (A' : Set K) (τA f) := hkA A'.one_mem
  obtain ⟨SI, -, hSIA, -, hSI⟩ := hIV A' hA' hA'V
  have hG : Desingularization.SemistableReduction.BallFamilies.coeffSet τA SI ⊆ A' := by
    rintro g ⟨f, hf, d, rfl⟩
    exact hkA' f (hSIA hf) d
  obtain ⟨T, hTG, -, hT⟩ := hB.fin_span (hB.chart hA').1 hG
  refine ⟨T, hTG.trans hG, fun R' hR' => ?_⟩
  have hAR : A' ≤ R' := (hB.spec_iff.1 hR').2.1
  have hptR : IsPoint R' := hpt R' (hA'V hR')
  obtain ⟨C'', φ, -, -, -, -, hrel⟩ := hCG K π A' r c d e Q y W a₀ hLC R' hR'
  obtain ⟨τ'', hT''⟩ := exists_isIntegralTaylorMap hTP hptR C''
  obtain ⟨cc, hcc, hf⟩ := hrel τA τ'' hτA ⟨hT''.1, hT''.2.1⟩
  have hkR : ∀ f ∈ R', HasCoeffsIn (R' : Set K) (τA f) := hasCoeffsIn_of_subst hSA hcc.1 hf hT''.2.2
  rw [taylorCoeffSpan_eq_coeffSpan_of_isLogTranslation hSA hDeformationExtension hTP hTC hptR (hπ R') C'' τ'' hT''.1 hT''.2.1,
    ← coeffSpan_eq_of_isReparametrization hSA hDeformationExtension hcc hf, hSI R' hR']
  obtain ⟨h1, h2⟩ := hSA.coeffSpan_spanIn τA (S := SI) hkR hAR
  rw [h1, ← h2]
  show Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn A' (Desingularization.SemistableReduction.BallFamilies.coeffSet τA SI)) = Desingularization.LogRegularModels.spanIn R' T
  rw [← hT, spanIn_spanIn_of_le hAR]

theorem isIdealSheaf_taylorCoeffSpan (hB : SubalgebraSpectrumProperties k) (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hDeformationExtension : Desingularization.SemistableReduction.BallFamilies.DeformationExtensionProperties k) (hTP : ExistsUniqueTaylorMapAtPoint k)
    (hTC : TaylorMapUniqueUpToReparametrization k) (hGC : ExistsLogChartNearPoint k) (hCG : LogChartPointHasLogCoord k) (hLogChartTaylorExistsUnique : LogChartTaylorExistsUnique k) {π I : Desingularization.LogRegularModels.IdealSheaf k K}
    {V : Desingularization.LogRegularModels.Model k K} (hpt : ∀ R ∈ V, IsPoint R) (hπ : ∀ R, π R ⊆ R) (hgood : ∀ R ∈ V, Desingularization.LogRegularModels.IsLogRegular π R)
    (hIV : Desingularization.LogRegularModels.IsCoherentIdeal V I) (hπV : Desingularization.LogRegularModels.IsCoherentIdeal V π) : Desingularization.LogRegularModels.IsCoherentIdeal V (taylorCoeffSpan π I) := by
  intro chart hA0 hA0V
  obtain ⟨Sπ, hSπf, hSπA, -, hSπ⟩ := hπV chart hA0 hA0V
  have hloc : ∀ R ∈ Desingularization.LogRegularModels.spec chart, ∃ f, Desingularization.LogRegularModels.IsUnitIn R f ∧ Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.IsLocallyGeneratedBy chart (taylorCoeffSpan π I) (fun _ => True) f := by
    intro R hR
    obtain ⟨c⟩ := hgood R (hA0V hR)
    obtain ⟨s, hsA, hsU, a₀, hLC⟩ := hGC K π chart R hA0 hR ⟨Sπ, hSπf, hSπA, hSπ⟩ c
    have hs0 : s ≠ 0 := hsU.2.1
    have hsp : Desingularization.LogRegularModels.spec (away chart s) ⊆ V := fun R' h =>
      hA0V ((Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.mem_spec_away_iff hB hA0 hsA hs0).1 h).1
    obtain ⟨T, hTA, hT⟩ := exists_subset_taylorCoeffSpan_eq_spanIn_on_logChart hB hSA hDeformationExtension hTP hTC hCG hLogChartTaylorExistsUnique hLC hsp hpt hπ hIV
    exact ⟨s, hsU, hsA, hs0, trivial, T, hTA, fun _ _ => trivial, hT⟩
  have hsec := Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.eq_spanIn_sections_of_isLocallyGeneratedBy hB hA0 (P := fun _ => True) (fun _ _ _ _ => trivial) trivial hloc
  have hSxA : {x | x ∈ sections chart (taylorCoeffSpan π I) ∧ True} ⊆ chart := fun x hx => hx.1.1
  obtain ⟨T0, hT0S, hT0f, hT0⟩ := hB.fin_span (hB.chart hA0).1 hSxA
  have hgen : ∀ R ∈ Desingularization.LogRegularModels.spec chart, taylorCoeffSpan π I R = Desingularization.LogRegularModels.spanIn R T0 := fun R hR => by
    have hAR := (hB.spec_iff.1 hR).2.1
    rw [hsec R hR, ← spanIn_spanIn_of_le hAR, ← hT0, spanIn_spanIn_of_le hAR]
  refine ⟨T0, hT0f, fun x hx => hSxA (hT0S hx), ?_, hgen⟩
  by_contra hne
  push_neg at hne
  have htop : (⊤ : Subalgebra k K) ∈ Desingularization.LogRegularModels.spec chart := hB.top hA0.2.1
  obtain ⟨SI, -, -, ⟨f, hfS, hf0⟩, hSI⟩ := hIV chart hA0 hA0V
  have hf : f ∈ I ⊤ := by
    rw [hSI ⊤ htop]
    exact Submodule.subset_span hfS
  have hf' := subset_taylorCoeffSpan hSA (hasTaylorMap_of_isPoint hTP (hpt ⊤ (hA0V htop)) (hgood ⊤ (hA0V htop))) hf
  rw [hgen ⊤ htop] at hf'
  have hbot : Submodule.span (⊤ : Subalgebra k K) T0 = ⊥ := Submodule.span_eq_bot.2 hne
  have : f ∈ (Submodule.span (⊤ : Subalgebra k K) T0 : Set K) := hf'
  rw [hbot] at this
  exact hf0 (by simpa using this)

end TaylorCoeffSpans
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
