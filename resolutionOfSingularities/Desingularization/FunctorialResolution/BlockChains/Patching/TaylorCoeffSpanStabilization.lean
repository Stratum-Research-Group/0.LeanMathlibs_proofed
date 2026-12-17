import Desingularization.SemistableReduction.Patching.TaylorCoeffSpanStabilization
import Desingularization.FunctorialResolution.BlockChains.Patching.TaylorDerivNormBallSup
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

namespace TaylorCoeffSpan
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type}

variable [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.exists_taylorCoeffSpanStabilizesFrom_of_isEtaleLogChart (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {J : Desingularization.LogRegularModels.IdealSheaf k K} {A : Subalgebra k K}
    {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (Desingularization.LogRegularModels.pullback F.X F.π) A e Q y W a₀) {S : Set K} (hSA : S ⊆ A)
    (hS : ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.pullback F.X J R = Desingularization.LogRegularModels.spanIn R S) : ∃ n, ∀ R ∈ Desingularization.LogRegularModels.spec A, TaylorCoeffSpanStabilizesFrom F J R n := by
  obtain ⟨τA, hτA, hkA'⟩ := (L.chartTaylor K (Desingularization.LogRegularModels.pullback F.X F.π) A r c d e Q y W a₀ hLC).1 1
  have hkA : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τA f) := hkA' A.one_mem
  have hN : IsNoetherianRing A := (L.base.chart hLC.1).1
  obtain ⟨D, hD⟩ := exists_forall_spanIn_subset L.base hN (taylorCoeffsDegreeLE_mono (⇑τA) S) (taylorCoeffsDegreeLE_subset (⇑τA) hkA hSA)
  refine ⟨D, fun R hR => ?_⟩
  have hAR : A ≤ R := ((L.base.spec_iff).mp hR).2.1
  obtain ⟨CR, τR, h0R, hTR, hkR, cc, hcc, hrel⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder.exists_logCoord_isReparametrization_of_mem_spec L.chartGood L.taylorPt hLC τA hτA R hR
  obtain ⟨h, hu⟩ := hcc.2
  obtain ⟨c', hc', hinv⟩ := FC.hDeformationExtension.inv cc h.symm hcc.1 hu
  have hback : ∀ f, τR f = subst c' (τA f) := fun f => by rw [hrel, hinv]
  have hkAR : ∀ a ∈ R, HasCoeffsIn (R : Set K) (τA a) := fun a ha => by
    rw [hrel]; exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder.hasCoeffsIn_subst FC.seriesExpansion_exists cc hcc.1 (τR a) (hkR a ha)
  have h1 : ∀ m, Desingularization.LogRegularModels.spanIn R (taylorCoeffsDegreeLE (⇑τR) (Desingularization.LogRegularModels.pullback F.X J R) m) ⊆ Desingularization.LogRegularModels.spanIn R (taylorCoeffsDegreeLE (⇑τA) S m) := by
    intro m
    refine spanIn_subset_of_subset_spanIn ?_
    rintro x ⟨f, hf, d', hd', rfl⟩
    rw [hback]
    refine spanIn_subset_of_subset_spanIn ?_ (coeff_subst_mem_spanIn FC.seriesExpansion_exists c' hc' (τA f) m d' hd')
    rintro z ⟨e', he', rfl⟩
    rw [hS R hR] at hf
    exact coeff_mem_spanIn_taylorCoeffsDegreeLE τA hkAR S m f hf e' he'
  have h2 : ∀ m, Desingularization.LogRegularModels.spanIn R (taylorCoeffsDegreeLE (⇑τA) S m) ⊆ Desingularization.LogRegularModels.spanIn R (taylorCoeffsDegreeLE (⇑τR) (Desingularization.LogRegularModels.pullback F.X J R) m) := by
    intro m
    refine spanIn_subset_of_subset_spanIn ?_
    rintro x ⟨g, hg, d', hd', rfl⟩
    rw [hrel]
    refine spanIn_mono ?_ (coeff_subst_mem_spanIn FC.seriesExpansion_exists cc hcc.1 (τR g) m d' hd')
    rintro z ⟨e', he', rfl⟩
    refine ⟨g, ?_, e', he', rfl⟩
    rw [hS R hR]; exact Submodule.subset_span hg
  refine ⟨CR, τR, h0R, hTR, fun m => ?_⟩
  refine (h1 m).trans (spanIn_subset_of_subset_spanIn ?_ |>.trans (h2 D))
  intro x hx
  have := hD m (Submodule.subset_span hx)
  exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.spanIn_subset_spanIn_of_le hAR _ this

end TaylorCoeffSpan
end Desingularization.SemistableReduction.Cubes
