import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.TaylorDerivativeNorm
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

namespace TaylorCoeffSpans
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem spanIn_subset_spanIn_of_subset {R : Subalgebra k K} {A B : Set K} (h : A ⊆ spanIn R B) : spanIn R A ⊆ spanIn R B :=
  fun _ hx => (Submodule.span_le.mpr h) hx

theorem coeff_mem_spanIn_taylorCoeffsUpToDegree {R : Subalgebra k K} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hτ : ∀ a ∈ R, HasCoeffsIn (R : Set K) (τ a))
    (S : Set K) (m : ℕ) : ∀ f ∈ spanIn R S, ∀ e : σ →₀ ℕ, e.degree ≤ m →
      coeff e (τ f) ∈ spanIn R (taylorCoeffsUpToDegree (⇑τ) S m) := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => intro e he; exact Submodule.subset_span ⟨x, hx, e, he, rfl⟩
  | zero => intro e _; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro e he
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hx e he) (hy e he)
  | smul a x _ hx =>
    intro e he
    classical
    have : a • x = (a : K) * x := by simp [Algebra.smul_def]
    rw [this, map_mul, coeff_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hdeg : p.2.degree ≤ m := by
      have : p.1.degree + p.2.degree = e.degree := by rw [← map_add, hp']
      omega
    have h1 := Submodule.smul_mem _ (⟨coeff p.1 (τ a), hτ a a.2 p.1⟩ : R) (hx p.2 hdeg)
    simpa [Algebra.smul_def] using h1

def CoeffSpansStabilizeFrom {j : ℕ} (F : TorusVarietyWithBoundary k K j) (J : IdealSheaf k K) (R : Subalgebra k K) (n : ℕ) : Prop :=
  ∃ (c : LogCoordinates R (pullback F.X F.π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K),
    (∀ f, constantCoeff (τ f) = f) ∧ IsLogTaylorTranslation c 1 τ ∧
    ∀ m, spanIn R (taylorCoeffsUpToDegree (⇑τ) (pullback F.X J R) m) ⊆ spanIn R (taylorCoeffsUpToDegree (⇑τ) (pullback F.X J R) n)

theorem coeffSpansStabilizeFrom_mono {j : ℕ} {F : TorusVarietyWithBoundary k K j} {J : IdealSheaf k K} {R : Subalgebra k K} {n N : ℕ} (h : CoeffSpansStabilizeFrom F J R n)
    (hn : n ≤ N) : CoeffSpansStabilizeFrom F J R N := by
  obtain ⟨c, τ, h0, hT, hs⟩ := h
  exact ⟨c, τ, h0, hT, fun m => (hs m).trans (spanIn_mono (taylorCoeffsUpToDegree_mono _ _ _ _ hn))⟩

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_coeffSpansStabilizeFrom_of_isLogChart (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) {j : ℕ} (F : TorusVarietyWithBoundary k K j) {J : IdealSheaf k K} {A : Subalgebra k K}
    {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.IsLogChart (pullback F.X F.π) A e Q y W a₀) {S : Set K} (hSA : S ⊆ A)
    (hS : ∀ R ∈ spec A, pullback F.X J R = spanIn R S) : ∃ n, ∀ R ∈ spec A, CoeffSpansStabilizeFrom F J R n := by
  obtain ⟨τA, hτA, hkA'⟩ := (L.chartTaylor K (pullback F.X F.π) A r c d e Q y W a₀ hLC).1 1
  have hkA : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τA f) := hkA' A.one_mem
  have hN : IsNoetherianRing A := (L.base.chart hLC.1).1
  obtain ⟨D, hD⟩ := exists_forall_spanIn_subset_of_monotone L.base hN (taylorCoeffsUpToDegree_mono (⇑τA) S) (taylorCoeffsUpToDegree_subset (⇑τA) hkA hSA)
  refine ⟨D, fun R hR => ?_⟩
  have hAR : A ≤ R := ((L.base.spec_iff).mp hR).2.1
  obtain ⟨CR, τR, h0R, hTR, hkR, cc, hcc, hrel⟩ :=
    Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.exists_logCoordinates_isReparametrization_of_mem_spec L.chartGood L.taylorPt hLC τA hτA R hR
  obtain ⟨h, hu⟩ := hcc.2
  obtain ⟨c', hc', hinv⟩ := FC.hSeriesHomExtension.inv cc h.symm hcc.1 hu
  have hback : ∀ f, τR f = subst c' (τA f) := fun f => by rw [hrel, hinv]
  have hkAR : ∀ a ∈ R, HasCoeffsIn (R : Set K) (τA a) := fun a ha => by
    rw [hrel]; exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.coefIn_subst FC.seriesExpansion_exists cc hcc.1 (τR a) (hkR a ha)
  have h1 : ∀ m, spanIn R (taylorCoeffsUpToDegree (⇑τR) (pullback F.X J R) m) ⊆ spanIn R (taylorCoeffsUpToDegree (⇑τA) S m) := by
    intro m
    refine spanIn_subset_spanIn_of_subset ?_
    rintro x ⟨f, hf, d', hd', rfl⟩
    rw [hback]
    refine spanIn_subset_spanIn_of_subset ?_ (coeff_subst_mem_spanIn_coeff_degree_le FC.seriesExpansion_exists c' hc' (τA f) m d' hd')
    rintro z ⟨e', he', rfl⟩
    rw [hS R hR] at hf
    exact coeff_mem_spanIn_taylorCoeffsUpToDegree τA hkAR S m f hf e' he'
  have h2 : ∀ m, spanIn R (taylorCoeffsUpToDegree (⇑τA) S m) ⊆ spanIn R (taylorCoeffsUpToDegree (⇑τR) (pullback F.X J R) m) := by
    intro m
    refine spanIn_subset_spanIn_of_subset ?_
    rintro x ⟨g, hg, d', hd', rfl⟩
    rw [hrel]
    refine spanIn_mono ?_ (coeff_subst_mem_spanIn_coeff_degree_le FC.seriesExpansion_exists cc hcc.1 (τR g) m d' hd')
    rintro z ⟨e', he', rfl⟩
    refine ⟨g, ?_, e', he', rfl⟩
    rw [hS R hR]; exact Submodule.subset_span hg
  refine ⟨CR, τR, h0R, hTR, fun m => ?_⟩
  refine (h1 m).trans (spanIn_subset_spanIn_of_subset ?_ |>.trans (h2 D))
  intro x hx
  have := hD m (Submodule.subset_span hx)
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.NormalizedBlowupCharts.spanIn_subset_spanIn_of_le hAR _ this

end TaylorCoeffSpans
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
