import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PrimeSpanOfParameters
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FiberPoint
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset_of_subset_spanIn {R0 R1 : Subalgebra k K} (h : R0 ≤ R1) {S0 S1 : Set K} (hS : S0 ⊆ spanIn R1 S1) :
    spanIn R0 S0 ⊆ spanIn R1 S1 := by
  intro z hz
  unfold spanIn at hz hS ⊢
  induction hz using Submodule.span_induction with
  | mem s hs => exact hS hs
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha =>
    have : ((⟨(r : K), h r.2⟩ : R1) • a) ∈ Submodule.span R1 S1 := Submodule.smul_mem _ _ ha
    simpa [Subalgebra.smul_def] using this

theorem spanIn_mono {R0 R1 : Subalgebra k K} (h : R0 ≤ R1) {S0 S1 : Set K} (hS : S0 ⊆ S1) :
    spanIn R0 S0 ⊆ spanIn R1 S1 :=
  spanIn_subset_of_subset_spanIn h (fun s hs => by unfold spanIn; exact Submodule.subset_span (hS hs))

end

section
variable {Λ : Type u} [CommRing Λ]

variable {K K' : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K']

theorem pullToExtension_subset_of_le {X : PointSpace Λ K} {J : IdealSheaf Λ K} (hJ : ∀ R0 R1 : Subalgebra Λ K, R0 ≤ R1 → J R0 ⊆ J R1)
    {η : Subalgebra Λ K} (hη : η ∈ X) {ξ R' : Subalgebra Λ K'} (hdown : comapBase (K := K) ξ = η) (hle : R' ≤ ξ) :
    pullToExtension X J R' ⊆ pullToExtension X J ξ := by
  apply spanIn_subset_of_subset_spanIn hle
  rintro _ ⟨g, ⟨R0, hR0, hdom, hg⟩, rfl⟩
  unfold spanIn
  refine Submodule.subset_span ⟨g, ⟨η, hη, by rw [hdown]; exact ⟨le_rfl, fun _ h => h⟩, ?_⟩, rfl⟩
  refine hJ R0 η (fun z hz => ?_) hg
  rw [← hdown]
  exact hle (hdom.1 hz)

end

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_of_mem_boundaryMonoid {j : ℕ} (F : EquivariantBoundaryVariety k K j) {x ξ R : Subalgebra k K} (hR : R ∈ F.X) (hdom : Dominates x R)
    (hξ : ξ ∈ F.X) (hoff : (1 : K) ∈ F.π ξ) (hxξ : x ≤ ξ) {m : K} (hm : m ∈ boundaryMonoid (pullback F.X F.π) x) : IsUnitIn ξ m := by
  have hRξ : R ≤ ξ := hdom.1.trans hxξ
  have hξR : ξ ∈ spec R := ImagePointLocalRing.mem_spec_of_le F.var hR hξ hRξ
  obtain ⟨A, hA, hRA, hAX⟩ := ImagePointLocalRing.exists_isNormalAffineChart_mem_spec F.var hR
  have hξA : ξ ∈ spec A := NormalAffineChart.mem_spec_trans hRA hξR
  obtain ⟨S, -, hSA, -, hSπ⟩ := F.idl A hA hAX
  have hAξ : A ≤ ξ := NormalAffineChart.le_of_mem_spec hξA
  have hloc : IsLocalSubalgebra ξ := (NormalAffineChart.mem_spec_iff.1 hξA).1
  have h1 : (1 : K) ∈ spanIn ξ S := by rw [← hSπ ξ hξA]; exact hoff
  obtain ⟨s, hsS, hsu⟩ : ∃ s ∈ S, IsUnitIn ξ s := by
    by_contra hno
    push Not at hno
    have hsub : spanIn ξ S ⊆ nonUnitsIn ξ := by
      rw [← NormalAffineChart.spanIn_nonUnitsIn_eq hloc]
      exact spanIn_mono le_rfl (fun s hs => ⟨hAξ (hSA hs), hno s hs⟩)
    exact (hsub h1).2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  have hsπR : s ∈ F.π R := by rw [hSπ R hRA]; unfold spanIn; exact Submodule.subset_span hsS
  have hspull : s ∈ pullback F.X F.π x := by
    unfold pullback spanIn; exact Submodule.subset_span ⟨R, hR, hdom, hsπR⟩
  obtain ⟨-, n, hn⟩ := hm.2.2 hspull
  unfold spanIn at hn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hn
  obtain ⟨t, ht⟩ := hn
  have ht' : (t : K) * m = s ^ n := by rw [← ht, Subalgebra.smul_def, smul_eq_mul]
  have hsn : s ^ n ≠ 0 := pow_ne_zero _ hsu.2.1
  refine ⟨hxξ hm.1, hm.2.1, ?_⟩
  have h1' : (t : K) * (s ^ n)⁻¹ * m = 1 := by rw [mul_right_comm, ht', mul_inv_cancel₀ hsn]
  rw [← eq_inv_of_mul_eq_one_left h1']
  exact mul_mem (hxξ t.2) (by rw [← inv_pow]; exact pow_mem hsu.2.2 n)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals
