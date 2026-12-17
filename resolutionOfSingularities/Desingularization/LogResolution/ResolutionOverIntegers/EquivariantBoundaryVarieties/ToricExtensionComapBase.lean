import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem add_mem_radicalIn {R : Subalgebra k K} {I : Set K} {x y : K} (hx : x ∈ radicalIn R I) (hy : y ∈ radicalIn R I) :
    x + y ∈ radicalIn R I := by
  obtain ⟨hxR, m, hm⟩ := hx
  obtain ⟨hyR, n, hn⟩ := hy
  let Isub : Ideal R := (Submodule.span R I).comap (Algebra.linearMap R K)
  have hx' : (⟨x, hxR⟩ : R) ∈ Isub.radical := ⟨m, by
    show Algebra.linearMap R K (⟨x, hxR⟩ ^ m) ∈ Submodule.span R I
    simpa [spanIn] using hm⟩
  have hy' : (⟨y, hyR⟩ : R) ∈ Isub.radical := ⟨n, by
    show Algebra.linearMap R K (⟨y, hyR⟩ ^ n) ∈ Submodule.span R I
    simpa [spanIn] using hn⟩
  obtain ⟨N, hN⟩ := Isub.radical.add_mem hx' hy'
  refine ⟨R.add_mem hxR hyR, N, ?_⟩
  have hN' : Algebra.linearMap R K ((⟨x, hxR⟩ + ⟨y, hyR⟩ : R) ^ N) ∈ Submodule.span R I := hN
  simpa [spanIn] using hN'

theorem mul_mem_radicalIn {R : Subalgebra k K} {I : Set K} {x r : K} (hr : r ∈ R) (hx : x ∈ radicalIn R I) :
    r * x ∈ radicalIn R I := by
  obtain ⟨hxR, n, hn⟩ := hx
  refine ⟨R.mul_mem hr hxR, n, ?_⟩
  have h2 : ((⟨r, hr⟩ : R) ^ n) • (x ^ n) ∈ Submodule.span R I := Submodule.smul_mem _ _ hn
  have h3 : ((⟨r, hr⟩ : R) ^ n) • (x ^ n) = (r * x) ^ n := by
    rw [Subalgebra.smul_def, mul_pow]; simp
  show (r * x) ^ n ∈ Submodule.span R I
  rw [← h3]
  exact h2

theorem zero_mem_radicalIn {R : Subalgebra k K} {I : Set K} : (0 : K) ∈ radicalIn R I :=
  ⟨R.zero_mem, 1, by simp [spanIn]⟩

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {I T : Set K} (h : T ⊆ radicalIn R I) : spanIn R T ⊆ radicalIn R I := by
  intro x hx
  have hx' : x ∈ Submodule.span R T := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact zero_mem_radicalIn
  | add a b _ _ ha hb => exact add_mem_radicalIn ha hb
  | smul r a _ ha =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact mul_mem_radicalIn r.2 ha

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem le_normalization (A : Subalgebra k K) : A ≤ normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  have hx' : x = algebraMap A K ⟨x, hx⟩ := rfl
  rw [hx']
  exact isIntegral_algebraMap
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem algebraMap_mem_spanIn_image {R : Subalgebra k K} {R' : Subalgebra k K'} (hle : ∀ a ∈ R, algebraMap K K' a ∈ R') {S : Set K}
    {x : K} (hx : x ∈ spanIn R S) : algebraMap K K' x ∈ spanIn R' (algebraMap K K' '' S) := by
  have hx' : x ∈ Submodule.span R S := hx
  show algebraMap K K' x ∈ Submodule.span R' (algebraMap K K' '' S)
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add a b _ _ ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
      have hs : algebraMap K K' (r • a) = (⟨algebraMap K K' r, hle r r.2⟩ : R') • algebraMap K K' a := by
        simp only [Subalgebra.smul_def, smul_eq_mul, map_mul]
      rw [hs]
      exact Submodule.smul_mem _ _ ha

theorem generator_mem_of_mem_cube {X : PointSpace k K} {π : IdealSheaf k K} {c₀ : ℕ} {μ : K'} {R' : Subalgebra k K'}
    (h : R' ∈ cube X π c₀ μ) : μ ∈ R' := by
  obtain ⟨⟨R'', hR'', _, _, _, _, _, _, hdom⟩, _⟩ := h
  obtain ⟨A, _, _, hA⟩ := hR''
  apply hdom.1
  apply le_of_mem_spec hA
  exact Algebra.subset_adjoin (Or.inr rfl)
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension
