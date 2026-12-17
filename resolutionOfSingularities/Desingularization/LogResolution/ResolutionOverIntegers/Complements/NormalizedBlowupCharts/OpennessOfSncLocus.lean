import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.RadicalSnc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def spanIdeal (R : Subalgebra k K) (T : Set K) : Ideal R :=
  (Submodule.span R T).comap (Algebra.linearMap R K)

theorem mem_spanIdeal {R : Subalgebra k K} {T : Set K} (x : R) : x ∈ spanIdeal R T ↔ (x : K) ∈ Submodule.span R T :=
  Iff.rfl

theorem mem_radicalIn_iff {R : Subalgebra k K} {T : Set K} {f : K} :
    f ∈ radicalIn R T ↔ ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ (spanIdeal R T).radical := by
  have e : ∀ (h : f ∈ R) (n : ℕ), (((⟨f, h⟩ : R) ^ n : R) : K) = f ^ n := fun h n => by simp
  constructor
  · rintro ⟨h, n, hn⟩
    refine ⟨h, n, ?_⟩
    rw [mem_spanIdeal, e]
    exact hn
  · rintro ⟨h, n, hn⟩
    refine ⟨h, n, ?_⟩
    rw [mem_spanIdeal, e] at hn
    exact hn

theorem subset_radicalIn {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : S ⊆ radicalIn R S :=
  fun f hf => ⟨h hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

theorem radicalIn_subset_radicalIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ radicalIn R T) : radicalIn R S ⊆ radicalIn R T := by
  have key : ∀ x ∈ Submodule.span R S, ∃ hx : x ∈ R, (⟨x, hx⟩ : R) ∈ (spanIdeal R T).radical := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact mem_radicalIn_iff.1 (h hy)
    | zero => exact ⟨R.zero_mem, (spanIdeal R T).radical.zero_mem⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨hz1, hz2⟩ := hz
      exact ⟨R.add_mem hy1 hz1, (spanIdeal R T).radical.add_mem hy2 hz2⟩
    | smul a y _ hy =>
      obtain ⟨hy1, hy2⟩ := hy
      have hm : a • y = (a : K) * y := rfl
      refine ⟨hm ▸ R.mul_mem a.2 hy1, ?_⟩
      have := (spanIdeal R T).radical.mul_mem_left a hy2
      convert this using 1
  rintro f ⟨hf, n, hn⟩
  obtain ⟨_, m, hm⟩ := key _ hn
  refine mem_radicalIn_iff.2 ⟨hf, n * m, ?_⟩
  rw [pow_mul]
  convert hm using 2

def ofRadicalEq {R : Subalgebra k K} {S S' : Set K} (C : LogCoordinates R S) (hS : S ⊆ R) (he : radicalIn R S = radicalIn R S') :
    LogCoordinates R S' :=
  { C with
    mono := fun m hm hm0 hS' => C.mono m hm hm0 (fun x hx => by
      have hx' : x ∈ radicalIn R S := subset_radicalIn hS hx
      rw [he] at hx'
      exact radicalIn_subset_radicalIn hS' hx')
    bdry := by
      obtain ⟨a₀, ha, hb, hr⟩ := C.bdry
      exact ⟨a₀, ha, hb, he.symm.trans hr⟩ }

theorem isSncAt_of_radicalIn_eq {R : Subalgebra k K} {π π' : IdealSheaf k K} (h : IsSncAt π R) (hS : π R ⊆ R)
    (he : radicalIn R (π R) = radicalIn R (π' R)) : IsSncAt π' R := by
  obtain ⟨C, hC⟩ := h
  exact ⟨ofRadicalEq C hS he, hC⟩

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.RadicalSnc
