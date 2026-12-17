import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OrderFunction
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

def idealOfSpan (R : Subalgebra k K) (S : Set K) : Ideal R := (Submodule.span R S).comap (Algebra.linearMap R K)

theorem mem_idealOfSpan_iff {R : Subalgebra k K} {S : Set K} (x : R) : x ∈ idealOfSpan R S ↔ (x : K) ∈ spanIn R S := Iff.rfl

theorem mem_radicalIn_iff {R : Subalgebra k K} {S : Set K} {f : K} :
    f ∈ radicalIn R S ↔ ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ (idealOfSpan R S).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩
    exact ⟨hf, n, by rw [mem_idealOfSpan_iff]; simpa using hn⟩
  · rintro ⟨hf, n, hn⟩
    exact ⟨hf, n, by rw [mem_idealOfSpan_iff] at hn; simpa using hn⟩

theorem spanIn_radicalIn_subset (R : Subalgebra k K) (S : Set K) : spanIn R (radicalIn R S) ⊆ radicalIn R S := by
  intro f hf
  change f ∈ Submodule.span R (radicalIn R S) at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
      refine mem_radicalIn_iff.2 ⟨R.zero_mem, ?_⟩
      have e : ((⟨0, R.zero_mem⟩ : R)) = 0 := rfl
      rw [e]
      exact Ideal.zero_mem _
  | add x y _ _ hx hy =>
      obtain ⟨hx', hx''⟩ := mem_radicalIn_iff.1 hx
      obtain ⟨hy', hy''⟩ := mem_radicalIn_iff.1 hy
      refine mem_radicalIn_iff.2 ⟨R.add_mem hx' hy', ?_⟩
      have e : (⟨x + y, R.add_mem hx' hy'⟩ : R) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
      rw [e]
      exact Ideal.add_mem _ hx'' hy''
  | smul a x _ hx =>
      obtain ⟨hx', hx''⟩ := mem_radicalIn_iff.1 hx
      have hm : a • x ∈ R := by
        rw [Subalgebra.smul_def]
        exact R.mul_mem a.2 hx'
      refine mem_radicalIn_iff.2 ⟨hm, ?_⟩
      have e : (⟨a • x, hm⟩ : R) = a * ⟨x, hx'⟩ := by
        ext
        simp [Subalgebra.smul_def]
      rw [e]
      exact Ideal.mul_mem_left _ _ hx''

theorem spanIn_radicalIn (R : Subalgebra k K) (S : Set K) : spanIn R (radicalIn R S) = radicalIn R S :=
  Set.Subset.antisymm (spanIn_radicalIn_subset R S) (fun _ hx => Submodule.subset_span hx)

theorem radicalIn_subset {R : Subalgebra k K} {S : Set K} : radicalIn R S ⊆ R := fun _ hf => hf.1

theorem radicalIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : radicalIn R S ⊆ radicalIn R T :=
  fun _ ⟨hf, n, hn⟩ => ⟨hf, n, Submodule.span_mono h hn⟩

theorem subset_radicalIn {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : S ⊆ radicalIn R S :=
  fun f hf => ⟨h hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

theorem radicalIn_spanIn (R : Subalgebra k K) (S : Set K) : radicalIn R (spanIn R S) = radicalIn R S := by
  have e : spanIn R (spanIn R S) = spanIn R S := by
    unfold spanIn
    rw [Submodule.span_eq]
  unfold radicalIn
  rw [e]

theorem radicalIn_idem (R : Subalgebra k K) (S : Set K) : radicalIn R (radicalIn R S) = radicalIn R S := by
  apply Set.Subset.antisymm
  · rintro f ⟨hf, n, hn⟩
    rw [spanIn_radicalIn] at hn
    obtain ⟨-, m, hm⟩ := hn
    exact ⟨hf, n * m, by rw [pow_mul]; exact hm⟩
  · exact subset_radicalIn radicalIn_subset

theorem radicalIn_subset_radicalIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : radicalIn R S ⊆ radicalIn R' S :=
  fun _ ⟨hf, n, hn⟩ => ⟨h hf, n, OrderLattice.spanIn_mono_subalgebra h hn⟩

theorem subset_radicalIn_of_radicalIn_eq {R : Subalgebra k K} {A B T : Set K} (hB : B ⊆ R) (h : radicalIn R A = radicalIn R B)
    (hA : A ⊆ radicalIn R T) : B ⊆ radicalIn R T := by
  intro f hf
  have h1 : f ∈ radicalIn R A := h ▸ subset_radicalIn hB hf
  have h2 := radicalIn_mono (R := R) hA h1
  rwa [radicalIn_idem] at h2

def logCoordOfRadicalEq {R : Subalgebra k K} {A B : Set K} (hA : A ⊆ R) (h : radicalIn R A = radicalIn R B)
    (C : LogCoordinates R A) : LogCoordinates R B :=
  { C with
    mono := fun m hm hm0 hBm => C.mono m hm hm0 (subset_radicalIn_of_radicalIn_eq hA h.symm hBm)
    bdry := by
      obtain ⟨a₀, ha, hn, hr⟩ := C.bdry
      exact ⟨a₀, ha, hn, by rw [← h]; exact hr⟩ }

theorem isLogRegular_of_radicalIn_eq {π π' : IdealSheaf k K} {R : Subalgebra k K} (hA : π R ⊆ R) (h : radicalIn R (π R) = radicalIn R (π' R))
    (hg : IsLogRegular π R) : IsLogRegular π' R := ⟨logCoordOfRadicalEq hA h hg.some⟩

theorem isSncAt_of_radicalIn_eq {π π' : IdealSheaf k K} {R : Subalgebra k K} (hA : π R ⊆ R) (h : radicalIn R (π R) = radicalIn R (π' R))
    (hs : IsSncAt π R) : IsSncAt π' R := by
  obtain ⟨C, hC⟩ := hs
  exact ⟨logCoordOfRadicalEq hA h C, hC⟩

theorem boundaryMonoid_eq_of_radicalIn_eq {π π' : IdealSheaf k K} {R : Subalgebra k K} (hA : π R ⊆ R) (hB : π' R ⊆ R)
    (h : radicalIn R (π R) = radicalIn R (π' R)) : boundaryMonoid π R = boundaryMonoid π' R := by
  ext m
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, subset_radicalIn_of_radicalIn_eq hB h c⟩, fun ⟨a, b, c⟩ => ⟨a, b, subset_radicalIn_of_radicalIn_eq hA h.symm c⟩⟩

theorem isMonomialIdealAt_of_radicalIn_eq {π π' J : IdealSheaf k K} {R : Subalgebra k K} (hA : π R ⊆ R) (hB : π' R ⊆ R)
    (h : radicalIn R (π R) = radicalIn R (π' R)) (hm : IsMonomialIdealAt π J R) : IsMonomialIdealAt π' J R := by
  unfold IsMonomialIdealAt at *
  rw [← boundaryMonoid_eq_of_radicalIn_eq hA hB h]
  exact hm

theorem radicalIn_spanIn_radicalIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {I : Set K} (hI : I ⊆ R) :
    radicalIn R' (spanIn R' (radicalIn R I)) = radicalIn R' (spanIn R' I) := by
  rw [radicalIn_spanIn, radicalIn_spanIn]
  apply Set.Subset.antisymm
  · have e := radicalIn_mono (R := R') (radicalIn_subset_radicalIn_of_le (S := I) h)
    rwa [radicalIn_idem] at e
  · exact radicalIn_mono (subset_radicalIn hI)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization
