import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AwayCharts
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AwayLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension TopologicalSpace
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_trans {O R R' : Subalgebra k K} (h1 : Dominates O R) (h2 : Dominates R R') : Dominates O R' :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isOpen_setOf_mem_localizationAt (A : Subalgebra k K) (z : K) :
    IsOpen {q : PrimeSpectrum A | z ∈ localizationAt A q.asIdeal} := by
  refine isOpen_iff_forall_mem_open.2 fun q hq => ?_
  obtain ⟨a, b, hb, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AwayLocalization.mem_localizationAt_iff q.isPrime).1 hq
  refine ⟨(PrimeSpectrum.basicOpen b : Set (PrimeSpectrum A)), fun q' hq' => ?_,
    PrimeSpectrum.isOpen_basicOpen, (PrimeSpectrum.mem_basicOpen b q).2 hb⟩
  exact (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AwayLocalization.mem_localizationAt_iff q'.isPrime).2 ⟨a, b, (PrimeSpectrum.mem_basicOpen b q').1 hq', e⟩

theorem isOpen_setOf_le_localizationAt (A B : Subalgebra k K) (hB : B.FG) :
    IsOpen {q : PrimeSpectrum A | B ≤ localizationAt A q.asIdeal} := by
  obtain ⟨t, rfl⟩ := hB
  have : {q : PrimeSpectrum A | Algebra.adjoin k (t : Set K) ≤ localizationAt A q.asIdeal} =
      ⋂ z ∈ t, {q : PrimeSpectrum A | z ∈ localizationAt A q.asIdeal} := by
    ext q; simp [Algebra.adjoin_le_iff, Set.subset_def]
  rw [this]
  exact isOpen_biInter_finset fun z _ => isOpen_setOf_mem_localizationAt A z

theorem exists_finset_le_of_mem_spec (A : Subalgebra k K) [IsNoetherianRing A] (Zs : Set (Subalgebra k K))
    (U : Subalgebra k K → Subalgebra k K) (hU : ∀ x ∈ Zs, (U x).FG ∧ U x ≤ x) :
    ∃ t : Finset (Subalgebra k K), (∀ y ∈ t, y ∈ Zs) ∧ ∀ x ∈ Zs, x ∈ spec A → ∃ y ∈ t, U y ≤ x := by
  classical
  let S : Set (PrimeSpectrum A) := {q | localizationAt A q.asIdeal ∈ Zs}
  have hc : IsCompact S := NoetherianSpace.isCompact S
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover
    (fun y : Zs => {q : PrimeSpectrum A | U y ≤ localizationAt A q.asIdeal})
    (fun y => isOpen_setOf_le_localizationAt A _ (hU y y.2).1) (fun q hq => Set.mem_iUnion.2 ⟨⟨_, hq⟩, (hU _ hq).2⟩)
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro y hy
    obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 hy
    exact y'.2
  · rintro x hx ⟨p, hp, rfl⟩
    have hq : (⟨p, hp⟩ : PrimeSpectrum A) ∈ S := hx
    obtain ⟨y, hy, hle⟩ := Set.mem_iUnion₂.1 (ht hq)
    exact ⟨y, Finset.mem_image_of_mem _ hy, hle⟩

variable [FaithfulSMul k K]

theorem mem_spec_of_le_of_spec_subset (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {X : PointSpace k K} (hX : IsNormalVariety X) {x B : Subalgebra k K}
    (hx : x ∈ X) (hBX : spec B ⊆ X) (hle : B ≤ x) : x ∈ spec B := by
  obtain ⟨⟨s, -, -, hsc, hXe⟩, hsep⟩ := hX
  have hxs : x ∈ ⋃ A ∈ s, spec A := by rw [← hXe]; exact hx
  obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.1 hxs
  have hloc : IsLocalSubalgebra x := (hB.pt ⟨A, hsc A hA, hxA⟩).1
  obtain ⟨R, ⟨hR, hdom⟩, -⟩ := hB.centre hloc hle
  obtain ⟨O, hO, hOx⟩ := hB.val_ex hloc
  have e := hsep x hx R (hBX hR) O hO hOx (dominates_trans hOx hdom)
  rw [e]; exact hR

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AwayLocalization
