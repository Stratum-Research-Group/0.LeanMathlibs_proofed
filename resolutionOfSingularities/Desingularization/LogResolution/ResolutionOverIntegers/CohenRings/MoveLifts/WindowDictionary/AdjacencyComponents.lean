import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryComponentDecomposition
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase

universe u

namespace ComponentAdjacency

variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.Adjacent (Z : PointSpace k K) (R R' : Subalgebra k K) : Prop := R ∈ Z ∧ R' ∈ Z ∧ R ≤ R'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.adjacencyClass (Z : PointSpace k K) (R : Subalgebra k K) : PointSpace k K := {R' | Relation.EqvGen (Adjacent Z) R R'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.mem_iff_of_eqvGen {Z : PointSpace k K} {R R' : Subalgebra k K} (h : Relation.EqvGen (Adjacent Z) R R') :
    (R ∈ Z ↔ R' ∈ Z) := by
  induction h with
  | rel x y h => exact iff_of_true h.1 h.2.1
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.component_eq_of_eqvGen {Z : PointSpace k K} {R R' : Subalgebra k K} (h : Relation.EqvGen (Adjacent Z) R R') :
    adjacencyClass Z R = adjacencyClass Z R' := by
  ext x
  constructor
  · intro hx
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hx
  · intro hx
    exact Relation.EqvGen.trans _ _ _ h hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.component_eq_of_mem {Z : PointSpace k K} {R x : Subalgebra k K} (hx : x ∈ adjacencyClass Z R) : adjacencyClass Z R = adjacencyClass Z x :=
  component_eq_of_eqvGen hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.mem_component_self (Z : PointSpace k K) (R : Subalgebra k K) : R ∈ adjacencyClass Z R := Relation.EqvGen.refl R

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.component_subset {Z : PointSpace k K} {R : Subalgebra k K} (hR : R ∈ Z) : adjacencyClass Z R ⊆ Z := fun _ hx =>
  (mem_iff_of_eqvGen hx).1 hR

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.iff_of_eqvGen_of_mem_component {Z : PointSpace k K} {R₀ : Subalgebra k K} (P : Subalgebra k K → Prop)
    (hP : ∀ R ∈ adjacencyClass Z R₀, ∀ R' ∈ adjacencyClass Z R₀, R ≤ R' → (P R ↔ P R')) {x y : Subalgebra k K}
    (h : Relation.EqvGen (Adjacent Z) x y) : x ∈ adjacencyClass Z R₀ → (P x ↔ P y) := by
  induction h with
  | rel x y h =>
    intro hx
    exact hP x hx y (Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.rel _ _ h)) h.2.2
  | refl x => exact fun _ => Iff.rfl
  | symm x y h ih =>
    intro hy
    have hx : x ∈ adjacencyClass Z R₀ := Relation.EqvGen.trans _ _ _ hy (Relation.EqvGen.symm _ _ h)
    exact (ih hx).symm
  | trans x y z h1 _ ih1 ih2 =>
    intro hx
    have hy : y ∈ adjacencyClass Z R₀ := Relation.EqvGen.trans _ _ _ hx h1
    exact (ih1 hx).trans (ih2 hy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ComponentAdjacency.exists_finite_chain_components (Z : PointSpace k K) (E : Set (Subalgebra k K)) (hE : E.Finite)
    (hgen : ∀ R ∈ Z, ∃ η ∈ E, η ∈ Z ∧ R ≤ η) :
    ∃ (n : ℕ) (C : Fin n → PointSpace k K), (∀ i, C i ⊆ Z) ∧ (∀ R ∈ Z, ∃ i, R ∈ C i) ∧
      (∀ i i', i ≠ i' → Disjoint (C i) (C i')) ∧ (∀ i, (C i).Nonempty) ∧
      (∀ i, ∀ R ∈ C i, ∀ R' ∈ Z, (R ≤ R' ∨ R' ≤ R) → R' ∈ C i) ∧
      (∀ i (P : Subalgebra k K → Prop), (∀ R ∈ C i, ∀ R' ∈ C i, R ≤ R' → (P R ↔ P R')) →
        ∀ R ∈ C i, ∀ R' ∈ C i, P R → P R') := by
  classical
  let 𝒞 : Set (PointSpace k K) := {c | ∃ R ∈ Z, c = adjacencyClass Z R}
  have hfin : 𝒞.Finite := by
    refine (hE.image (adjacencyClass Z)).subset ?_
    rintro c ⟨R, hR, rfl⟩
    obtain ⟨η, hη, hηZ, hle⟩ := hgen R hR
    exact ⟨η, hη, component_eq_of_eqvGen (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hR, hηZ, hle⟩))⟩
  have : Finite 𝒞 := hfin.to_subtype
  let e := Finite.equivFin 𝒞
  have hC : ∀ i, ∃ R ∈ Z, (e.symm i).1 = adjacencyClass Z R := fun i => (e.symm i).2
  refine ⟨Nat.card 𝒞, fun i => (e.symm i).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨R, hR, h⟩ := hC i
    show (e.symm i).1 ⊆ Z
    rw [h]
    exact component_subset hR
  · intro R hR
    refine ⟨e ⟨adjacencyClass Z R, R, hR, rfl⟩, ?_⟩
    show R ∈ (e.symm (e ⟨adjacencyClass Z R, R, hR, rfl⟩)).1
    rw [Equiv.symm_apply_apply]
    exact mem_component_self Z R
  · intro i i' hii'
    refine Set.disjoint_left.2 fun x hx hx' => hii' ?_
    obtain ⟨R, -, h⟩ := hC i
    obtain ⟨R', -, h'⟩ := hC i'
    have hx1 : x ∈ adjacencyClass Z R := by rw [← h]; exact hx
    have hx2 : x ∈ adjacencyClass Z R' := by rw [← h']; exact hx'
    have : e.symm i = e.symm i' :=
      Subtype.ext (by rw [h, h', component_eq_of_mem hx1, component_eq_of_mem hx2])
    exact e.symm.injective this
  · intro i
    obtain ⟨R, -, h⟩ := hC i
    exact ⟨R, by show R ∈ (e.symm i).1; rw [h]; exact mem_component_self Z R⟩
  · intro i R hR R' hR' hle
    obtain ⟨R₀, hR₀, h⟩ := hC i
    show R' ∈ (e.symm i).1
    have hR1 : R ∈ adjacencyClass Z R₀ := by rw [← h]; exact hR
    have hRZ : R ∈ Z := component_subset hR₀ hR1
    rw [h]
    rcases hle with hle | hle
    · exact Relation.EqvGen.trans _ _ _ hR1 (Relation.EqvGen.rel _ _ ⟨hRZ, hR', hle⟩)
    · exact Relation.EqvGen.trans _ _ _ hR1
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hR', hRZ, hle⟩))
  · intro i P hP R hR R' hR' hPR
    obtain ⟨R₀, -, h⟩ := hC i
    have hR1 : R ∈ adjacencyClass Z R₀ := by rw [← h]; exact hR
    have hR2 : R' ∈ adjacencyClass Z R₀ := by rw [← h]; exact hR'
    have hP' : ∀ x ∈ adjacencyClass Z R₀, ∀ y ∈ adjacencyClass Z R₀, x ≤ y → (P x ↔ P y) := by
      intro x hx y hy hxy
      exact hP x (by show x ∈ (e.symm i).1; rw [h]; exact hx)
        y (by show y ∈ (e.symm i).1; rw [h]; exact hy) hxy
    have hRR' : Relation.EqvGen (Adjacent Z) R R' :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hR1) hR2
    exact (iff_of_eqvGen_of_mem_component P hP' hRR' hR1).1 hPR

end ComponentAdjacency

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
