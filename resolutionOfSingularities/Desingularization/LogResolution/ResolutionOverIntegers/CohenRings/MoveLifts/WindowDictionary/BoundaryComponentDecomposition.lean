import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
namespace BoundaryComponentGluing

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

def boundary {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K) : PointSpace k K :=
  {R | R ∈ V ∧ (1 : K) ∉ pullback F.X F.π R}

def withoutOtherPieces {n : ℕ} (V : PointSpace k K) (C : Fin n → PointSpace k K) (i : Fin n) : PointSpace k K :=
  {R | R ∈ V ∧ ∀ i', i' ≠ i → R ∉ C i'}

def gluedIdeal {n : ℕ} (C : Fin n → PointSpace k K) (J : Fin n → IdealSheaf k K) : IdealSheaf k K :=
  fun R => {f | f ∈ R ∧ ∀ i, R ∈ C i → f ∈ J i R}

def IsBoundaryComponentDecomposition {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K) {n : ℕ} (C : Fin n → PointSpace k K) : Prop :=
  (∀ i, C i ⊆ boundary F V) ∧ (∀ R ∈ boundary F V, ∃ i, R ∈ C i) ∧ (∀ i i', i ≠ i' → Disjoint (C i) (C i')) ∧
  ∀ i, IsOpenSubspace (withoutOtherPieces V C i) V ∧ F.G.IsCoveredByHomogeneousCharts (withoutOtherPieces V C i) ∧ IsBoundaryNonemptyConnected F (withoutOtherPieces V C i)
end

end BoundaryComponentGluing

def ExistsBoundaryComponentDecomposition (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j)
  (W V : PointSpace k K), F.IsBlowupModel W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V →
  ∃ (n : ℕ) (C : Fin n → PointSpace k K), BoundaryComponentGluing.IsBoundaryComponentDecomposition F V C

namespace BoundaryComponentGluing

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun _ hx => hS hx) R.zero_mem
    (fun x y _ _ hx hy => R.add_mem hx hy) (fun a _ _ hx => ?_) hx
  rw [Algebra.smul_def]; exact R.mul_mem a.2 hx

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h; exact le_localizationAt A p

theorem isOpenSubspace_self {V W : PointSpace k K} (h : IsOpenSubspace V W) : IsOpenSubspace V V := ⟨subset_rfl, h.2⟩

theorem isOpenSubspace_trans {V' V W : PointSpace k K} (h' : IsOpenSubspace V' V) (h : IsOpenSubspace V W) : IsOpenSubspace V' W :=
  ⟨h'.1.trans h.1, h'.2⟩

theorem apply_subset_of_isCoherentIdeal {W W' : PointSpace k K} {J : IdealSheaf k K} (hWo : IsOpenSubspace W W') (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨A, hA, hRA, hsub⟩ := hWo.2 R hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A hA hsub
  rw [hJS _ hRA]
  exact spanIn_subset (fun x hx => le_of_mem_spec hRA (hSA hx))

theorem mem_spanIn_one_of_mem {R : Subalgebra k K} {x : K} (hx : x ∈ R) : x ∈ spanIn R {1} := by
  have : (⟨x, hx⟩ : R) • (1 : K) ∈ Submodule.span R ({1} : Set K) :=
    Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have h2 : x ∈ Submodule.span R ({1} : Set K) := by simpa [Algebra.smul_def] using this
  exact h2

theorem spanIn_one (R : Subalgebra k K) : spanIn R {1} = (R : Set K) :=
  Set.Subset.antisymm (spanIn_subset (by simp [R.one_mem])) (fun _ hx => mem_spanIn_one_of_mem hx)

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn; rw [Submodule.span_eq]

theorem eq_top_of_isCosupportedIn_of_one_mem {W W' : PointSpace k K} {J π : IdealSheaf k K} (hWo : IsOpenSubspace W W') (hJ : IsCoherentIdeal W J)
    (hc : IsCosupportedIn W J π) {R : Subalgebra k K} (hR : R ∈ W) (h1 : (1 : K) ∈ π R) : J R = (R : Set K) := by
  obtain ⟨A, hA, hRA, hsub⟩ := hWo.2 R hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A hA hsub
  obtain ⟨-, m, hm⟩ := hc R hR h1
  rw [one_pow, hJS _ hRA, spanIn_spanIn] at hm
  refine Set.Subset.antisymm (apply_subset_of_isCoherentIdeal hWo hJ hR) (fun x hx => ?_)
  rw [hJS _ hRA]
  have : (⟨x, hx⟩ : R) • (1 : K) ∈ Submodule.span R S := Submodule.smul_mem _ _ hm
  have h2 : x ∈ Submodule.span R S := by simpa [Algebra.smul_def] using this
  exact h2

end
end BoundaryComponentGluing
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def BallRestrictsToOpen (Vp : PerfectCompleteValuation p O) {mt : ℕ} (tt : Fin mt → k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) : Prop :=
  ∀ W V V' : PointSpace k K, MonicPolynomialsHaveRoots Vp → F.IsBlowupModel W → IsOpenSubspace V W → IsOpenSubspace V' V →
  (∀ R ∈ V', IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) → ∀ P ∈ boundaryPoints (Vp := Vp) (t := tt) F V', ∀ (Q : UntiltPoint Vp k K tt) (r : NNReal)
  (strict : Bool), r < 1 → InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id k K) P Q r strict →
  InBall (p := p) (π := pullback F.X F.π) (U := V') (AlgHom.id k K) P Q r strict
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
