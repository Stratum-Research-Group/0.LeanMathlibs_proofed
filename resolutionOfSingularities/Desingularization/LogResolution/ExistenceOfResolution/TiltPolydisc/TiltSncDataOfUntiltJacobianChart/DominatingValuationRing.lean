import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CenteredEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Mathlib.RingTheory.Valuation.LocalSubring
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.DominatingValuationRing
section
section
open IsLocalRing
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.isLocalRing_of_center (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K) (R : Subalgebra k K) (h : w.IsCentredAt R) : IsLocalRing R := by
  have hnu : ∀ a : R, a ∈ nonunits R ↔ w.v (a : K) < 1 := fun a => by
    rw [mem_nonunits_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.isUnit_iff_inv_mem, (h.2 a a.2).2]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn, a.2, true_and]
  refine IsLocalRing.of_nonunits_add (fun a b ha hb => ?_)
  rw [hnu] at ha hb ⊢
  rw [Subalgebra.coe_add]
  exact lt_of_le_of_lt (w.add _ (h.1 a.2) _ (h.1 b.2)) (max_lt ha hb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.exists_dominating_valuation_ring (R : Subalgebra k K) [IsLocalRing R] :
    ∃ O' : Subalgebra k K, (∀ x : K, x ∈ O' ∨ x⁻¹ ∈ O') ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates O' R := by
  haveI : IsLocalRing R.toSubring := ‹IsLocalRing R›
  obtain ⟨B, hle, hloc⟩ := (LocalSubring.mk R.toSubring).exists_le_valuationSubring
  let O' : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun c => hle (R.algebraMap_mem c) }
  refine ⟨O', fun x => B.mem_or_inv_mem x, fun x hx => hle hx, ?_⟩
  rintro f ⟨hfR, hfU⟩
  refine ⟨hle hfR, fun ⟨_, hf0, hfi⟩ => hfU ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfR⟩) :=
    IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  have := hloc.map_nonunit _ hu
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.isUnit_iff_inv_mem] at this
  exact ⟨hfR, this⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.pullback_eq_span_of_dominates (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety W) (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (R0 R : Subalgebra k K) [IsLocalRing R]
    (hR0 : R0 ∈ W) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback W J R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (J R0) := by
  obtain ⟨O', hval, hO⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.exists_dominating_valuation_ring R
  have hset : {f | ∃ R1 ∈ W, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R1 ∧ f ∈ J R1} = J R0 := by
    ext f
    constructor
    · rintro ⟨R1, hR1, hd1, hf⟩
      have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates O' R1 := ⟨hd1.1.trans hO.1, hd1.2.trans hO.2⟩
      have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates O' R0 := ⟨hd.1.trans hO.1, hd.2.trans hO.2⟩
      rwa [hW.2 R1 hR1 R0 hR0 O' hval h1 h0] at hf
    · intro hf; exact ⟨R0, hR0, hd, hf⟩
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback, hset]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.spanIn_eq_of_associated (R : Subalgebra k K) (a b u v : K) (hu : u ∈ R) (hv : v ∈ R) (ha : a = u * b) (hb : b = v * a) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {a} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {b} := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn]
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff, ha]
    exact Submodule.smul_mem _ (⟨u, hu⟩ : R) (Submodule.mem_span_singleton_self b)
  · rw [Submodule.span_le, Set.singleton_subset_iff, hb]
    exact Submodule.smul_mem _ (⟨v, hv⟩ : R) (Submodule.mem_span_singleton_self a)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.pullback_eq_of_dominates_generator (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety W) (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (R0 R : Subalgebra k K) [IsLocalRing R]
    (hR0 : R0 ∈ W) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R0) (a : K) (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback W J R0 = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R0 {a}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback W J R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {a} := by
  obtain ⟨O', hval, hO⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.exists_dominating_valuation_ring R
  have hset : ∀ R1 ∈ W, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R1 → J R1 = J R0 := fun R1 hR1 hd1 => by
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates O' R1 := ⟨hd1.1.trans hO.1, hd1.2.trans hO.2⟩
    have h0' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates O' R0 := ⟨hd.1.trans hO.1, hd.2.trans hO.2⟩
    rw [hW.2 R1 hR1 R0 hR0 O' hval h1 h0']
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.pullback_eq_span_of_dominates W hW J R0 R hR0 hd]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn] at h0 ⊢
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro f hf
    have hf0 : f ∈ (Submodule.span R0 {a} : Set K) := by
      rw [← h0]; exact Submodule.subset_span ⟨R0, hR0, ⟨le_rfl, subset_rfl⟩, hf⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf0
    exact Submodule.smul_mem _ (⟨r, hd.1 r.2⟩ : R) (Submodule.mem_span_singleton_self a)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have ha' : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback W J R0 := by rw [h0]; exact Submodule.mem_span_singleton_self a
    have ha : a ∈ Submodule.span R0 {f | ∃ R1 ∈ W, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R0 R1 ∧ f ∈ J R1} := ha'
    refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span R (J R0)) ?_ ?_ ?_ ?_ ha
    · rintro f ⟨R1, hR1, hd1, hf⟩
      have : J R1 = J R0 := hset R1 hR1 ⟨hd1.1.trans hd.1, hd1.2.trans hd.2⟩
      rw [this] at hf
      exact Submodule.subset_span hf
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      have e : r • x = (⟨(r : K), hd.1 r.2⟩ : R) • x := rfl
      rw [e]; exact Submodule.smul_mem _ _ hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.dominates_center_of_mem_normalized_blowup {A R : Subalgebra k K} {J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} (h : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) J) :
    ∃ R0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R0 := by
  obtain ⟨R0, hR0, j, -, -, B, -, -, hdom⟩ := h
  exact ⟨R0, hR0, hdom⟩
end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.DominatingValuationRing
