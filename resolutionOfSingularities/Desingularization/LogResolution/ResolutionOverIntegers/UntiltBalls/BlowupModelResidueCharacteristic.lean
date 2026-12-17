import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.HomogeneousUnitGenerator
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem liesOver_space_of_isBlowupModel (F : EquivariantBoundaryVariety k K j) {W : PointSpace k K} (hW : F.IsBlowupModel W) : LiesOver W F.X := by
  obtain ⟨J, -, rfl⟩ := hW
  intro R hR
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hR
  exact ⟨R0, hR0, hdom⟩

theorem residueChar_mem_pullback_of_isBlowupModel (F : EquivariantBoundaryVariety k K j) {W : PointSpace k K} (hW : F.IsBlowupModel W) {R : Subalgebra k K} (hR : R ∈ W) :
    (F.p : K) ∈ pullback F.X F.π R := by
  obtain ⟨R0, hR0, hdom⟩ := liesOver_space_of_isBlowupModel F hW R hR
  exact Submodule.subset_span ⟨R0, hR0, hdom, F.pπ R0 hR0⟩

theorem mem_ideal_span_iff_mem_spanIn {R : Subalgebra k K} (T : Set R) (y : R) :
    y ∈ Ideal.span T ↔ (y : K) ∈ spanIn R (Subtype.val '' T) := by
  show y ∈ Submodule.span R T ↔ (y : K) ∈ Submodule.span R (Subtype.val '' T)
  have hinj : Function.Injective (Algebra.linearMap R K) := Subtype.val_injective
  have e : Subtype.val '' T = (Algebra.linearMap R K) '' T := rfl
  rw [e, ← Submodule.map_span, Submodule.mem_map]
  constructor
  · intro h
    exact ⟨y, h, rfl⟩
  · rintro ⟨z, hz, hzy⟩
    rwa [hinj hzy] at hz

theorem spanIn_singleton_mul_of_isUnitIn {R : Subalgebra k K} {u a : K} (hu : IsUnitIn R u) :
    spanIn R {u * a} = spanIn R {a} := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset
    rintro _ rfl
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.mem_spanIn_singleton.2 ⟨u, hu.1, rfl⟩
  · apply spanIn_subset_of_subset
    rintro _ rfl
    exact mem_spanIn_of_isUnitIn_mul hu (Submodule.subset_span rfl)

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem natCast_mem_piece_zero (G : TorusGrading k K j) (n : ℕ) : (n : K) ∈ G.pc 0 := by
  have h : (n : K) = (n : k) • (1 : K) := by rw [Algebra.smul_def, mul_one, map_natCast]
  rw [h]
  exact Submodule.smul_mem _ _ G.one

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
