import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapSubalgebraCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {Λ : Type u} [CommRing Λ] {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L']

noncomputable def mapUnits (e : L ≃ₐ[Λ] L') {r : ℕ} (u : Fin r → Lˣ) : Fin r → L'ˣ :=
  fun i => Units.map e.toRingEquiv.toMonoidHom (u i)

theorem prod_mapUnits_zpow (e : L ≃ₐ[Λ] L') {r : ℕ} (u : Fin r → Lˣ) (a : Fin r → ℤ) :
    ((∏ i, mapUnits e u i ^ a i : L'ˣ) : L') = e ((∏ i, u i ^ a i : Lˣ) : L) := by
  have h : (∏ i, mapUnits e u i ^ a i : L'ˣ) = Units.map e.toRingEquiv.toMonoidHom (∏ i, u i ^ a i) := by
    rw [map_prod]; simp only [map_zpow, mapUnits]
  rw [h, Units.coe_map]; rfl

theorem nonUnitMonomialIdeal_mapSubalgebra (e : L ≃ₐ[Λ] L') (R : Subalgebra Λ L) {r : ℕ} (u : Fin r → Lˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) :
    nonUnitMonomialIdeal (mapSubalgebra e R) (mapUnits e u) Q = (nonUnitMonomialIdeal R u Q).map ((equivMapSubalgebra e R : R ≃+* mapSubalgebra e R)) := by
  unfold nonUnitMonomialIdeal
  rw [Ideal.map_span]
  congr 1
  ext y; constructor
  · rintro ⟨a, ha, h0, hy⟩
    refine ⟨(equivMapSubalgebra e R).symm y, ⟨a, ha, h0, ?_⟩, by simp⟩
    rw [coe_equivMapSubalgebra_symm_apply, hy, prod_mapUnits_zpow]; simp
  · rintro ⟨x, ⟨a, ha, h0, hx⟩, rfl⟩
    refine ⟨a, ha, h0, ?_⟩
    show ((equivMapSubalgebra e R x : mapSubalgebra e R) : L') = _
    rw [coe_equivMapSubalgebra_apply, hx, prod_mapUnits_zpow]

noncomputable def logCoordinatesMap (e : L ≃ₐ[Λ] L') {R : Subalgebra Λ L} {P : Set L} (C : LogCoordinates R P) :
    LogCoordinates (mapSubalgebra e R) ((e : L → L') '' P) where
  r := C.r
  c := C.c
  e := mapUnits e C.e
  Q := C.Q
  y := fun i => e (C.y i)
  fg := C.fg
  sat := C.sat
  gen := C.gen
  mem := fun a ha => by rw [prod_mapUnits_zpow]; exact (apply_mem_mapSubalgebra_iff e).2 (C.mem a ha)
  yR := fun i => (apply_mem_mapSubalgebra_iff e).2 (C.yR i)
  maxl := by
    have hs : ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, mapUnits e C.e i ^ a i : L'ˣ) : L')} ∪ Set.range fun i => e (C.y i)) =
        (e : L → L') '' ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Lˣ) : L)} ∪ Set.range C.y) := by
      ext x; constructor
      · rintro (⟨a, ha, h0, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨_, Or.inl ⟨a, ha, h0, rfl⟩, (prod_mapUnits_zpow e C.e a).symm⟩
        · exact ⟨_, Or.inr ⟨i, rfl⟩, rfl⟩
      · rintro ⟨z, (⟨a, ha, h0, rfl⟩ | ⟨i, rfl⟩), rfl⟩
        · exact Or.inl ⟨a, ha, h0, (prod_mapUnits_zpow e C.e a).symm⟩
        · exact Or.inr ⟨i, rfl⟩
    rw [hs, spanIn_mapSubalgebra_image, nonUnitsIn_mapSubalgebra, C.maxl]
  dimq := by
    rw [nonUnitMonomialIdeal_mapSubalgebra, ← C.dimq]
    exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ (equivMapSubalgebra e R : R ≃+* mapSubalgebra e R) rfl)).symm
  dim := by rw [← C.dim]; exact (ringKrullDim_eq_of_ringEquiv (equivMapSubalgebra e R : R ≃+* mapSubalgebra e R)).symm
  mono := by
    intro m hm hm0 hrad
    have hm' : m = e (e.symm m) := by simp
    rw [hm', ← Set.image_singleton, radicalIn_mapSubalgebra_image, Set.image_subset_image_iff e.injective] at hrad
    obtain ⟨a, ha, u, hu, h⟩ := C.mono (e.symm m) ((mem_mapSubalgebra_iff e).1 hm) (by simpa using hm0) hrad
    refine ⟨a, ha, e u, (isUnitIn_mapSubalgebra_apply_iff e).2 hu, ?_⟩
    rw [hm', h, map_mul, prod_mapUnits_zpow]
  inj := by
    intro a ha b hb u hu h
    refine C.inj a ha b hb (e.symm u) ((isUnitIn_mapSubalgebra_iff e).1 hu) (e.injective ?_)
    rw [map_mul, e.apply_symm_apply, ← prod_mapUnits_zpow, ← prod_mapUnits_zpow]; exact h
  bdry := by
    obtain ⟨a₀, ha, hn, hrad⟩ := C.bdry
    refine ⟨a₀, ha, hn, ?_⟩
    rw [prod_mapUnits_zpow, ← Set.image_singleton, radicalIn_mapSubalgebra_image, radicalIn_mapSubalgebra_image, hrad]

theorem isSncAt_mapSubalgebra (e : L ≃ₐ[Λ] L') {π : IdealSheaf Λ L} {π' : IdealSheaf Λ L'} {R : Subalgebra Λ L}
    (h : π' (mapSubalgebra e R) = (e : L → L') '' π R) (hs : IsSncAt π R) : IsSncAt π' (mapSubalgebra e R) := by
  obtain ⟨C, hC⟩ := hs
  rw [IsSncAt, h]
  exact ⟨logCoordinatesMap e C, hC⟩

theorem isStrictNormalCrossingsPrincipal_mapSubalgebra (e : L ≃ₐ[Λ] L') {π : IdealSheaf Λ L} {π' : IdealSheaf Λ L'} {R : Subalgebra Λ L}
    (h : π' (mapSubalgebra e R) = (e : L → L') '' π R) (hs : IsStrictNormalCrossingsPrincipal π R) : IsStrictNormalCrossingsPrincipal π' (mapSubalgebra e R) := by
  refine ⟨isSncAt_mapSubalgebra e h hs.1, ?_⟩
  obtain ⟨g, hg⟩ := hs.2
  refine ⟨e g, ?_⟩
  rw [h, hg, ← spanIn_mapSubalgebra_image, Set.image_singleton]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
