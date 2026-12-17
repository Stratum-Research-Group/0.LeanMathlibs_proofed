import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapSubalgebraLocalProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] (φ : K ≃ₐ[k] K')

def ringEquivMap (R : Subalgebra k K) : R ≃+* mapSubalgebra φ R where
  toFun x := ⟨φ x, (apply_mem_mapSubalgebra_iff φ).2 x.2⟩
  invFun y := ⟨φ.symm y, (mem_mapSubalgebra_iff φ).1 y.2⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

def mapUnits {r : ℕ} (e : Fin r → Kˣ) : Fin r → K'ˣ := fun i => Units.map (φ : K →* K') (e i)

theorem prod_mapUnits_zpow {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    ((∏ i, mapUnits φ e i ^ a i : K'ˣ) : K') = φ ((∏ i, e i ^ a i : Kˣ) : K) := by
  have h : (∏ i, mapUnits φ e i ^ a i : K'ˣ) = Units.map (φ : K →* K') (∏ i, e i ^ a i) := by
    simp [mapUnits, map_prod, map_zpow]
  rw [h, Units.coe_map]
  rfl

theorem map_nonUnitMonomialIdeal {R : Subalgebra k K} {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) :
    (nonUnitMonomialIdeal R e Q).map (ringEquivMap φ R) = nonUnitMonomialIdeal (mapSubalgebra φ R) (mapUnits φ e) Q := by
  unfold nonUnitMonomialIdeal
  rw [Ideal.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨a, ha, ha0, hx⟩, rfl⟩
    refine ⟨a, ha, ha0, ?_⟩
    rw [prod_mapUnits_zpow, ← hx]
    rfl
  · rintro ⟨a, ha, ha0, hy⟩
    refine ⟨(ringEquivMap φ R).symm y, ⟨a, ha, ha0, ?_⟩, by simp⟩
    apply φ.injective
    show φ (φ.symm (y : K')) = _
    rw [AlgEquiv.apply_symm_apply, hy, prod_mapUnits_zpow]

def logCoordinatesMap {R : Subalgebra k K} {P : Set K} (C : LogCoordinates R P) : LogCoordinates (mapSubalgebra φ R) ((φ : K → K') '' P) where
  r := C.r
  c := C.c
  e := mapUnits φ C.e
  Q := C.Q
  y := fun i => φ (C.y i)
  fg := C.fg
  sat := C.sat
  gen := C.gen
  mem a ha := by rw [prod_mapUnits_zpow]; exact (apply_mem_mapSubalgebra_iff φ).2 (C.mem a ha)
  yR i := (apply_mem_mapSubalgebra_iff φ).2 (C.yR i)
  maxl := by
    have hs : ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, mapUnits φ C.e i ^ a i : K'ˣ) : K')} ∪ Set.range (fun i => φ (C.y i))) =
        (φ : K → K') '' ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) := by
      rw [Set.image_union]
      congr 1
      · ext f
        constructor
        · rintro ⟨a, ha, ha0, rfl⟩; exact ⟨_, ⟨a, ha, ha0, rfl⟩, (prod_mapUnits_zpow φ C.e a).symm⟩
        · rintro ⟨_, ⟨a, ha, ha0, rfl⟩, rfl⟩; exact ⟨a, ha, ha0, (prod_mapUnits_zpow φ C.e a).symm⟩
      · rw [← Set.range_comp]; rfl
    rw [hs, spanIn_mapSubalgebra_image, nonUnitsIn_mapSubalgebra, C.maxl]
  dimq := by
    rw [← C.dimq]
    exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ (ringEquivMap φ R) (map_nonUnitMonomialIdeal φ C.e C.Q).symm)).symm
  dim := by
    rw [← C.dim]
    exact (ringKrullDim_eq_of_ringEquiv (ringEquivMap φ R)).symm
  mono m hm hm0 hP := by
    have hs : ({m} : Set K') = (φ : K → K') '' {φ.symm m} := by rw [Set.image_singleton]; simp
    rw [hs, radicalIn_mapSubalgebra_image, Set.image_subset_image_iff φ.injective] at hP
    obtain ⟨a, ha, u, hu, he⟩ := C.mono (φ.symm m) ((mem_mapSubalgebra_iff φ).1 hm) (by simpa using hm0) hP
    refine ⟨a, ha, φ u, (isUnitIn_mapSubalgebra_apply_iff φ).2 hu, ?_⟩
    rw [prod_mapUnits_zpow, ← map_mul, ← he]; simp
  inj a ha b hb u hu he := by
    refine C.inj a ha b hb (φ.symm u) ?_ ?_
    · rw [← isUnitIn_mapSubalgebra_apply_iff φ]; simpa using hu
    · apply φ.injective
      rw [map_mul, AlgEquiv.apply_symm_apply, ← prod_mapUnits_zpow, ← prod_mapUnits_zpow]; exact he
  bdry := by
    obtain ⟨a₀, ha₀, hq, hr⟩ := C.bdry
    refine ⟨a₀, ha₀, hq, ?_⟩
    rw [prod_mapUnits_zpow, ← Set.image_singleton, radicalIn_mapSubalgebra_image, radicalIn_mapSubalgebra_image, hr]

theorem logCoordinatesMap_monoid {R : Subalgebra k K} {P : Set K} (C : LogCoordinates R P) : (logCoordinatesMap φ C).Q = C.Q := rfl

theorem isStrictNormalCrossingsPrincipal_mapSubalgebra {π : IdealSheaf k K} {π' : IdealSheaf k K'} {R : Subalgebra k K} (he : π' (mapSubalgebra φ R) = (φ : K → K') '' π R)
    (h : IsStrictNormalCrossingsPrincipal π R) : IsStrictNormalCrossingsPrincipal π' (mapSubalgebra φ R) := by
  unfold IsStrictNormalCrossingsPrincipal IsSncAt at *
  rw [he]
  obtain ⟨⟨C, hC⟩, g, hg⟩ := h
  refine ⟨⟨logCoordinatesMap φ C, fun a => by rw [logCoordinatesMap_monoid]; exact hC a⟩, φ g, ?_⟩
  rw [← Set.image_singleton, spanIn_mapSubalgebra_image, hg]

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport
