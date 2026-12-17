import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

abbrev subalgebraMap (σ : K ≃ₐ[k] K) (R : Subalgebra k K) : Subalgebra k K := R.map (σ : K →ₐ[k] K)

theorem mem_subalgebraMap {σ : K ≃ₐ[k] K} {R : Subalgebra k K} {x : K} : x ∈ subalgebraMap σ R ↔ σ.symm x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨σ.symm x, h, by simp⟩

theorem apply_mem_subalgebraMap {σ : K ≃ₐ[k] K} {R : Subalgebra k K} {y : K} (h : y ∈ R) : σ y ∈ subalgebraMap σ R := by
  rw [mem_subalgebraMap]; simpa using h

theorem mem_image_algEquiv_iff (σ : K ≃ₐ[k] K) {S : Set K} {x : K} : x ∈ (σ : K → K) '' S ↔ σ.symm x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨σ.symm x, h, by simp⟩

theorem isUnitIn_subalgebraMap_apply_iff {σ : K ≃ₐ[k] K} {R : Subalgebra k K} {x : K} : IsUnitIn (subalgebraMap σ R) (σ x) ↔ IsUnitIn R x := by
  simp only [IsUnitIn, mem_subalgebraMap, AlgEquiv.symm_apply_apply, ne_eq, map_eq_zero_iff _ σ.injective, ← map_inv₀]

theorem isUnitIn_subalgebraMap_iff {σ : K ≃ₐ[k] K} {R : Subalgebra k K} {x : K} : IsUnitIn (subalgebraMap σ R) x ↔ IsUnitIn R (σ.symm x) := by
  conv_lhs => rw [← σ.apply_symm_apply x]
  exact isUnitIn_subalgebraMap_apply_iff

theorem mem_nonUnitsIn_subalgebraMap {σ : K ≃ₐ[k] K} {R : Subalgebra k K} {x : K} : x ∈ nonUnitsIn (subalgebraMap σ R) ↔ σ.symm x ∈ nonUnitsIn R := by
  simp only [nonUnitsIn, Set.mem_setOf_eq, mem_subalgebraMap, isUnitIn_subalgebraMap_iff]

theorem nonUnitsIn_subalgebraMap (σ : K ≃ₐ[k] K) (R : Subalgebra k K) : nonUnitsIn (subalgebraMap σ R) = (σ : K → K) '' nonUnitsIn R := by
  ext x; rw [mem_nonUnitsIn_subalgebraMap, mem_image_algEquiv_iff]

theorem apply_mem_spanIn_subalgebraMap_image (σ : K ≃ₐ[k] K) (R : Subalgebra k K) (S : Set K) {y : K} (hy : y ∈ spanIn R S) :
    σ y ∈ spanIn (subalgebraMap σ R) ((σ : K → K) '' S) := by
  refine Submodule.span_induction (p := fun y _ => σ y ∈ spanIn (subalgebraMap σ R) ((σ : K → K) '' S))
    (fun z hz => Submodule.subset_span ⟨z, hz, rfl⟩) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) (fun a z _ hz => ?_) hy
  have e1 : σ (a • z) = ((⟨σ (a : K), apply_mem_subalgebraMap a.2⟩ : subalgebraMap σ R) • σ z) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
  rw [e1]; exact Submodule.smul_mem _ _ hz

theorem mem_spanIn_subalgebraMap_image {σ : K ≃ₐ[k] K} {R : Subalgebra k K} {S : Set K} {x : K} :
    x ∈ spanIn (subalgebraMap σ R) ((σ : K → K) '' S) ↔ σ.symm x ∈ spanIn R S := by
  constructor
  · intro hx
    have key := apply_mem_spanIn_subalgebraMap_image σ.symm (subalgebraMap σ R) ((σ : K → K) '' S) hx
    have e1 : ((σ.symm : K → K) '' ((σ : K → K) '' S)) = S := by
      ext z; simp [Set.mem_image]
    have e2 : subalgebraMap σ.symm (subalgebraMap σ R) = R := by
      ext z; rw [mem_subalgebraMap, mem_subalgebraMap]; simp
    rw [e1, e2] at key; exact key
  · intro h
    have := apply_mem_spanIn_subalgebraMap_image σ R S h
    simpa using this

theorem spanIn_subalgebraMap_image (σ : K ≃ₐ[k] K) (R : Subalgebra k K) (S : Set K) :
    spanIn (subalgebraMap σ R) ((σ : K → K) '' S) = (σ : K → K) '' spanIn R S := by
  ext x; rw [mem_spanIn_subalgebraMap_image, mem_image_algEquiv_iff]

theorem radicalIn_subalgebraMap_image (σ : K ≃ₐ[k] K) (R : Subalgebra k K) (S : Set K) :
    radicalIn (subalgebraMap σ R) ((σ : K → K) '' S) = (σ : K → K) '' radicalIn R S := by
  ext x
  rw [mem_image_algEquiv_iff]
  simp only [radicalIn, Set.mem_setOf_eq, mem_subalgebraMap, mem_spanIn_subalgebraMap_image, map_pow]

noncomputable def unitsMap (σ : K ≃ₐ[k] K) {r : ℕ} (e : Fin r → Kˣ) : Fin r → Kˣ :=
  fun i => Units.map ((σ : K →+* K) : K →* K) (e i)

theorem unitsMap_apply (σ : K ≃ₐ[k] K) {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : (unitsMap σ e i : K) = σ (e i) := rfl

theorem laurentMonomial_unitsMap (σ : K ≃ₐ[k] K) {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial (unitsMap σ e) a = σ (laurentMonomial e a) := by
  unfold laurentMonomial unitsMap
  have h : (∏ i, Units.map ((σ : K →+* K) : K →* K) (e i) ^ a i) =
      Units.map ((σ : K →+* K) : K →* K) (∏ i, e i ^ a i) := by
    rw [map_prod]; simp only [map_zpow]
  rw [h, Units.coe_map]; rfl

end TaylorCoefficientIdeals

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def logCoordMap (σ : K ≃ₐ[k] K) {R : Subalgebra k K} {πR : Set K} (L : LogCoordinates R πR) (πR' : Set K)
    (h : radicalIn (subalgebraMap σ R) πR' = (σ : K → K) '' radicalIn R πR) : LogCoordinates (subalgebraMap σ R) πR' where
  r := L.r
  c := L.c
  d := L.d
  e := unitsMap σ L.e
  Q := L.Q
  y := fun i => σ (L.y i)
  W := fun i => σ (L.W i)
  fg := L.fg
  sat := L.sat
  gen := L.gen
  maxl := by
    rw [nonUnitsIn_subalgebraMap, L.maxl, ← spanIn_subalgebraMap_image]
    congr 1
    ext f
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨g, (⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      · exact Or.inl ⟨a, ha, ha0, (laurentMonomial_unitsMap σ L.e a).symm⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨_, Or.inl ⟨a, ha, ha0, rfl⟩, (laurentMonomial_unitsMap σ L.e a).symm⟩
      · exact ⟨_, Or.inr ⟨i, rfl⟩, rfl⟩
  res := by
    refine ⟨fun i => mem_subalgebraMap.2 (by simpa using L.res.1 i), fun f hf => ?_, fun c hc hs β => ?_⟩
    · obtain ⟨c, hc, hq⟩ := L.res.2.1 (σ.symm f) (mem_subalgebraMap.1 hf)
      refine ⟨fun β => σ (c β), fun β => mem_subalgebraMap.2 (by simpa using hc β), ?_⟩
      rw [mem_nonUnitsIn_subalgebraMap]
      simpa [map_sum, map_prod] using hq
    · have := L.res.2.2 (fun β => σ.symm (c β)) (fun β => mem_subalgebraMap.1 (hc β)) (by
        simpa [map_sum, map_prod] using mem_nonUnitsIn_subalgebraMap.1 hs) β
      exact mem_nonUnitsIn_subalgebraMap.2 this
  dim := L.dim
  bdry := by
    obtain ⟨a0, ha0, hord, hrad⟩ := L.bdry
    refine ⟨a0, ha0, hord, ?_⟩
    rw [h, hrad, ← radicalIn_subalgebraMap_image, Set.image_singleton]
    exact congrArg (fun z => radicalIn (subalgebraMap σ R) {z}) (laurentMonomial_unitsMap σ L.e a0).symm

theorem logCoordMap_numMonomials (σ : K ≃ₐ[k] K) {R : Subalgebra k K} {πR : Set K} (L : LogCoordinates R πR) (πR' : Set K)
    (h : radicalIn (subalgebraMap σ R) πR' = (σ : K → K) '' radicalIn R πR) : (logCoordMap σ L πR' h).r = L.r := rfl

end TaylorCoefficientIdeals
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
