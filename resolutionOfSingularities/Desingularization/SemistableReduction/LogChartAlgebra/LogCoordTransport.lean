import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace TaylorCoeffSpans
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

abbrev mapSubalgebra (σ : K ≃ₐ[k] K) (R : Subalgebra k K) : Subalgebra k K := R.map (σ : K →ₐ[k] K)

theorem mem_mapSubalgebra {σ : K ≃ₐ[k] K} {R : Subalgebra k K} {x : K} : x ∈ mapSubalgebra σ R ↔ σ.symm x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨σ.symm x, h, by simp⟩

theorem apply_mem_mapSubalgebra {σ : K ≃ₐ[k] K} {R : Subalgebra k K} {y : K} (h : y ∈ R) : σ y ∈ mapSubalgebra σ R := by
  rw [mem_mapSubalgebra]; simpa using h

theorem mem_image_algEquiv_iff (σ : K ≃ₐ[k] K) {S : Set K} {x : K} : x ∈ (σ : K → K) '' S ↔ σ.symm x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨σ.symm x, h, by simp⟩

theorem isU_mapSubalgebra_apply {σ : K ≃ₐ[k] K} {R : Subalgebra k K} {x : K} : Desingularization.LogRegularModels.IsUnitIn (mapSubalgebra σ R) (σ x) ↔ Desingularization.LogRegularModels.IsUnitIn R x := by
  simp only [Desingularization.LogRegularModels.IsUnitIn, mem_mapSubalgebra, AlgEquiv.symm_apply_apply, ne_eq, map_eq_zero_iff _ σ.injective, ← map_inv₀]

theorem isU_mapSubalgebra_iff_symm {σ : K ≃ₐ[k] K} {R : Subalgebra k K} {x : K} : Desingularization.LogRegularModels.IsUnitIn (mapSubalgebra σ R) x ↔ Desingularization.LogRegularModels.IsUnitIn R (σ.symm x) := by
  conv_lhs => rw [← σ.apply_symm_apply x]
  exact isU_mapSubalgebra_apply

theorem mem_nonU_mapSubalgebra {σ : K ≃ₐ[k] K} {R : Subalgebra k K} {x : K} : x ∈ Desingularization.LogRegularModels.nonUnits (mapSubalgebra σ R) ↔ σ.symm x ∈ Desingularization.LogRegularModels.nonUnits R := by
  simp only [Desingularization.LogRegularModels.nonUnits, Set.mem_setOf_eq, mem_mapSubalgebra, isU_mapSubalgebra_iff_symm]

theorem nonU_mapSubalgebra (σ : K ≃ₐ[k] K) (R : Subalgebra k K) : Desingularization.LogRegularModels.nonUnits (mapSubalgebra σ R) = (σ : K → K) '' Desingularization.LogRegularModels.nonUnits R := by
  ext x; rw [mem_nonU_mapSubalgebra, mem_image_algEquiv_iff]

theorem apply_mem_spanIn_mapSubalgebra_image (σ : K ≃ₐ[k] K) (R : Subalgebra k K) (S : Set K) {y : K} (hy : y ∈ Desingularization.LogRegularModels.spanIn R S) :
    σ y ∈ Desingularization.LogRegularModels.spanIn (mapSubalgebra σ R) ((σ : K → K) '' S) := by
  refine Submodule.span_induction (p := fun y _ => σ y ∈ Desingularization.LogRegularModels.spanIn (mapSubalgebra σ R) ((σ : K → K) '' S))
    (fun z hz => Submodule.subset_span ⟨z, hz, rfl⟩) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) (fun a z _ hz => ?_) hy
  have e1 : σ (a • z) = ((⟨σ (a : K), apply_mem_mapSubalgebra a.2⟩ : mapSubalgebra σ R) • σ z) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
  rw [e1]; exact Submodule.smul_mem _ _ hz

theorem mem_spanIn_mapSubalgebra_image {σ : K ≃ₐ[k] K} {R : Subalgebra k K} {S : Set K} {x : K} :
    x ∈ Desingularization.LogRegularModels.spanIn (mapSubalgebra σ R) ((σ : K → K) '' S) ↔ σ.symm x ∈ Desingularization.LogRegularModels.spanIn R S := by
  constructor
  · intro hx
    have key := apply_mem_spanIn_mapSubalgebra_image σ.symm (mapSubalgebra σ R) ((σ : K → K) '' S) hx
    have e1 : ((σ.symm : K → K) '' ((σ : K → K) '' S)) = S := by
      ext z; simp [Set.mem_image]
    have e2 : mapSubalgebra σ.symm (mapSubalgebra σ R) = R := by
      ext z; rw [mem_mapSubalgebra, mem_mapSubalgebra]; simp
    rw [e1, e2] at key; exact key
  · intro h
    have := apply_mem_spanIn_mapSubalgebra_image σ R S h
    simpa using this

theorem spanIn_mapSubalgebra_image (σ : K ≃ₐ[k] K) (R : Subalgebra k K) (S : Set K) :
    Desingularization.LogRegularModels.spanIn (mapSubalgebra σ R) ((σ : K → K) '' S) = (σ : K → K) '' Desingularization.LogRegularModels.spanIn R S := by
  ext x; rw [mem_spanIn_mapSubalgebra_image, mem_image_algEquiv_iff]

theorem rad_mapSubalgebra_image (σ : K ≃ₐ[k] K) (R : Subalgebra k K) (S : Set K) :
    Desingularization.LogRegularModels.radical (mapSubalgebra σ R) ((σ : K → K) '' S) = (σ : K → K) '' Desingularization.LogRegularModels.radical R S := by
  ext x
  rw [mem_image_algEquiv_iff]
  simp only [Desingularization.LogRegularModels.radical, Set.mem_setOf_eq, mem_mapSubalgebra, mem_spanIn_mapSubalgebra_image, map_pow]

noncomputable def mapUnits (σ : K ≃ₐ[k] K) {r : ℕ} (e : Fin r → Kˣ) : Fin r → Kˣ :=
  fun i => Units.map ((σ : K →+* K) : K →* K) (e i)

theorem coe_mapUnits_apply (σ : K ≃ₐ[k] K) {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : (mapUnits σ e i : K) = σ (e i) := rfl

theorem laurentMonomial_mapUnits (σ : K ≃ₐ[k] K) {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial (mapUnits σ e) a = σ (laurentMonomial e a) := by
  unfold laurentMonomial mapUnits
  have h : (∏ i, Units.map ((σ : K →+* K) : K →* K) (e i) ^ a i) =
      Units.map ((σ : K →+* K) : K →* K) (∏ i, e i ^ a i) := by
    rw [map_prod]; simp only [map_zpow]
  rw [h, Units.coe_map]; rfl

end TaylorCoeffSpans

namespace TaylorCoeffSpans
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem aeval_map_algEquiv (σ : K ≃ₐ[k] K) {ι : Type*} (g : ι → K) (p : MvPolynomial ι k) :
    MvPolynomial.aeval (fun i => σ (g i)) p = σ (MvPolynomial.aeval g p) := by
  have := MvPolynomial.comp_aeval_apply (f := g) (σ : K →ₐ[k] K) p
  simpa using this.symm

theorem optionElim_algEquiv (σ : K ≃ₐ[k] K) {d : ℕ} (f : K) (W : Fin d → K) :
    (fun o : Option (Fin d) => Option.elim o f fun i => σ (W i)) =
      fun o => σ (Option.elim o (σ.symm f) W) := by
  funext o; cases o <;> simp

noncomputable def logCoordMap (σ : K ≃ₐ[k] K) {R : Subalgebra k K} {πR : Set K} (L : Desingularization.LogRegularModels.LogCoordinates R πR) (πR' : Set K)
    (h : Desingularization.LogRegularModels.radical (mapSubalgebra σ R) πR' = (σ : K → K) '' Desingularization.LogRegularModels.radical R πR) : Desingularization.LogRegularModels.LogCoordinates (mapSubalgebra σ R) πR' where
  r := L.r
  c := L.c
  d := L.d
  e := mapUnits σ L.e
  Q := L.Q
  y := fun i => σ (L.y i)
  W := fun i => σ (L.W i)
  fg := L.fg
  sat := L.sat
  gen := L.gen
  maxl := by
    rw [nonU_mapSubalgebra, L.maxl, ← spanIn_mapSubalgebra_image]
    congr 1
    ext f
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨g, (⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      · exact Or.inl ⟨a, ha, ha0, (laurentMonomial_mapUnits σ L.e a).symm⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨_, Or.inl ⟨a, ha, ha0, rfl⟩, (laurentMonomial_mapUnits σ L.e a).symm⟩
      · exact ⟨_, Or.inr ⟨i, rfl⟩, rfl⟩
  res := by
    refine ⟨fun p hp => ?_, fun f hf => ?_⟩
    · rw [aeval_map_algEquiv]; exact isU_mapSubalgebra_apply.2 (L.res.1 p hp)
    · obtain ⟨q, hq0, hq⟩ := L.res.2 (σ.symm f) (mem_mapSubalgebra.1 hf)
      refine ⟨q, hq0, ?_⟩
      rw [optionElim_algEquiv, aeval_map_algEquiv, mem_nonU_mapSubalgebra]; simpa using hq
  sep := by
    intro f hf
    obtain ⟨q, hq1, hq2⟩ := L.sep (σ.symm f) (mem_mapSubalgebra.1 hf)
    refine ⟨q, ?_, ?_⟩
    · rw [optionElim_algEquiv, aeval_map_algEquiv, mem_nonU_mapSubalgebra]; simpa using hq1
    · rw [optionElim_algEquiv, aeval_map_algEquiv]; exact isU_mapSubalgebra_apply.2 hq2
  dim := L.dim
  bdry := by
    obtain ⟨a0, ha0, hord, hrad⟩ := L.bdry
    refine ⟨a0, ha0, hord, ?_⟩
    rw [h, hrad, ← rad_mapSubalgebra_image, Set.image_singleton]
    exact congrArg (fun z => Desingularization.LogRegularModels.radical (mapSubalgebra σ R) {z}) (laurentMonomial_mapUnits σ L.e a0).symm

theorem logCoordMap_r (σ : K ≃ₐ[k] K) {R : Subalgebra k K} {πR : Set K} (L : Desingularization.LogRegularModels.LogCoordinates R πR) (πR' : Set K)
    (h : Desingularization.LogRegularModels.radical (mapSubalgebra σ R) πR' = (σ : K → K) '' Desingularization.LogRegularModels.radical R πR) : (logCoordMap σ L πR' h).r = L.r := rfl

end TaylorCoeffSpans
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
