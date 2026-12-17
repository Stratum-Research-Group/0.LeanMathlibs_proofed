import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def mapSubalgebra (κ : K ≃ₐ[k] K') (R : Subalgebra k K) : Subalgebra k K' := R.map (κ : K →ₐ[k] K')

variable (κ : K ≃ₐ[k] K')

theorem mem_mapSubalgebra {R : Subalgebra k K} {y : K'} : y ∈ mapSubalgebra κ R ↔ κ.symm y ∈ R := by
  unfold mapSubalgebra; rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨_, h, by simp⟩

theorem mapSubalgebra_symm_mapSubalgebra (R : Subalgebra k K) : mapSubalgebra κ.symm (mapSubalgebra κ R) = R := by
  ext x; rw [mem_mapSubalgebra, mem_mapSubalgebra]; simp

theorem mapSubalgebra_mapSubalgebra_symm (R : Subalgebra k K') : mapSubalgebra κ (mapSubalgebra κ.symm R) = R := by
  ext x; rw [mem_mapSubalgebra, mem_mapSubalgebra]; simp

theorem mapSubalgebra_le_mapSubalgebra_iff {R R' : Subalgebra k K} : mapSubalgebra κ R ≤ mapSubalgebra κ R' ↔ R ≤ R' := by
  constructor
  · intro h x hx
    have := h (show κ x ∈ mapSubalgebra κ R from (mem_mapSubalgebra κ).2 (by simpa using hx))
    rw [mem_mapSubalgebra] at this; simpa using this
  · intro h y hy; rw [mem_mapSubalgebra] at hy ⊢; exact h hy

theorem mem_image_iff_symm_mem {S : Set K} {y : K'} : y ∈ (κ : K → K') '' S ↔ κ.symm y ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨_, h, by simp⟩

theorem symm_image_image (S : Set K) : (κ.symm : K' → K) '' ((κ : K → K') '' S) = S := by
  ext x; rw [mem_image_iff_symm_mem, mem_image_iff_symm_mem]; simp

theorem isUnitIn_mapSubalgebra_iff {R : Subalgebra k K} {y : K'} : IsUnitIn (mapSubalgebra κ R) y ↔ IsUnitIn R (κ.symm y) := by
  unfold IsUnitIn; rw [mem_mapSubalgebra, mem_mapSubalgebra, map_inv₀]
  simp only [ne_eq, map_eq_zero_iff _ κ.symm.injective]

theorem mem_nonUnitsIn_mapSubalgebra {R : Subalgebra k K} {y : K'} : y ∈ nonUnitsIn (mapSubalgebra κ R) ↔ κ.symm y ∈ nonUnitsIn R := by
  unfold nonUnitsIn; simp only [Set.mem_setOf_eq, mem_mapSubalgebra, isUnitIn_mapSubalgebra_iff]

theorem map_mem_spanIn_map (φ : K →ₐ[k] K') {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ spanIn R S) :
    φ x ∈ spanIn (R.map φ) (φ '' S) := by
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : φ (r • x) = (⟨φ r, Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩⟩ : R.map φ) • φ x := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem mem_spanIn_mapSubalgebra_image {R : Subalgebra k K} {S : Set K} {y : K'} :
    y ∈ spanIn (mapSubalgebra κ R) ((κ : K → K') '' S) ↔ κ.symm y ∈ spanIn R S := by
  constructor
  · intro h
    have := map_mem_spanIn_map (κ.symm : K' →ₐ[k] K) h
    have e1 : (mapSubalgebra κ R).map (κ.symm : K' →ₐ[k] K) = R := mapSubalgebra_symm_mapSubalgebra κ R
    have e2 : (κ.symm : K' →ₐ[k] K) '' ((κ : K → K') '' S) = S := symm_image_image κ S
    rw [e1, e2] at this; exact this
  · intro h
    have := map_mem_spanIn_map (κ : K →ₐ[k] K') h
    simp only [AlgEquiv.coe_algHom, AlgEquiv.apply_symm_apply] at this
    exact this

theorem mem_radicalIn_mapSubalgebra_image {R : Subalgebra k K} {S : Set K} {y : K'} :
    y ∈ radicalIn (mapSubalgebra κ R) ((κ : K → K') '' S) ↔ κ.symm y ∈ radicalIn R S := by
  unfold radicalIn; simp only [Set.mem_setOf_eq, mem_mapSubalgebra, mem_spanIn_mapSubalgebra_image, map_pow]

theorem dominates_mapSubalgebra_iff {R R' : Subalgebra k K} : Dominates (mapSubalgebra κ R') (mapSubalgebra κ R) ↔ Dominates R' R := by
  unfold Dominates; rw [mapSubalgebra_le_mapSubalgebra_iff]
  refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h y hy => ?_⟩
  · have := h (show κ x ∈ nonUnitsIn (mapSubalgebra κ R) from (mem_nonUnitsIn_mapSubalgebra κ).2 (by simpa using hx))
    rw [mem_nonUnitsIn_mapSubalgebra] at this; simpa using this
  · rw [mem_nonUnitsIn_mapSubalgebra] at hy ⊢; exact h hy

theorem isValuationSubalgebra_mapSubalgebra_iff {O : Subalgebra k K} : BirationalSubalgebras.IsValuationSubalgebra (mapSubalgebra κ O) ↔ BirationalSubalgebras.IsValuationSubalgebra O := by
  unfold BirationalSubalgebras.IsValuationSubalgebra
  constructor
  · intro h x; have := h (κ x); rw [mem_mapSubalgebra, mem_mapSubalgebra, map_inv₀] at this; simpa using this
  · intro h y; rw [mem_mapSubalgebra, mem_mapSubalgebra, map_inv₀]; exact h _

theorem isLocalSubalgebra_mapSubalgebra_iff {R : Subalgebra k K} : BirationalSubalgebras.IsLocalSubalgebra (mapSubalgebra κ R) ↔ BirationalSubalgebras.IsLocalSubalgebra R := by
  unfold BirationalSubalgebras.IsLocalSubalgebra
  constructor
  · intro h x hx
    have := h (κ x) ((mem_mapSubalgebra κ).2 (by simpa using hx))
    rw [isUnitIn_mapSubalgebra_iff, isUnitIn_mapSubalgebra_iff, map_sub, map_one] at this; simpa using this
  · intro h y hy; rw [mem_mapSubalgebra] at hy; rw [isUnitIn_mapSubalgebra_iff, isUnitIn_mapSubalgebra_iff, map_sub, map_one]; exact h _ hy

theorem isLocalizationOf_mapSubalgebra_iff {A R : Subalgebra k K} : BirationalSubalgebras.IsLocalizationOf (mapSubalgebra κ A) (mapSubalgebra κ R) ↔ BirationalSubalgebras.IsLocalizationOf A R := by
  unfold BirationalSubalgebras.IsLocalizationOf; rw [mapSubalgebra_le_mapSubalgebra_iff]
  refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h y hy => ?_⟩
  · obtain ⟨a, ha, b, hb, hu, he⟩ := h (κ x) ((mem_mapSubalgebra κ).2 (by simpa using hx))
    rw [mem_mapSubalgebra] at ha hb; rw [isUnitIn_mapSubalgebra_iff] at hu
    refine ⟨_, ha, _, hb, hu, ?_⟩
    have := congrArg κ.symm he; simpa [map_div₀] using this
  · rw [mem_mapSubalgebra] at hy
    obtain ⟨a, ha, b, hb, hu, he⟩ := h _ hy
    refine ⟨κ a, (mem_mapSubalgebra κ).2 (by simpa using ha), κ b, (mem_mapSubalgebra κ).2 (by simpa using hb),
      (isUnitIn_mapSubalgebra_iff κ).2 (by simpa using hu), ?_⟩
    have := congrArg κ he; simpa [map_div₀] using this

theorem mapSubalgebra_mem_spec_iff (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} : mapSubalgebra κ R ∈ spec (mapSubalgebra κ A) ↔ R ∈ spec A := by
  rw [hB.spec_iff, hB.spec_iff, isLocalSubalgebra_mapSubalgebra_iff, isLocalizationOf_mapSubalgebra_iff]

theorem mapSubalgebra_adjoin (S : Set K) : mapSubalgebra κ (Algebra.adjoin k S) = Algebra.adjoin k ((κ : K → K') '' S) := by
  unfold mapSubalgebra; rw [AlgHom.map_adjoin]; rfl

theorem isIntegral_mapSubalgebra_iff (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} {y : K'} :
    IsIntegral (mapSubalgebra κ A) y ↔ IsIntegral A (κ.symm y) := by
  rw [hB.normal_val, hB.normal_val]
  constructor
  · intro h O hO hAO
    have := h (mapSubalgebra κ O) ((isValuationSubalgebra_mapSubalgebra_iff κ).2 hO) ((mapSubalgebra_le_mapSubalgebra_iff κ).2 hAO)
    rwa [mem_mapSubalgebra] at this
  · intro h O' hO' hAO'
    have h1 := h (mapSubalgebra κ.symm O') ((isValuationSubalgebra_mapSubalgebra_iff κ.symm).2 hO')
      (by rw [← mapSubalgebra_symm_mapSubalgebra κ A]; exact (mapSubalgebra_le_mapSubalgebra_iff κ.symm).2 hAO')
    rw [mem_mapSubalgebra] at h1; simpa using h1

theorem mapSubalgebra_normalization (hB : SubalgebraSpecProperties k) (A : Subalgebra k K) :
    mapSubalgebra κ (GlobalPresentations.normalization A) = GlobalPresentations.normalization (mapSubalgebra κ A) := by
  unfold GlobalPresentations.normalization; rw [mapSubalgebra_adjoin]; congr 1
  ext y; rw [mem_image_iff_symm_mem]; simp only [Set.mem_setOf_eq, isIntegral_mapSubalgebra_iff κ hB]

theorem isAffineChart_mapSubalgebra (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} (h : GlobalPresentations.IsAffineChart A) :
    GlobalPresentations.IsAffineChart (mapSubalgebra κ A) := by
  obtain ⟨hfg, hfr, hic⟩ := h
  refine ⟨hfg.map _, fun y => ?_, fun y hy => ?_⟩
  · obtain ⟨a, ha, b, hb, hb0, he⟩ := hfr (κ.symm y)
    refine ⟨κ a, (mem_mapSubalgebra κ).2 (by simpa using ha), κ b, (mem_mapSubalgebra κ).2 (by simpa using hb),
      by simpa using hb0, ?_⟩
    have := congrArg κ he; simpa [map_div₀] using this
  · rw [isIntegral_mapSubalgebra_iff κ hB] at hy; rw [mem_mapSubalgebra]; exact hic _ hy

theorem isAffineChart_mapSubalgebra_iff (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} : GlobalPresentations.IsAffineChart (mapSubalgebra κ A) ↔ GlobalPresentations.IsAffineChart A := by
  refine ⟨fun h => ?_, isAffineChart_mapSubalgebra κ hB⟩
  have := isAffineChart_mapSubalgebra κ.symm hB h; rwa [mapSubalgebra_symm_mapSubalgebra] at this

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
