import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def mapSubalgebra (κ : K ≃ₐ[k] K') (R : Subalgebra vk.integer K) : Subalgebra vk.integer K' := R.map ((κ : K →ₐ[k] K').restrictScalars vk.integer)

variable (κ : K ≃ₐ[k] K')

theorem mem_mapSubalgebra {R : Subalgebra vk.integer K} {y : K'} : y ∈ mapSubalgebra κ R ↔ κ.symm y ∈ R := by
  unfold mapSubalgebra; rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨_, h, by simp⟩

theorem mapSubalgebra_symm_mapSubalgebra (R : Subalgebra vk.integer K) : mapSubalgebra κ.symm (mapSubalgebra κ R) = R := by
  ext x; rw [mem_mapSubalgebra, mem_mapSubalgebra]; simp

theorem mapSubalgebra_mapSubalgebra_symm (R : Subalgebra vk.integer K') : mapSubalgebra κ (mapSubalgebra κ.symm R) = R := by
  ext x; rw [mem_mapSubalgebra, mem_mapSubalgebra]; simp

theorem mapSubalgebra_le_mapSubalgebra_iff {R R' : Subalgebra vk.integer K} : mapSubalgebra κ R ≤ mapSubalgebra κ R' ↔ R ≤ R' := by
  constructor
  · intro h x hx
    have := h (show κ x ∈ mapSubalgebra κ R from (mem_mapSubalgebra κ).2 (by simpa using hx))
    rw [mem_mapSubalgebra] at this; simpa using this
  · intro h y hy; rw [mem_mapSubalgebra] at hy ⊢; exact h hy

theorem mem_image_iff_symm_apply_mem {S : Set K} {y : K'} : y ∈ (κ : K → K') '' S ↔ κ.symm y ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨_, h, by simp⟩

theorem image_symm_image (S : Set K) : (κ.symm : K' → K) '' ((κ : K → K') '' S) = S := by
  ext x; rw [mem_image_iff_symm_apply_mem, mem_image_iff_symm_apply_mem]; simp

theorem isUnitIn_mapSubalgebra_iff {R : Subalgebra vk.integer K} {y : K'} : IsUnitIn (mapSubalgebra κ R) y ↔ IsUnitIn R (κ.symm y) := by
  unfold IsUnitIn; rw [mem_mapSubalgebra, mem_mapSubalgebra, map_inv₀]
  simp only [ne_eq, map_eq_zero_iff _ κ.symm.injective]

theorem mem_nonunitsIn_mapSubalgebra_iff {R : Subalgebra vk.integer K} {y : K'} : y ∈ nonunitsIn (mapSubalgebra κ R) ↔ κ.symm y ∈ nonunitsIn R := by
  unfold nonunitsIn; simp only [Set.mem_setOf_eq, mem_mapSubalgebra, isUnitIn_mapSubalgebra_iff]

theorem apply_mem_span_map_of_mem (φ : K →ₐ[k] K') {R : Subalgebra vk.integer K} {S : Set K} {x : K} (hx : x ∈ span R S) :
    φ x ∈ span (R.map (φ.restrictScalars vk.integer)) (φ '' S) := by
  unfold span at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : φ (r • x) = (⟨φ r, Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩⟩ : R.map (φ.restrictScalars vk.integer)) • φ x := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem mem_span_mapSubalgebra_image_iff {R : Subalgebra vk.integer K} {S : Set K} {y : K'} :
    y ∈ span (mapSubalgebra κ R) ((κ : K → K') '' S) ↔ κ.symm y ∈ span R S := by
  constructor
  · intro h
    have := apply_mem_span_map_of_mem (κ.symm : K' →ₐ[k] K) h
    have e1 : (mapSubalgebra κ R).map ((κ.symm : K' →ₐ[k] K).restrictScalars vk.integer) = R := mapSubalgebra_symm_mapSubalgebra κ R
    have e2 : (κ.symm : K' →ₐ[k] K) '' ((κ : K → K') '' S) = S := image_symm_image κ S
    rw [e1, e2] at this; exact this
  · intro h
    have := apply_mem_span_map_of_mem (κ : K →ₐ[k] K') h
    simp only [AlgEquiv.coe_algHom, AlgEquiv.apply_symm_apply] at this
    exact this

theorem mem_radical_mapSubalgebra_image_iff {R : Subalgebra vk.integer K} {S : Set K} {y : K'} :
    y ∈ radical (mapSubalgebra κ R) ((κ : K → K') '' S) ↔ κ.symm y ∈ radical R S := by
  unfold radical; simp only [Set.mem_setOf_eq, mem_mapSubalgebra, mem_span_mapSubalgebra_image_iff, map_pow]

theorem dominates_mapSubalgebra_iff {R R' : Subalgebra vk.integer K} : Dominates (mapSubalgebra κ R') (mapSubalgebra κ R) ↔ Dominates R' R := by
  unfold Dominates; rw [mapSubalgebra_le_mapSubalgebra_iff]
  refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h y hy => ?_⟩
  · have := h (show κ x ∈ nonunitsIn (mapSubalgebra κ R) from (mem_nonunitsIn_mapSubalgebra_iff κ).2 (by simpa using hx))
    rw [mem_nonunitsIn_mapSubalgebra_iff] at this; simpa using this
  · rw [mem_nonunitsIn_mapSubalgebra_iff] at hy ⊢; exact h hy

theorem isValuationSubalgebra_mapSubalgebra_iff {O : Subalgebra vk.integer K} : CommutativeAlgebra.IsValuationSubalgebra (mapSubalgebra κ O) ↔ CommutativeAlgebra.IsValuationSubalgebra O := by
  unfold CommutativeAlgebra.IsValuationSubalgebra
  constructor
  · intro h x; have := h (κ x); rw [mem_mapSubalgebra, mem_mapSubalgebra, map_inv₀] at this; simpa using this
  · intro h y; rw [mem_mapSubalgebra, mem_mapSubalgebra, map_inv₀]; exact h _

theorem isLocalSubalgebra_mapSubalgebra_iff {R : Subalgebra vk.integer K} : CommutativeAlgebra.IsLocalSubalgebra (mapSubalgebra κ R) ↔ CommutativeAlgebra.IsLocalSubalgebra R := by
  unfold CommutativeAlgebra.IsLocalSubalgebra
  constructor
  · intro h x hx
    have := h (κ x) ((mem_mapSubalgebra κ).2 (by simpa using hx))
    rw [isUnitIn_mapSubalgebra_iff, isUnitIn_mapSubalgebra_iff, map_sub, map_one] at this; simpa using this
  · intro h y hy; rw [mem_mapSubalgebra] at hy; rw [isUnitIn_mapSubalgebra_iff, isUnitIn_mapSubalgebra_iff, map_sub, map_one]; exact h _ hy

theorem isLocalizationOf_mapSubalgebra_iff {A R : Subalgebra vk.integer K} : CommutativeAlgebra.IsLocalizationOf (mapSubalgebra κ A) (mapSubalgebra κ R) ↔ CommutativeAlgebra.IsLocalizationOf A R := by
  unfold CommutativeAlgebra.IsLocalizationOf; rw [mapSubalgebra_le_mapSubalgebra_iff]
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

theorem mapSubalgebra_mem_spec_iff (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} : mapSubalgebra κ R ∈ spec (mapSubalgebra κ A) ↔ R ∈ spec A := by
  rw [hB.spec_iff, hB.spec_iff, isLocalSubalgebra_mapSubalgebra_iff, isLocalizationOf_mapSubalgebra_iff]

theorem mapSubalgebra_adjoin (S : Set K) : mapSubalgebra κ (Algebra.adjoin vk.integer S) = Algebra.adjoin vk.integer ((κ : K → K') '' S) := by
  unfold mapSubalgebra; rw [AlgHom.map_adjoin]; rfl

theorem isIntegral_mapSubalgebra_iff (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} {y : K'} :
    IsIntegral (mapSubalgebra κ A) y ↔ IsIntegral A (κ.symm y) := by
  rw [hB.normal_val, hB.normal_val]
  constructor
  · intro h O hO hAO
    have := h (mapSubalgebra κ O) ((isValuationSubalgebra_mapSubalgebra_iff κ).2 hO) ((mapSubalgebra_le_mapSubalgebra_iff κ).2 hAO)
    rwa [mem_mapSubalgebra] at this
  · intro h O' hO' hAO'
    have h1 := h (mapSubalgebra κ.symm O') ((isValuationSubalgebra_mapSubalgebra_iff κ.symm).2 hO') (by rw [← mapSubalgebra_symm_mapSubalgebra κ A]; exact (mapSubalgebra_le_mapSubalgebra_iff κ.symm).2 hAO')
    rw [mem_mapSubalgebra] at h1; simpa using h1

theorem mapSubalgebra_normalization (hB : SpecLocalizationProperties vk) (A : Subalgebra vk.integer K) : mapSubalgebra κ (GlobalPrincipalization.normalization A) = GlobalPrincipalization.normalization (mapSubalgebra κ A) := by
  unfold GlobalPrincipalization.normalization; rw [mapSubalgebra_adjoin]; congr 1
  ext y; rw [mem_image_iff_symm_apply_mem]; simp only [Set.mem_setOf_eq, isIntegral_mapSubalgebra_iff κ hB]

theorem isAffineChart_mapSubalgebra (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} (h : GlobalPrincipalization.IsAffineChart A) : GlobalPrincipalization.IsAffineChart (mapSubalgebra κ A) := by
  obtain ⟨hfg, hfr, hic⟩ := h
  refine ⟨hfg.map _, fun y => ?_, fun y hy => ?_⟩
  · obtain ⟨a, ha, b, hb, hb0, he⟩ := hfr (κ.symm y)
    refine ⟨κ a, (mem_mapSubalgebra κ).2 (by simpa using ha), κ b, (mem_mapSubalgebra κ).2 (by simpa using hb), by simpa using hb0, ?_⟩
    have := congrArg κ he; simpa [map_div₀] using this
  · rw [isIntegral_mapSubalgebra_iff κ hB] at hy; rw [mem_mapSubalgebra]; exact hic _ hy

theorem isAffineChart_mapSubalgebra_iff (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} : GlobalPrincipalization.IsAffineChart (mapSubalgebra κ A) ↔ GlobalPrincipalization.IsAffineChart A := by
  refine ⟨fun h => ?_, isAffineChart_mapSubalgebra κ hB⟩
  have := isAffineChart_mapSubalgebra κ.symm hB h; rwa [mapSubalgebra_symm_mapSubalgebra] at this

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
