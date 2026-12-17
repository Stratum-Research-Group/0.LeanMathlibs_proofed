import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.EvalNormBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NonunitNormBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}
variable {η : SeminormPoint vk K} {η' : SeminormPoint vk K'} {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ}

theorem exists_mul_mem_adjoin_of_isLocalizationOf {A R₀ : Subalgebra vk.integer K} (hA : IsLocalizationOf A R₀) (i : K →ₐ[k] K') (v : Fin s → K') {x : K'}
    (hx : x ∈ Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ Set.range v)) :
    ∃ u ∈ A, IsUnitIn R₀ u ∧ i u * x ∈ Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v) := by
  have h1 : IsUnitIn R₀ (1 : K) := ⟨R₀.one_mem, one_ne_zero, by rw [inv_one]; exact R₀.one_mem⟩
  have hmul : ∀ {u w : K}, IsUnitIn R₀ u → IsUnitIn R₀ w → IsUnitIn R₀ (u * w) := fun hu hw =>
    ⟨R₀.mul_mem hu.1 hw.1, mul_ne_zero hu.2.1 hw.2.1, by rw [mul_inv]; exact R₀.mul_mem hu.2.2 hw.2.2⟩
  have hiA : ∀ u ∈ A, i u ∈ Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v) :=
    fun u hu => Algebra.subset_adjoin (Or.inl ⟨u, hu, rfl⟩)
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨a, ha, b, hb, hu, rfl⟩ := hA.2 r hr
      have hb0 : b ≠ 0 := hu.2.1
      have e : b * (a / b) = a := by field_simp
      exact ⟨b, hb, hu, by rw [← map_mul, e]; exact hiA a ha⟩
    · exact ⟨1, A.one_mem, h1, by rw [map_one, one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)⟩
  | algebraMap r => exact ⟨1, A.one_mem, h1, by rw [map_one, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, huU, hx⟩ := hx
    obtain ⟨w, hw, hwU, hy⟩ := hy
    refine ⟨u * w, A.mul_mem hu hw, hmul huU hwU, ?_⟩
    have e : i (u * w) * (x + y) = i w * (i u * x) + i u * (i w * y) := by rw [map_mul]; ring
    rw [e]; exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hiA w hw) hx) (Subalgebra.mul_mem _ (hiA u hu) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu, huU, hx⟩ := hx
    obtain ⟨w, hw, hwU, hy⟩ := hy
    refine ⟨u * w, A.mul_mem hu hw, hmul huU hwU, ?_⟩
    have e : i (u * w) * (x * y) = (i u * x) * (i w * y) := by rw [map_mul]; ring
    rw [e]; exact Subalgebra.mul_mem _ hx hy

theorem isLocalizationOf_localizationUnitNorm (hg : IsGaussExtension i v c η η') (hR' : η'.R = ⊤) {A R₀ : Subalgebra vk.integer K} (hA : IsLocalizationOf A R₀)
    (hcen : η.HasCenter R₀) (hB : ∀ x ∈ Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ Set.range v), η'.v x ≤ 1) :
    IsLocalizationOf (Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v))
      (localizationUnitNorm η' (Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ Set.range v)) hR' hB) := by
  have hAB : Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v) ≤
      Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ Set.range v) :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hA.1))
  have hiA : ∀ u ∈ A, i u ∈ Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v) :=
    fun u hu => Algebra.subset_adjoin (Or.inl ⟨u, hu, rfl⟩)
  have hv1 : ∀ {u : K}, IsUnitIn R₀ u → η'.v (i u) = 1 := fun {u} hU => by
    rw [← hg.1.2]
    exact le_antisymm (hcen.2 _ hU.1).1 (not_lt.1 fun h => (hcen.2 _ hU.1).2.1 h hU)
  refine ⟨hAB.trans (le_localizationUnitNorm hR' hB), ?_⟩
  rintro _ ⟨a, ha, b, hb, hb1, rfl⟩
  obtain ⟨u, hu, huU, hua⟩ := exists_mul_mem_adjoin_of_isLocalizationOf hA i v ha
  obtain ⟨w, hw, hwU, hwb⟩ := exists_mul_mem_adjoin_of_isLocalizationOf hA i v hb
  have hu0 : i u ≠ 0 := fun h => by have := hv1 huU; rw [h, toFun_zero hR'] at this; exact zero_ne_one this
  have hw0 : i w ≠ 0 := fun h => by have := hv1 hwU; rw [h, toFun_zero hR'] at this; exact zero_ne_one this
  have hden := Subalgebra.mul_mem _ (hiA u hu) hwb
  refine ⟨i w * (i u * a), Subalgebra.mul_mem _ (hiA w hw) hua, i u * (i w * b), hden, ?_, ?_⟩
  · refine (isUnitIn_localizationUnitNorm_iff hR' hB (le_localizationUnitNorm hR' hB (hAB hden))).2 ?_
    rw [toFun_mul hR', toFun_mul hR', hv1 huU, hv1 hwU, hb1, one_mul, one_mul]
  · rw [show i w * (i u * a) = (i u * i w) * a by ring, show i u * (i w * b) = (i u * i w) * b by ring,
      mul_div_mul_left _ _ (mul_ne_zero hu0 hw0)]

theorem fg_adjoin_image_union_range {A : Subalgebra vk.integer K} (hA : A.FG) (i : K →ₐ[k] K') (v : Fin s → K') :
    (Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v)).FG := by
  have h : (i '' (A : Set K)) = ((A.map (i.restrictScalars vk.integer) : Subalgebra vk.integer K') : Set K') := by
    rw [Subalgebra.coe_map]; rfl
  rw [Algebra.adjoin_union, h, Algebra.adjoin_eq]
  exact (hA.map _).sup (Subalgebra.fg_def.2 ⟨Set.range v, Set.finite_range v, rfl⟩)

theorem exists_minimal_hasCenter_extension_adjoin (hML : NormBoundOfNonunitsAtLocalization vk) (hV : IsPurelyTranscendentalBy i v) (hg : IsGaussExtension i v c η η') (hc : ∀ a, 0 < c a ∧ c a ≤ 1) (hR : η.R = ⊤) (hR' : η'.R = ⊤)
    (R₀ : Subalgebra vk.integer K) (hcen : η.HasCenter R₀) (hE : IsLocalRingOfFiniteTypeModel R₀) :
    ∃ R₀' : Subalgebra vk.integer K', Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ Set.range v) ≤ R₀' ∧ IsLocalSubalgebra R₀' ∧
      η'.HasCenter R₀' ∧ CoordinateShiftsOnBalls.NonunitsBoundedAwayFromOne η' R₀' ∧ IsLocalRingOfFiniteTypeModel R₀' ∧
      ∀ R : Subalgebra vk.integer K', η'.HasCenter R → i '' (R₀ : Set K) ⊆ R → (∀ a, v a ∈ R) → R₀' ≤ R := by
  have hc0 : ∀ a, 0 ≤ c a := fun a => (hc a).1.le
  have hc1 : ∀ a, c a ≤ 1 := fun a => (hc a).2
  set B := Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ Set.range v)
  have hB : ∀ x ∈ B, η'.v x ≤ 1 := by
    intro x hx
    obtain ⟨P, hP, rfl⟩ := exists_mvPolynomial_eval₂_eq_of_mem_adjoin i v R₀ hx
    refine toFun_eval₂_le_of_coeff_le hg hR' hc0 P 1 zero_le_one fun d => ?_
    have h1 := (hcen.2 _ (hP d)).1
    have h2 := radiusPow_le_one hc0 hc1 d
    have h3 := η.nonneg (P.coeff d)
    nlinarith [radiusPow_nonneg hc0 d]
  obtain ⟨A, hAfg, hAfr, hAs⟩ := hE
  have hLO := isLocalizationOf_localizationUnitNorm hg hR' (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hAs).2 hcen hB
  have hfg' := fg_adjoin_image_union_range hAfg i v
  have hsp : localizationUnitNorm η' B hR' hB ∈ spec (Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v)) :=
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.2 ⟨isLocalSubalgebra_localizationUnitNorm hR' hB, hLO⟩
  refine ⟨localizationUnitNorm η' B hR' hB, le_localizationUnitNorm hR' hB, isLocalSubalgebra_localizationUnitNorm hR' hB, hasCenter_localizationUnitNorm hR' hB, ?_, ⟨_, hfg', ?_, hsp⟩, ?_⟩
  · obtain ⟨p, hp, he⟩ := hsp
    have hcc := hasCenter_localizationUnitNorm hR' hB
    rw [he] at hcc ⊢
    exact hML η' _ p hfg' hp hcc
  · exact isFractionSubalgebra_of_isPurelyTranscendentalBy i v hV A hAfr _ (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
      (fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  · intro R hR hiR hvR
    refine localizationUnitNorm_le hR' hB hR ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ (hx | ⟨a, rfl⟩)
    · exact hiR hx
    · exact hvR a

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
