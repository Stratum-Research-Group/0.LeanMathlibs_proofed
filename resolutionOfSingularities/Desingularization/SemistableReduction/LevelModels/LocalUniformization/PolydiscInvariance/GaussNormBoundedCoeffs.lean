import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IsometricEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundedAlgebraicSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem toFun_zero (η : SeminormPoint vk K) : η.v 0 = 0 :=
  (η.supp 0 η.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem mem_support_of_support_eq_top {η : SeminormPoint vk K} (hR : η.R = ⊤) (x : K) : x ∈ η.R := by
  rw [hR]
  trivial

theorem toFun_eq_zero_iff {η : SeminormPoint vk K} (hR : η.R = ⊤) {x : K} : η.v x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact ((η.supp x (mem_support_of_support_eq_top hR x)).1 h) ⟨mem_support_of_support_eq_top hR x, hx, mem_support_of_support_eq_top hR _⟩
  · rintro rfl
    exact toFun_zero η

theorem radiusPow_one (d : σ →₀ ℕ) : radiusPow (fun _ => (1 : ℝ)) d = 1 := by
  simp [radiusPow, Finsupp.prod]

theorem isBoundedOnPolydisc_one_iff {η : SeminormPoint vk K} (hR : η.R = ⊤) {F : MvPowerSeries σ K} {t : ℝ} :
    IsBoundedOnPolydisc η (fun _ => 1) F t ↔ ∀ d, η.v (coeff d F) ≤ t := by
  constructor
  · rintro ⟨-, h⟩ d
    simpa [radiusPow_one] using h d
  · intro h
    exact ⟨fun d => mem_support_of_support_eq_top hR _, fun d => by simpa [radiusPow_one] using h d⟩

def IsBoundedCoeff (η : SeminormPoint vk K) (F : MvPowerSeries σ K) : Prop := ∃ t, ∀ d, η.v (coeff d F) ≤ t

variable {η : SeminormPoint vk K}

theorem bddAbove_range_toFun_coeff {F : MvPowerSeries σ K} (h : IsBoundedCoeff η F) :
    BddAbove (Set.range fun d => η.v (coeff d F)) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, by rintro _ ⟨d, rfl⟩; exact ht d⟩

theorem gaussNorm_eq_iSup (F : MvPowerSeries σ K) : gaussNorm η F = ⨆ d, η.v (coeff d F) := rfl

theorem toFun_coeff_le_gaussNorm {F : MvPowerSeries σ K} (h : IsBoundedCoeff η F) (d : σ →₀ ℕ) : η.v (coeff d F) ≤ gaussNorm η F :=
  le_ciSup (bddAbove_range_toFun_coeff h) d

theorem gaussNorm_le {F : MvPowerSeries σ K} {t : ℝ} (h : ∀ d, η.v (coeff d F) ≤ t) : gaussNorm η F ≤ t :=
  ciSup_le h

theorem gaussNorm_nonneg (F : MvPowerSeries σ K) : 0 ≤ gaussNorm η F := Real.iSup_nonneg fun _ => η.nonneg _

theorem isBoundedOnPolydisc_one_gaussNorm (hR : η.R = ⊤) {F : MvPowerSeries σ K} (h : IsBoundedCoeff η F) : IsBoundedOnPolydisc η (fun _ => 1) F (gaussNorm η F) :=
  (isBoundedOnPolydisc_one_iff hR).2 (toFun_coeff_le_gaussNorm h)

theorem isBoundedCoeff_add (hR : η.R = ⊤) {F G : MvPowerSeries σ K} (hF : IsBoundedCoeff η F) (hG : IsBoundedCoeff η G) :
    IsBoundedCoeff η (F + G) := by
  obtain ⟨s, hs⟩ := hF
  obtain ⟨t, ht⟩ := hG
  refine ⟨max s t, fun d => ?_⟩
  rw [map_add]
  exact (η.add _ (mem_support_of_support_eq_top hR _) _ (mem_support_of_support_eq_top hR _)).trans (max_le_max (hs d) (ht d))

theorem isBoundedCoeff_mul (hG : WeightedBoundProperties vk) (hR : η.R = ⊤) [Finite σ] {F G : MvPowerSeries σ K} (hF : IsBoundedCoeff η F)
    (hG' : IsBoundedCoeff η G) : IsBoundedCoeff η (F * G) :=
  ⟨_, (isBoundedOnPolydisc_one_iff hR).1 (hG.mul (fun _ => zero_le_one) (isBoundedOnPolydisc_one_gaussNorm hR hF) (isBoundedOnPolydisc_one_gaussNorm hR hG'))⟩

theorem isBoundedCoeff_C (f : K) : IsBoundedCoeff η (C f : MvPowerSeries σ K) := by
  classical
  refine ⟨max (η.v f) 0, fun d => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact le_max_left _ _
  · rw [toFun_zero]
    exact le_max_right _ _

theorem isBoundedCoeff_X (i : σ) : IsBoundedCoeff η (X i : MvPowerSeries σ K) := by
  classical
  refine ⟨1, fun d => ?_⟩
  rw [coeff_X]
  split_ifs
  · rw [η.one]
  · rw [toFun_zero]
    exact zero_le_one

def boundedSubalgebra (hG : WeightedBoundProperties vk) (hR : η.R = ⊤) (σ : Type) [Finite σ] : Subalgebra vk.integer (MvPowerSeries σ K) where
  carrier := {F | IsBoundedCoeff η F}
  mul_mem' := fun hF hG' => isBoundedCoeff_mul hG hR hF hG'
  add_mem' := fun hF hG' => isBoundedCoeff_add hR hF hG'
  algebraMap_mem' := fun c => by
    rw [MvPowerSeries.algebraMap_apply]
    exact isBoundedCoeff_C _

theorem gaussNorm_mul (hG : WeightedBoundProperties vk) (hR : η.R = ⊤) [Finite σ] {F G : MvPowerSeries σ K} (hF : IsBoundedCoeff η F)
    (hG' : IsBoundedCoeff η G) : gaussNorm η (F * G) = gaussNorm η F * gaussNorm η G := by
  have h1 := hG.mul (fun _ => zero_le_one) (isBoundedOnPolydisc_one_gaussNorm hR hF) (isBoundedOnPolydisc_one_gaussNorm hR hG')
  refine le_antisymm (gaussNorm_le ((isBoundedOnPolydisc_one_iff hR).1 h1)) ?_
  have hFG : IsBoundedCoeff η (F * G) := isBoundedCoeff_mul hG hR hF hG'
  have key : ∀ d e, η.v (coeff d F) * η.v (coeff e G) ≤ gaussNorm η (F * G) := by
    intro d e
    simpa [radiusPow_one] using hG.cancel (fun _ => zero_le_one) (isBoundedOnPolydisc_one_gaussNorm hR hF) (isBoundedOnPolydisc_one_gaussNorm hR hG') (isBoundedOnPolydisc_one_gaussNorm hR hFG) d e
  rw [gaussNorm_eq_iSup F, Real.iSup_mul_of_nonneg (gaussNorm_nonneg G)]
  refine ciSup_le fun d => ?_
  rw [gaussNorm_eq_iSup G, Real.mul_iSup_of_nonneg (η.nonneg _)]
  exact ciSup_le fun e => key d e

theorem gaussNorm_add_le (hR : η.R = ⊤) {F G : MvPowerSeries σ K} (hF : IsBoundedCoeff η F) (hG : IsBoundedCoeff η G) :
    gaussNorm η (F + G) ≤ max (gaussNorm η F) (gaussNorm η G) := by
  refine gaussNorm_le fun d => ?_
  rw [map_add]
  exact (η.add _ (mem_support_of_support_eq_top hR _) _ (mem_support_of_support_eq_top hR _)).trans (max_le_max (toFun_coeff_le_gaussNorm hF d) (toFun_coeff_le_gaussNorm hG d))

theorem gaussNorm_zero : gaussNorm η (0 : MvPowerSeries σ K) = 0 :=
  le_antisymm (gaussNorm_le fun d => by rw [map_zero, toFun_zero]) (gaussNorm_nonneg _)

theorem gaussNorm_one : gaussNorm η (1 : MvPowerSeries σ K) = 1 := by
  classical
  have hb : ∀ d, η.v (coeff d (1 : MvPowerSeries σ K)) ≤ 1 := by
    intro d
    rw [coeff_one]
    split_ifs
    · rw [η.one]
    · rw [toFun_zero]
      exact zero_le_one
  refine le_antisymm (gaussNorm_le hb) ?_
  have := toFun_coeff_le_gaussNorm ⟨1, hb⟩ (0 : σ →₀ ℕ)
  rwa [coeff_zero_one, η.one] at this

theorem gaussNorm_C (f : K) : gaussNorm η (C f : MvPowerSeries σ K) = η.v f := by
  classical
  refine le_antisymm (gaussNorm_le fun d => ?_) ?_
  · rw [coeff_C]
    split_ifs
    · exact le_rfl
    · rw [toFun_zero]
      exact η.nonneg _
  · have := toFun_coeff_le_gaussNorm (isBoundedCoeff_C (η := η) (σ := σ) f) 0
    rwa [coeff_zero_C] at this

theorem eq_zero_of_gaussNorm_eq_zero (hR : η.R = ⊤) {F : MvPowerSeries σ K} (hF : IsBoundedCoeff η F) (h : gaussNorm η F = 0) : F = 0 := by
  ext d
  rw [map_zero, ← toFun_eq_zero_iff hR]
  exact le_antisymm (h ▸ toFun_coeff_le_gaussNorm hF d) (η.nonneg _)

noncomputable def gaussValuation (hG : WeightedBoundProperties vk) (hR : η.R = ⊤) [Finite σ] (E : Subalgebra vk.integer (MvPowerSeries σ K))
    (hE : E ≤ boundedSubalgebra hG hR σ) : Valuation E ℝ≥0 where
  toFun F := ⟨gaussNorm η F.1, gaussNorm_nonneg _⟩
  map_zero' := NNReal.eq gaussNorm_zero
  map_one' := NNReal.eq gaussNorm_one
  map_mul' F G := NNReal.eq (gaussNorm_mul hG hR (hE F.2) (hE G.2))
  map_add_le_max' F G := by
    show gaussNorm η (F.1 + G.1) ≤ max (gaussNorm η F.1) (gaussNorm η G.1)
    exact gaussNorm_add_le hR (hE F.2) (hE G.2)

theorem coe_gaussValuation (hG : WeightedBoundProperties vk) (hR : η.R = ⊤) [Finite σ] (E : Subalgebra vk.integer (MvPowerSeries σ K))
    (hE : E ≤ boundedSubalgebra hG hR σ) (F : E) : ((gaussValuation hG hR E hE F : ℝ≥0) : ℝ) = gaussNorm η F.1 := rfl

theorem eq_zero_of_gaussValuation_eq_zero (hG : WeightedBoundProperties vk) (hR : η.R = ⊤) [Finite σ] (E : Subalgebra vk.integer (MvPowerSeries σ K))
    (hE : E ≤ boundedSubalgebra hG hR σ) {F : E} (h : gaussValuation hG hR E hE F = 0) : F = 0 := by
  have : gaussNorm η F.1 = 0 := by
    rw [← coe_gaussValuation hG hR E hE, h]
    rfl
  exact Subtype.ext (eq_zero_of_gaussNorm_eq_zero hR (hE F.2) this)
