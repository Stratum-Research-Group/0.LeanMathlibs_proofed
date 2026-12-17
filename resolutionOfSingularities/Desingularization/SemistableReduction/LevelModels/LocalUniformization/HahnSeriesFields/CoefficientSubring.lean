import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ClosureExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedClassResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.BasePointStabilizer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicCoefficientClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TypeStabilizer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConnectedSubgroup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConnectedSubgroupCommutator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SolvableTorsionNilpotent
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure

section
variable {κ : Type*} [Field κ]

noncomputable def mapCoeff {R : Type*} [CommRing R] (f : R →+* κ) : HahnSeries ℝ R →+* RealHahnSeriesField κ where
  toFun x := (HahnSeries.map x f : HahnSeries ℝ κ)
  map_one' := by
    have := HahnSeries.map_C (Γ := ℝ) (1 : R) f
    rw [map_one, map_one, map_one] at this
    exact this
  map_mul' x y := HahnSeries.map_mul (x := x) (y := y) (f : R →ₙ+* κ)
  map_zero' := RealHahnSeriesField.ext fun _ => map_zero f
  map_add' x y := HahnSeries.map_add (x := x) (y := y) (f : R →+ κ)

theorem coeff_mapCoeff {R : Type*} [CommRing R] (f : R →+* κ) (x : HahnSeries ℝ R) (γ : ℝ) :
    (mapCoeff f x).coeff γ = f (x.coeff γ) := rfl

noncomputable def coeffSubring (R : Subring κ) : Subring (RealHahnSeriesField κ) := (mapCoeff R.subtype).range

theorem mem_coeffSubring {R : Subring κ} {x : RealHahnSeriesField κ} : x ∈ coeffSubring R ↔ ∀ γ, x.coeff γ ∈ R := by
  constructor
  · rintro ⟨y, rfl⟩ γ
    exact (y.coeff γ).2
  · intro h
    refine ⟨⟨fun γ => ⟨x.coeff γ, h γ⟩, x.isPWO_support.mono fun γ hγ e => hγ (Subtype.ext e)⟩, ?_⟩
    exact RealHahnSeriesField.ext fun γ => rfl

theorem mapCoeff_subtype_injective (R : Subring κ) : Function.Injective (mapCoeff R.subtype) := fun x y e =>
  HahnSeries.ext (funext fun γ => Subtype.ext (congrArg (fun z : RealHahnSeriesField κ => z.coeff γ) e))

noncomputable def equivCoeffSubring (R : Subring κ) : HahnSeries ℝ R ≃+* coeffSubring R :=
  RingEquiv.ofBijective (mapCoeff R.subtype).rangeRestrict
    ⟨fun x y e => mapCoeff_subtype_injective R (congrArg Subtype.val e), (mapCoeff R.subtype).rangeRestrict_surjective⟩

noncomputable def mapCoeffSubring (R : Subring κ) (φ : R →+* κ) : coeffSubring R →+* RealHahnSeriesField κ :=
  (mapCoeff φ).comp ((equivCoeffSubring R).symm : coeffSubring R →+* HahnSeries ℝ R)

theorem coeff_mapCoeffSubring (R : Subring κ) (φ : R →+* κ) (x : coeffSubring R) (γ : ℝ) :
    (mapCoeffSubring R φ x).coeff γ = φ ⟨(x : RealHahnSeriesField κ).coeff γ, mem_coeffSubring.1 x.2 γ⟩ := by
  have e : (x : RealHahnSeriesField κ) = mapCoeff R.subtype ((equivCoeffSubring R).symm x) :=
    (congrArg Subtype.val ((equivCoeffSubring R).apply_symm_apply x)).symm
  change φ (((equivCoeffSubring R).symm x).coeff γ) = _
  congr 1
  exact Subtype.ext (congrArg (fun z : RealHahnSeriesField κ => z.coeff γ) e).symm

theorem isClosed_coeffSubring (R : Subring κ) : IsClosed (coeffSubring R : Set (RealHahnSeriesField κ)) := by
  refine isClosed_of_closure_subset fun x hx => mem_coeffSubring.2 fun γ => ?_
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx (Real.exp (-γ)) (Real.exp_pos _)
  rw [dist_eq_norm] at hd
  have := RealHahnSeriesField.norm_lt_exp_iff.1 hd γ le_rfl
  rw [RealHahnSeriesField.coeff_sub, sub_eq_zero] at this
  rw [this]
  exact mem_coeffSubring.1 hy γ

theorem norm_mapCoeffSubring_le (R : Subring κ) (φ : R →+* κ) (x : coeffSubring R) : ‖mapCoeffSubring R φ x‖ ≤ ‖(x : RealHahnSeriesField κ)‖ :=
  RealHahnSeriesField.norm_le_norm_of_support_subset fun γ h => by
    rw [coeff_mapCoeffSubring]
    have : (⟨(x : RealHahnSeriesField κ).coeff γ, mem_coeffSubring.1 x.2 γ⟩ : R) = 0 := Subtype.ext h
    rw [this, map_zero]

theorem continuous_mapCoeffSubring (R : Subring κ) (φ : R →+* κ) : Continuous (mapCoeffSubring R φ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
  exact norm_mapCoeffSubring_le R φ (a - b)

theorem mapCoeffSubring_eq_self (R : Subring κ) (φ : R →+* κ) (x : coeffSubring R)
    (h : ∀ γ, φ ⟨(x : RealHahnSeriesField κ).coeff γ, mem_coeffSubring.1 x.2 γ⟩ = (x : RealHahnSeriesField κ).coeff γ) : mapCoeffSubring R φ x = x :=
  RealHahnSeriesField.ext fun γ => by rw [coeff_mapCoeffSubring, h]

theorem single_mem_coeffSubring {R : Subring κ} (γ : ℝ) {c : κ} (hc : c ∈ R) : RealHahnSeriesField.single γ c ∈ coeffSubring R :=
  mem_coeffSubring.2 fun δ => by
    by_cases h : δ = γ
    · subst h; rw [RealHahnSeriesField.coeff_single_same]; exact hc
    · rw [RealHahnSeriesField.coeff_single_of_ne h]; exact R.zero_mem

theorem C_mem_coeffSubring {R : Subring κ} {c : κ} (hc : c ∈ R) : RealHahnSeriesField.C c ∈ coeffSubring R := single_mem_coeffSubring 0 hc

theorem mapCoeffSubring_C (R : Subring κ) (φ : R →+* κ) {c : κ} (hc : c ∈ R) :
    mapCoeffSubring R φ ⟨RealHahnSeriesField.C c, C_mem_coeffSubring hc⟩ = RealHahnSeriesField.C (φ ⟨c, hc⟩) := RealHahnSeriesField.ext fun γ => by
  rw [coeff_mapCoeffSubring]
  by_cases h : γ = 0
  · subst h; simp only [RealHahnSeriesField.coeff_C_zero]
  · rw [RealHahnSeriesField.coeff_C_of_ne h (φ ⟨c, hc⟩)]
    convert map_zero φ
    exact RealHahnSeriesField.coeff_C_of_ne h c

theorem inv_mem_coeffSubring {R : Subring κ} {x : RealHahnSeriesField κ} (hx : x ∈ coeffSubring R) (h0 : x ≠ 0) {d : κ} (hd : d ∈ R)
    (hdx : d * x.coeff x.order = 1) : x⁻¹ ∈ coeffSubring R := by
  set s := RealHahnSeriesField.single (-x.order) d
  have hs0 : s ≠ 0 := by
    intro e
    have := congrArg (fun z : RealHahnSeriesField κ => z.coeff (-x.order)) e
    simp only [s, RealHahnSeriesField.coeff_single_same, RealHahnSeriesField.coeff_zero] at this
    rw [this, zero_mul] at hdx
    exact zero_ne_one hdx
  have hz : s * x ∈ coeffSubring R := (coeffSubring R).mul_mem (single_mem_coeffSubring _ hd) hx
  have hc : ∀ δ, (s * x).coeff δ = d * x.coeff (δ + x.order) := fun δ => by
    have := HahnSeries.coeff_single_mul_add (r := d) (x := (x : HahnSeries ℝ κ)) (a := δ + x.order)
      (b := -x.order)
    rw [add_neg_cancel_right] at this
    exact this
  have h1 : ‖1 - s * x‖ < 1 := RealHahnSeriesField.norm_lt_one_iff.2 fun δ hδ => by
    rw [RealHahnSeriesField.coeff_sub, hc]
    rcases hδ.lt_or_eq with hδ | rfl
    · rw [RealHahnSeriesField.coeff_eq_zero_of_lt_order (x := x) (γ := δ + x.order) (by linarith), mul_zero, sub_zero]
      exact RealHahnSeriesField.coeff_C_of_ne hδ.ne 1
    · rw [zero_add, hdx, sub_eq_zero]
      exact RealHahnSeriesField.coeff_C_zero 1
  have h2 := inv_mem_of_isClosed_of_norm_one_sub_lt_one (isClosed_coeffSubring R) hz h1
  have : x⁻¹ = (s * x)⁻¹ * s := by
    rw [mul_inv, mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  rw [this]
  exact (coeffSubring R).mul_mem h2 (single_mem_coeffSubring _ hd)

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
