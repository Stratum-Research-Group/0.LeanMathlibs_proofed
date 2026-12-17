import Desingularization.HahnEmbedding.ExtensionToClosure
import Desingularization.LogResolution.HahnFieldEmbeddings.SystemOfFamilies
open Set

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

section
variable {κ : Type*} [Field κ]

noncomputable def hahnMap {R : Type*} [CommRing R] (f : R →+* κ) : HahnSeries ℝ R →+* Desingularization.AbsorbingWords.RealHahnSeries κ where
  toFun x := (HahnSeries.map x f : HahnSeries ℝ κ)
  map_one' := by
    have := HahnSeries.map_C (Γ := ℝ) (1 : R) f
    rw [map_one, map_one, map_one] at this
    exact this
  map_mul' x y := HahnSeries.map_mul (x := x) (y := y) (f : R →ₙ+* κ)
  map_zero' := Desingularization.AbsorbingWords.RealHahnSeries.ext fun _ => map_zero f
  map_add' x y := HahnSeries.map_add (x := x) (y := y) (f : R →+ κ)

theorem hahnMap_coeff {R : Type*} [CommRing R] (f : R →+* κ) (x : HahnSeries ℝ R) (γ : ℝ) :
    (hahnMap f x).coeff γ = f (x.coeff γ) := rfl

noncomputable def coeffSubring (R : Subring κ) : Subring (Desingularization.AbsorbingWords.RealHahnSeries κ) := (hahnMap R.subtype).range

theorem mem_coeffSubring {R : Subring κ} {x : Desingularization.AbsorbingWords.RealHahnSeries κ} : x ∈ coeffSubring R ↔ ∀ γ, x.coeff γ ∈ R := by
  constructor
  · rintro ⟨y, rfl⟩ γ
    exact (y.coeff γ).2
  · intro h
    refine ⟨⟨fun γ => ⟨x.coeff γ, h γ⟩, x.isPWO_support_coeff.mono fun γ hγ e => hγ (Subtype.ext e)⟩, ?_⟩
    exact Desingularization.AbsorbingWords.RealHahnSeries.ext fun γ => rfl

theorem hahnMap_subtype_injective (R : Subring κ) : Function.Injective (hahnMap R.subtype) := fun x y e =>
  HahnSeries.ext (funext fun γ => Subtype.ext (congrArg (fun z : Desingularization.AbsorbingWords.RealHahnSeries κ => z.coeff γ) e))

noncomputable def coeffSubringEquiv (R : Subring κ) : HahnSeries ℝ R ≃+* coeffSubring R :=
  RingEquiv.ofBijective (hahnMap R.subtype).rangeRestrict
    ⟨fun x y e => hahnMap_subtype_injective R (congrArg Subtype.val e), (hahnMap R.subtype).rangeRestrict_surjective⟩

noncomputable def mapCoeffs (R : Subring κ) (φ : R →+* κ) : coeffSubring R →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  (hahnMap φ).comp ((coeffSubringEquiv R).symm : coeffSubring R →+* HahnSeries ℝ R)

theorem mapCoeffs_coeff (R : Subring κ) (φ : R →+* κ) (x : coeffSubring R) (γ : ℝ) :
    (mapCoeffs R φ x).coeff γ = φ ⟨(x : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff γ, mem_coeffSubring.1 x.2 γ⟩ := by
  have e : (x : Desingularization.AbsorbingWords.RealHahnSeries κ) = hahnMap R.subtype ((coeffSubringEquiv R).symm x) :=
    (congrArg Subtype.val ((coeffSubringEquiv R).apply_symm_apply x)).symm
  change φ (((coeffSubringEquiv R).symm x).coeff γ) = _
  congr 1
  exact Subtype.ext (congrArg (fun z : Desingularization.AbsorbingWords.RealHahnSeries κ => z.coeff γ) e).symm

theorem isClosed_coeffSubring (R : Subring κ) : IsClosed (coeffSubring R : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) := by
  refine isClosed_of_closure_subset fun x hx => mem_coeffSubring.2 fun γ => ?_
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx (Real.exp (-γ)) (Real.exp_pos _)
  rw [dist_eq_norm] at hd
  have := Desingularization.AbsorbingWords.RealHahnSeries.norm_lt_exp_neg_iff.1 hd γ le_rfl
  rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_sub, sub_eq_zero] at this
  rw [this]
  exact mem_coeffSubring.1 hy γ

theorem norm_mapCoeffs_le (R : Subring κ) (φ : R →+* κ) (x : coeffSubring R) : ‖mapCoeffs R φ x‖ ≤ ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ :=
  Desingularization.AbsorbingWords.RealHahnSeries.norm_le_norm_of_support_subset fun γ h => by
    rw [mapCoeffs_coeff]
    have : (⟨(x : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff γ, mem_coeffSubring.1 x.2 γ⟩ : R) = 0 := Subtype.ext h
    rw [this, map_zero]

theorem continuous_mapCoeffs (R : Subring κ) (φ : R →+* κ) : Continuous (mapCoeffs R φ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
  exact norm_mapCoeffs_le R φ (a - b)

theorem mapCoeffs_eq_self (R : Subring κ) (φ : R →+* κ) (x : coeffSubring R)
    (h : ∀ γ, φ ⟨(x : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff γ, mem_coeffSubring.1 x.2 γ⟩ = (x : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff γ) : mapCoeffs R φ x = x :=
  Desingularization.AbsorbingWords.RealHahnSeries.ext fun γ => by rw [mapCoeffs_coeff, h]

theorem single_mem_coeffSubring {R : Subring κ} (γ : ℝ) {c : κ} (hc : c ∈ R) : Desingularization.AbsorbingWords.RealHahnSeries.single γ c ∈ coeffSubring R :=
  mem_coeffSubring.2 fun δ => by
    by_cases h : δ = γ
    · subst h; rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_single_same]; exact hc
    · rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_single_of_ne h]; exact R.zero_mem

theorem C_mem_coeffSubring {R : Subring κ} {c : κ} (hc : c ∈ R) : Desingularization.AbsorbingWords.RealHahnSeries.C c ∈ coeffSubring R := single_mem_coeffSubring 0 hc

theorem mapCoeffs_C (R : Subring κ) (φ : R →+* κ) {c : κ} (hc : c ∈ R) :
    mapCoeffs R φ ⟨Desingularization.AbsorbingWords.RealHahnSeries.C c, C_mem_coeffSubring hc⟩ = Desingularization.AbsorbingWords.RealHahnSeries.C (φ ⟨c, hc⟩) := Desingularization.AbsorbingWords.RealHahnSeries.ext fun γ => by
  rw [mapCoeffs_coeff]
  by_cases h : γ = 0
  · subst h; simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]
  · rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_of_ne_zero h (φ ⟨c, hc⟩)]
    convert map_zero φ
    exact Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_of_ne_zero h c

theorem inv_mem_coeffSubring {R : Subring κ} {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : x ∈ coeffSubring R) (h0 : x ≠ 0) {d : κ} (hd : d ∈ R)
    (hdx : d * x.coeff x.order = 1) : x⁻¹ ∈ coeffSubring R := by
  set s := Desingularization.AbsorbingWords.RealHahnSeries.single (-x.order) d
  have hs0 : s ≠ 0 := by
    intro e
    have := congrArg (fun z : Desingularization.AbsorbingWords.RealHahnSeries κ => z.coeff (-x.order)) e
    simp only [s, Desingularization.AbsorbingWords.RealHahnSeries.coeff_single_same, Desingularization.AbsorbingWords.RealHahnSeries.coeff_zero] at this
    rw [this, zero_mul] at hdx
    exact zero_ne_one hdx
  have hz : s * x ∈ coeffSubring R := (coeffSubring R).mul_mem (single_mem_coeffSubring _ hd) hx
  have hc : ∀ δ, (s * x).coeff δ = d * x.coeff (δ + x.order) := fun δ => by
    have := HahnSeries.coeff_single_mul_add (r := d) (x := (x : HahnSeries ℝ κ)) (a := δ + x.order)
      (b := -x.order)
    rw [add_neg_cancel_right] at this
    exact this
  have h1 : ‖1 - s * x‖ < 1 := Desingularization.AbsorbingWords.RealHahnSeries.norm_lt_one_iff.2 fun δ hδ => by
    rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_sub, hc]
    rcases hδ.lt_or_eq with hδ | rfl
    · rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_eq_zero_of_lt_order (x := x) (γ := δ + x.order) (by linarith), mul_zero, sub_zero]
      exact Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_of_ne_zero hδ.ne 1
    · rw [zero_add, hdx, sub_eq_zero]
      exact Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero 1
  have h2 := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.inv_mem_of_isClosed_of_norm_one_sub_lt (isClosed_coeffSubring R) hz h1
  have : x⁻¹ = (s * x)⁻¹ * s := by
    rw [mul_inv, mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  rw [this]
  exact (coeffSubring R).mul_mem h2 (single_mem_coeffSubring _ hd)

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup
