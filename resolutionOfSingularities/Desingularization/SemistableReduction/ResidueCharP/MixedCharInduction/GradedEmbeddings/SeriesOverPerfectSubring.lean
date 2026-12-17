import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CoefficientSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.C RealHahnSeriesField.coeff_C_of_ne RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.coeff_eq_zero_of_lt_order RealHahnSeriesField.coeff_single_of_ne RealHahnSeriesField.coeff_single_same RealHahnSeriesField.coeff_sub RealHahnSeriesField.coeff_zero RealHahnSeriesField.ext RealHahnSeriesField.norm_le_norm_of_support_subset RealHahnSeriesField.norm_lt_exp_iff RealHahnSeriesField.norm_lt_one_iff RealHahnSeriesField.single
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure hiding C_mem_coeffSubring coeffSubring mapCoeffSubring mapCoeffSubring_C coeff_mapCoeffSubring continuous_mapCoeffSubring mapCoeffSubring_eq_self equivCoeffSubring mapCoeff mapCoeff_subtype_injective inv_mem_coeffSubring isClosed_coeffSubring mem_coeffSubring norm_mapCoeffSubring_le single_mem_coeffSubring
section
variable {κ : Type*} [Field κ] [TeichmullerSeries.Parameters κ]

class IsPerfectSubring (R : Subring κ) : Prop where
  root : ∀ a ∈ R, ∃ b ∈ R, b ^ TeichmullerSeries.Parameters.p κ = a

instance instCharPSubring (R : Subring κ) : CharP R (TeichmullerSeries.Parameters.p κ) :=
  (RingHom.charP_iff R.subtype Subtype.val_injective _).2 inferInstance

instance instPerfectRingSubring (R : Subring κ) [h : IsPerfectSubring R] : PerfectRing R (TeichmullerSeries.Parameters.p κ) :=
  PerfectRing.ofSurjective R _ fun a => by
    obtain ⟨b, hb, e⟩ := h.root a a.2
    exact ⟨⟨b, hb⟩, Subtype.ext e⟩

noncomputable instance instModelSubring (R : Subring κ) [IsPerfectSubring R] : TeichmullerSeries.RingModel (TeichmullerSeries.Parameters.p κ) (TeichmullerSeries.Parameters.e κ) R :=
  (TeichmullerSeries.pAdicHahnSeriesFieldProperties.modelEx _ _ TeichmullerSeries.Parameters.e_pos R).some

abbrev SeriesOfSubring (R : Subring κ) := TeichmullerSeries (TeichmullerSeries.Parameters.p κ) (TeichmullerSeries.Parameters.e κ) R

noncomputable def seriesMap {R : Subring κ} [IsPerfectSubring R] (f : R →+* κ) : SeriesOfSubring R →+* OfResidueField κ := TeichmullerSeries.mapRingHom TeichmullerSeries.pAdicHahnSeriesFieldProperties.mapIsRingHom TeichmullerSeries.Parameters.e_pos f

theorem coeff_seriesMap {R : Subring κ} [IsPerfectSubring R] (f : R →+* κ) (x : SeriesOfSubring R) (γ : ℝ) : (seriesMap f x).coeff γ = f (x.coeff γ) := rfl

noncomputable def seriesWithCoeffsIn (R : Subring κ) [IsPerfectSubring R] : Subring (OfResidueField κ) := (seriesMap R.subtype).range

theorem mem_seriesWithCoeffsIn {R : Subring κ} [IsPerfectSubring R] {x : OfResidueField κ} : x ∈ seriesWithCoeffsIn R ↔ ∀ γ, x.coeff γ ∈ R := by
  constructor
  · rintro ⟨y, rfl⟩ γ
    exact (y.coeff γ).2
  · intro h
    exact ⟨TeichmullerSeries.mk (fun γ => ⟨x.coeff γ, h γ⟩) (x.isWF_support.mono fun γ hγ e => hγ (Subtype.ext e)), TeichmullerSeries.ext fun γ => rfl⟩

theorem seriesMap_subtype_injective (R : Subring κ) [IsPerfectSubring R] : Function.Injective (seriesMap R.subtype) := fun _ _ e =>
  TeichmullerSeries.ext fun γ => Subtype.ext (congrArg (fun z : OfResidueField κ => z.coeff γ) e)

noncomputable def seriesEquivCoeffsIn (R : Subring κ) [IsPerfectSubring R] : SeriesOfSubring R ≃+* seriesWithCoeffsIn R :=
  RingEquiv.ofBijective (seriesMap R.subtype).rangeRestrict
    ⟨fun _ _ e => seriesMap_subtype_injective R (congrArg Subtype.val e), (seriesMap R.subtype).rangeRestrict_surjective⟩

noncomputable def mapCoeffsIn (R : Subring κ) [IsPerfectSubring R] (φ : R →+* κ) : seriesWithCoeffsIn R →+* OfResidueField κ :=
  (seriesMap φ).comp ((seriesEquivCoeffsIn R).symm : seriesWithCoeffsIn R →+* SeriesOfSubring R)

theorem coeff_mapCoeffsIn (R : Subring κ) [IsPerfectSubring R] (φ : R →+* κ) (x : seriesWithCoeffsIn R) (γ : ℝ) :
    (mapCoeffsIn R φ x).coeff γ = φ ⟨(x : OfResidueField κ).coeff γ, mem_seriesWithCoeffsIn.1 x.2 γ⟩ := by
  have e : (x : OfResidueField κ) = seriesMap R.subtype ((seriesEquivCoeffsIn R).symm x) :=
    (congrArg Subtype.val ((seriesEquivCoeffsIn R).apply_symm_apply x)).symm
  change φ (((seriesEquivCoeffsIn R).symm x).coeff γ) = _
  congr 1
  exact Subtype.ext (congrArg (fun z : OfResidueField κ => z.coeff γ) e).symm

theorem isClosed_seriesWithCoeffsIn (R : Subring κ) [IsPerfectSubring R] : IsClosed (seriesWithCoeffsIn R : Set (OfResidueField κ)) := by
  refine isClosed_of_closure_subset fun x hx => mem_seriesWithCoeffsIn.2 fun γ => ?_
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx (Real.exp (-γ)) (Real.exp_pos _)
  rw [dist_eq_norm] at hd
  rw [TeichmullerSeries.norm_sub_lt_exp_neg_iff.1 hd γ le_rfl]
  exact mem_seriesWithCoeffsIn.1 hy γ

theorem norm_mapCoeffsIn_le (R : Subring κ) [IsPerfectSubring R] (φ : R →+* κ) (x : seriesWithCoeffsIn R) : ‖mapCoeffsIn R φ x‖ ≤ ‖(x : OfResidueField κ)‖ :=
  TeichmullerSeries.norm_le_of_support_subset fun γ h => by
    rw [coeff_mapCoeffsIn]
    have : (⟨(x : OfResidueField κ).coeff γ, mem_seriesWithCoeffsIn.1 x.2 γ⟩ : R) = 0 := Subtype.ext h
    rw [this, map_zero]

theorem continuous_mapCoeffsIn (R : Subring κ) [IsPerfectSubring R] (φ : R →+* κ) : Continuous (mapCoeffsIn R φ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
  exact norm_mapCoeffsIn_le R φ (a - b)

theorem mapCoeffsIn_eq_self (R : Subring κ) [IsPerfectSubring R] (φ : R →+* κ) (x : seriesWithCoeffsIn R)
    (h : ∀ γ, φ ⟨(x : OfResidueField κ).coeff γ, mem_seriesWithCoeffsIn.1 x.2 γ⟩ = (x : OfResidueField κ).coeff γ) : mapCoeffsIn R φ x = x :=
  TeichmullerSeries.ext fun γ => by rw [coeff_mapCoeffsIn, h]

theorem singleOfResidueField_mem_seriesWithCoeffsIn {R : Subring κ} [IsPerfectSubring R] (γ : ℝ) {c : κ} (hc : c ∈ R) : TeichmullerSeries.singleOfResidueField γ c ∈ seriesWithCoeffsIn R :=
  mem_seriesWithCoeffsIn.2 fun δ => by
    by_cases h : δ = γ
    · subst h; rw [TeichmullerSeries.coeff_singleOfResidueField_same]; exact hc
    · rw [TeichmullerSeries.coeff_singleOfResidueField_of_ne h]; exact R.zero_mem

theorem teichmullerHom_mem_seriesWithCoeffsIn {R : Subring κ} [IsPerfectSubring R] {c : κ} (hc : c ∈ R) : TeichmullerSeries.teichmullerHom c ∈ seriesWithCoeffsIn R := singleOfResidueField_mem_seriesWithCoeffsIn 0 hc

theorem mapCoeffsIn_teichmullerHom (R : Subring κ) [IsPerfectSubring R] (φ : R →+* κ) {c : κ} (hc : c ∈ R) :
    mapCoeffsIn R φ ⟨TeichmullerSeries.teichmullerHom c, teichmullerHom_mem_seriesWithCoeffsIn hc⟩ = TeichmullerSeries.teichmullerHom (φ ⟨c, hc⟩) := TeichmullerSeries.ext fun γ => by
  rw [coeff_mapCoeffsIn]
  by_cases h : γ = 0
  · subst h; simp only [TeichmullerSeries.coeff_teichmullerHom_zero]
  · rw [TeichmullerSeries.coeff_teichmullerHom_of_ne_zero h (φ ⟨c, hc⟩)]
    convert map_zero φ
    exact TeichmullerSeries.coeff_teichmullerHom_of_ne_zero h c

theorem inv_mem_seriesWithCoeffsIn {R : Subring κ} [IsPerfectSubring R] {x : OfResidueField κ} (hx : x ∈ seriesWithCoeffsIn R) (h0 : x ≠ 0) {d : κ} (hd : d ∈ R)
    (hdx : d * x.coeff x.order = 1) : x⁻¹ ∈ seriesWithCoeffsIn R := by
  set s := TeichmullerSeries.singleOfResidueField (-x.order) d
  have hs0 : s ≠ 0 := by
    intro e
    have := congrArg (fun z : OfResidueField κ => z.coeff (-x.order)) e
    simp only [s, TeichmullerSeries.coeff_singleOfResidueField_same, TeichmullerSeries.coeff_zero] at this
    rw [this, zero_mul] at hdx
    exact zero_ne_one hdx
  have hz : s * x ∈ seriesWithCoeffsIn R := (seriesWithCoeffsIn R).mul_mem (singleOfResidueField_mem_seriesWithCoeffsIn _ hd) hx
  have hc : ∀ δ, (s * x).coeff δ = d * x.coeff (δ + x.order) := fun δ => by
    have := TeichmullerSeries.pAdicHahnSeriesFieldProperties.singleMulCoeff _ _ TeichmullerSeries.Parameters.e_pos κ (-x.order) (δ + x.order) d x
    rw [neg_add_cancel_comm_assoc] at this
    exact this
  have h1 : ‖1 - s * x‖ < 1 := TeichmullerSeries.norm_sub_lt_one_iff.2 fun δ hδ => by
    rw [hc, ← map_one TeichmullerSeries.teichmullerHom]
    rcases hδ.lt_or_eq with hδ | rfl
    · rw [TeichmullerSeries.coeff_eq_zero_of_lt_order (x := x) (g := δ + x.order) (by linarith), mul_zero]
      exact TeichmullerSeries.coeff_teichmullerHom_of_ne_zero hδ.ne 1
    · rw [zero_add, hdx]
      exact TeichmullerSeries.coeff_teichmullerHom_zero 1
  have h2 := inv_mem_of_isClosed_of_norm_one_sub_lt_one (isClosed_seriesWithCoeffsIn R) hz h1
  have : x⁻¹ = (s * x)⁻¹ * s := by
    rw [mul_inv, mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  rw [this]
  exact (seriesWithCoeffsIn R).mul_mem h2 (singleOfResidueField_mem_seriesWithCoeffsIn _ hd)

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ClosureEvaluation
