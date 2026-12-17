import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ResidueDerivation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNorm
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

def integralSubring : Subring U.O where
  carrier := {c | Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c : series j P)}
  one_mem' := fun I => by
    change ‖MvPowerSeries.coeff I (1 : series j P)‖ ≤ 1
    rw [MvPowerSeries.coeff_one]; split_ifs <;> simp
  mul_mem' := by
    intro a b ha hb I
    classical
    have := SeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one ha hb I
    simpa using this
  zero_mem' := fun I => by simp
  add_mem' := by
    intro a b ha hb I
    change ‖MvPowerSeries.coeff I ((a : series j P) + (b : series j P))‖ ≤ 1
    rw [map_add]; exact norm_add_le_one (ha I) (hb I)
  neg_mem' := by
    intro a ha I
    change ‖MvPowerSeries.coeff I (-(a : series j P))‖ ≤ 1
    rw [map_neg, norm_neg]; exact ha I

lemma hasBoundedCoeffs_of_integral {f : series j P} (h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : IsBounded f := ⟨1, h⟩

lemma supNorm_le_one {f : series j P} (h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : supNorm f ≤ 1 := SeriesComposition.supNorm_le zero_le_one h

noncomputable def differential : integralSubring U →+* residue P where
  toFun c := restrictScalars (MvPowerSeries.constantCoeff ((c : U.O) : series j P))
  map_one' := by simp [residue_one]
  map_mul' a b := by
    have ha : ‖MvPowerSeries.constantCoeff ((a : U.O) : series j P)‖ ≤ 1 := by
      have := a.2 0; simpa using this
    have hb : ‖MvPowerSeries.constantCoeff ((b : U.O) : series j P)‖ ≤ 1 := by
      have := b.2 0; simpa using this
    simp only [Subring.coe_mul, Subalgebra.coe_mul, map_mul]
    exact residue_mul ha hb
  map_zero' := by simp [residue_zero]
  map_add' a b := by
    have ha : ‖MvPowerSeries.constantCoeff ((a : U.O) : series j P)‖ ≤ 1 := by
      have := a.2 0; simpa using this
    have hb : ‖MvPowerSeries.constantCoeff ((b : U.O) : series j P)‖ ≤ 1 := by
      have := b.2 0; simpa using this
    simp only [Subring.coe_add, Subalgebra.coe_add, map_add]
    exact residue_add ha hb

lemma differential_apply (c : integralSubring U) : differential U c = restrictScalars (MvPowerSeries.constantCoeff ((c : U.O) : series j P)) := rfl

lemma const_le (c : integralSubring U) : ‖MvPowerSeries.constantCoeff ((c : U.O) : series j P)‖ ≤ 1 := by
  have := c.2 0; simpa using this

lemma norm_integerInclusion_le (c : U.O) (hc : IsBounded (c : series j P)) : ‖U.jO c‖ ≤ supNorm (c : series j P) := by
  have h := U.orthO 1 (fun _ => 1) (fun _ => by simp) (fun c' _ i => by simp [Fin.fin_one_eq_zero i]) (fun _ => c)
    (supNorm (c : series j P)) (SeriesComposition.supNorm_nonneg _)
  have h2 := h.2 fun _ => le_refl _
  simpa using h2

lemma norm_integerInclusion_integral (c : integralSubring U) : ‖U.jO c‖ ≤ 1 :=
  (norm_integerInclusion_le U c (hasBoundedCoeffs_of_integral c.2)).trans (supNorm_le_one c.2)

lemma norm_algebraInclusion_le (w : U.AA) : ‖U.jA w‖ ≤ ‖(w : P)‖ := by
  by_cases hw : (w : P) = 0
  · have : w = 0 := Subtype.ext hw
    simp [this]
  obtain ⟨c, hcP, hc⟩ := U.scal.2 ‖(w : P)‖ (norm_nonneg _)
  have hcK : c ∈ U.K' := U.le₁ hcP
  have hc0 : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc; exact hw (norm_eq_zero.1 hc.symm)
  have hcA : c ∈ U.AA := U.aff.2.2.1 hcK
  have hciA : c⁻¹ ∈ U.AA := U.aff.2.2.1 (U.K'.inv_mem hcK)
  let m : U.AA := w * ⟨c⁻¹, hciA⟩
  have hm : ‖(m : P)‖ = 1 := by
    simp only [m, Subring.coe_mul, norm_mul, norm_inv, hc]; field_simp [norm_ne_zero_iff.2 hw]
  have horth : ∀ c' : Fin 1 → P, (∀ i, c' i ∈ U.K') → ∀ i, ‖c' i‖ ≤ ‖∑ i, c' i * (fun _ => m) i‖ := by
    intro c' _ i; simp [hm, Fin.fin_one_eq_zero i]
  have h := U.orthO 1 (fun _ => m) (fun _ => hm.le) horth (fun _ => U.taylorExpansion ⟨c, hcK⟩) ‖(w : P)‖ (norm_nonneg _)
  have hs : supNorm ((U.taylorExpansion ⟨c, hcK⟩ : U.O) : series j P) ≤ ‖(w : P)‖ := by
    rw [← hc]; exact SeriesComposition.supNorm_le (norm_nonneg _) fun I => U.taylorExpansion_le _ I
  have h2 := h.2 fun _ => hs
  have hprod : U.jO (U.taylorExpansion ⟨c, hcK⟩) * U.jA m = U.jA w := by
    rw [← U.compat, ← map_mul]; congr 1
    apply Subtype.ext
    simp only [m, Subring.coe_mul]
    field_simp
  simpa [hprod] using h2
end
section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} {E : Type u} [Field E] {red : U.O → E}

def HasGoodReduction (U : UnitData k p η j) (red : U.O → E) : Prop :=
  ∀ c c' : U.O, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c : series j P) → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c' : series j P) →
    red (c + c') = red c + red c' ∧ red (c * c') = red c * red c' ∧ (red c = 0 ↔ supNorm (c : series j P) < 1)

variable (hred : HasGoodReduction U red)
include hred

lemma reduction_zero : red 0 = 0 := by
  have h := (hred 0 0 (integralSubring U).zero_mem (integralSubring U).zero_mem).1
  simp only [add_zero] at h
  exact left_eq_add.1 h

lemma reduction_one : red 1 = 1 := by
  have h1 := (hred 1 1 (integralSubring U).one_mem (integralSubring U).one_mem).2.1
  simp only [mul_one] at h1
  have h2 : red 1 ≠ 0 := fun h => by
    have := ((hred 1 1 (integralSubring U).one_mem (integralSubring U).one_mem).2.2).1 h
    rw [OneMemClass.coe_one, SeriesComposition.supNorm_one] at this
    exact lt_irrefl _ this
  have : red 1 * (red 1 - 1) = 0 := by rw [mul_sub, ← h1]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h h2
  · exact sub_eq_zero.1 h

noncomputable def reduceIntegralSubring : integralSubring U →+* E where
  toFun c := red c
  map_one' := reduction_one hred
  map_mul' a b := (hred a b a.2 b.2).2.1
  map_zero' := reduction_zero hred
  map_add' a b := (hred a b a.2 b.2).1

lemma integralReduction_apply (c : integralSubring U) : reduceIntegralSubring hred c = red c := rfl

lemma integralReduction_eq_zero (c : integralSubring U) : reduceIntegralSubring hred c = 0 ↔ supNorm ((c : U.O) : series j P) < 1 :=
  (hred c c c.2 c.2).2.2

lemma differential_eq {a b : integralSubring U} (h : reduceIntegralSubring hred a = reduceIntegralSubring hred b) : differential U a = differential U b := by
  have h0 : reduceIntegralSubring hred (a - b) = 0 := by rw [RingHom.map_sub, h, sub_self]
  have h1 := (integralReduction_eq_zero hred _).1 h0
  have h2 : ‖MvPowerSeries.constantCoeff (((a - b : integralSubring U) : U.O) : series j P)‖ < 1 :=
    lt_of_le_of_lt (by
      have := SeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_integral (a - b).2) 0
      simpa using this) h1
  rw [differential_apply, differential_apply]
  refine residue_congr (const_le U a) (const_le U b) ?_
  simpa using h2
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

noncomputable def taylorExpansionIntegral : valuationField U.K' →+* integralSubring U where
  toFun a := ⟨U.taylorExpansion (a : U.K'), fun I => (U.taylorExpansion_le _ I).trans (norm_uniformizer_pow U.K' a)⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp
  map_zero' := by ext1; simp
  map_add' a b := by ext1; simp

lemma taylorExpansion_coe (a : valuationField U.K') : ((taylorExpansionIntegral U a : integralSubring U) : U.O) = U.taylorExpansion (a : U.K') := rfl

lemma differential_taylorExpansion (a : valuationField U.K') : differential U (taylorExpansionIntegral U a) = restrictScalars (((a : U.K') : P)) := by
  rw [differential_apply, taylorExpansion_coe, U.taylorExpansion_coeff]
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
