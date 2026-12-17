import Desingularization.LogResolution.AdditivePolynomials.FlowResidue
import Desingularization.CompleteValuedFields.BoundedCoeffs
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def integralSubring : Subring U.O where
  carrier := {c | HasIntegralCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
  one_mem' := fun I => by
    change ‖MvPowerSeries.coeff I (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1
    rw [MvPowerSeries.coeff_one]; split_ifs <;> simp
  mul_mem' := by
    intro a b ha hb I
    classical
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one ha hb I
    simpa using this
  zero_mem' := fun I => by simp
  add_mem' := by
    intro a b ha hb I
    change ‖MvPowerSeries.coeff I ((a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + (b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))‖ ≤ 1
    rw [map_add]; exact norm_add_le_one (ha I) (hb I)
  neg_mem' := by
    intro a ha I
    change ‖MvPowerSeries.coeff I (-(a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))‖ ≤ 1
    rw [map_neg, norm_neg]; exact ha I

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, h⟩

lemma supNorm_le_one_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one h

noncomputable def constantCoeffResidueHom : integralSubring U →+* Desingularization.NonarchimedeanAnalysis.NormResidueField P where
  toFun c := residueOfNormLeOne (MvPowerSeries.constantCoeff ((c : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  map_one' := by simp [residueOfNormLeOne_one]
  map_mul' a b := by
    have ha : ‖MvPowerSeries.constantCoeff ((a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1 := by
      have := a.2 0; simpa using this
    have hb : ‖MvPowerSeries.constantCoeff ((b : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1 := by
      have := b.2 0; simpa using this
    simp only [Subring.coe_mul, Subalgebra.coe_mul, map_mul]
    exact residueOfNormLeOne_mul ha hb
  map_zero' := by simp [residueOfNormLeOne_zero]
  map_add' a b := by
    have ha : ‖MvPowerSeries.constantCoeff ((a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1 := by
      have := a.2 0; simpa using this
    have hb : ‖MvPowerSeries.constantCoeff ((b : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1 := by
      have := b.2 0; simpa using this
    simp only [Subring.coe_add, Subalgebra.coe_add, map_add]
    exact residueOfNormLeOne_add ha hb

lemma constantCoeffResidueHom_apply (c : integralSubring U) : constantCoeffResidueHom U c = residueOfNormLeOne (MvPowerSeries.constantCoeff ((c : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := rfl

lemma norm_constantCoeff_integralSubring_le_one (c : integralSubring U) : ‖MvPowerSeries.constantCoeff ((c : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1 := by
  have := c.2 0; simpa using this

lemma norm_ofBoundedSeries_le_supNorm (c : U.O) (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : ‖U.jO c‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have h := U.orthO 1 (fun _ => 1) (fun _ => by simp) (fun c' _ i => by simp [Fin.fin_one_eq_zero i]) (fun _ => c)
    (Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
  have h2 := h.2 fun _ => le_refl _
  simpa using h2

lemma norm_ofBoundedSeries_le_one (c : integralSubring U) : ‖U.jO c‖ ≤ 1 :=
  (norm_ofBoundedSeries_le_supNorm U c (hasBoundedCoeffs_of_hasIntegralCoeffs c.2)).trans (supNorm_le_one_of_hasIntegralCoeffs c.2)

lemma norm_ofAdjoinRange_le (w : U.AA) : ‖U.jA w‖ ≤ ‖(w : P)‖ := by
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
  have h := U.orthO 1 (fun _ => m) (fun _ => hm.le) horth (fun _ => U.taylor ⟨c, hcK⟩) ‖(w : P)‖ (norm_nonneg _)
  have hs : Desingularization.NonarchimedeanAnalysis.supNorm ((U.taylor ⟨c, hcK⟩ : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ ‖(w : P)‖ := by
    rw [← hc]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun I => U.norm_coeff_taylor_le _ I
  have h2 := h.2 fun _ => hs
  have hprod : U.jO (U.taylor ⟨c, hcK⟩) * U.jA m = U.jA w := by
    rw [← U.compat, ← map_mul]; congr 1
    apply Subtype.ext
    simp only [m, Subring.coe_mul]
    field_simp
  simpa [hprod] using h2
end
section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} {E : Type u} [Field E] {red : U.O → E}

def IsReductionHomOnIntegral (U : FramedSeriesSetting k p η j) (red : U.O → E) : Prop :=
  ∀ c c' : U.O, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) →
    red (c + c') = red c + red c' ∧ red (c * c') = red c * red c' ∧ (red c = 0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1)

variable (hred : IsReductionHomOnIntegral U red)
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
    rw [OneMemClass.coe_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one] at this
    exact lt_irrefl _ this
  have : red 1 * (red 1 - 1) = 0 := by rw [mul_sub, ← h1]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h h2
  · exact sub_eq_zero.1 h

noncomputable def reductionHom : integralSubring U →+* E where
  toFun c := red c
  map_one' := reduction_one hred
  map_mul' a b := (hred a b a.2 b.2).2.1
  map_zero' := reduction_zero hred
  map_add' a b := (hred a b a.2 b.2).1

lemma reductionHom_apply (c : integralSubring U) : reductionHom hred c = red c := rfl

lemma reductionHom_eq_zero_iff (c : integralSubring U) : reductionHom hred c = 0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm ((c : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1 :=
  (hred c c c.2 c.2).2.2

lemma constantCoeffResidueHom_eq_of_reductionHom_eq {a b : integralSubring U} (h : reductionHom hred a = reductionHom hred b) : constantCoeffResidueHom U a = constantCoeffResidueHom U b := by
  have h0 : reductionHom hred (a - b) = 0 := by rw [(reductionHom hred).map_sub, h, sub_self]
  have h1 := (reductionHom_eq_zero_iff hred _).1 h0
  have h2 : ‖MvPowerSeries.constantCoeff (((a - b : integralSubring U) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ < 1 :=
    lt_of_le_of_lt (by
      have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_hasIntegralCoeffs (a - b).2) 0
      simpa using this) h1
  rw [constantCoeffResidueHom_apply, constantCoeffResidueHom_apply]
  refine residueOfNormLeOne_eq_of_norm_sub_lt_one (norm_constantCoeff_integralSubring_le_one U a) (norm_constantCoeff_integralSubring_le_one U b) ?_
  simpa using h2
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

noncomputable def integralTaylorHom : coeffValuationSubring U.K' →+* integralSubring U where
  toFun a := ⟨U.taylor (a : U.K'), fun I => (U.norm_coeff_taylor_le _ I).trans (norm_coeffValuationSubring_le_one U.K' a)⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp
  map_zero' := by ext1; simp
  map_add' a b := by ext1; simp

lemma coe_integralTaylorHom (a : coeffValuationSubring U.K') : ((integralTaylorHom U a : integralSubring U) : U.O) = U.taylor (a : U.K') := rfl

lemma constantCoeffResidueHom_integralTaylorHom (a : coeffValuationSubring U.K') : constantCoeffResidueHom U (integralTaylorHom U a) = residueOfNormLeOne (((a : U.K') : P)) := by
  rw [constantCoeffResidueHom_apply, coe_integralTaylorHom, U.constantCoeff_taylor]
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
