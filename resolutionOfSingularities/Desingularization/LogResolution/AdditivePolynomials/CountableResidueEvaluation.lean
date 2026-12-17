import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AdditivePolynomials.AffinoidApproximation
open scoped NNReal Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.RestrictedSeriesEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration

theorem false_of_forall_eval_mem_countable {κ : Type u} [Field κ] (hκ : ℵ₀ < #κ) (F : Polynomial κ) {m : ℕ} (hm : 0 < m)
    (hF : F.coeff m ≠ 0) (T : Set κ) (hT : T.Countable) (h : ∀ τ, F.eval τ ∈ T) : False := by
  have hfin : ∀ w ∈ T, {τ | (F - Polynomial.C w).IsRoot τ}.Finite := fun w _ =>
    Polynomial.finite_setOf_isRoot (by
      intro h0; apply hF
      have := congrArg (fun q => Polynomial.coeff q m) h0
      simpa [Polynomial.coeff_C, hm.ne'] using this)
  have hU : (Set.univ : Set κ).Countable :=
    (hT.biUnion fun w hw => (hfin w hw).countable).mono fun τ _ =>
      Set.mem_biUnion (h τ) (by simp [Polynomial.IsRoot])
  have : Countable κ := Set.countable_univ_iff.1 hU
  exact absurd Cardinal.mk_le_aleph0 (not_le.2 hκ)

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def residueOfNormLeOne (u : P) : Desingularization.NonarchimedeanAnalysis.NormResidueField P :=
  if h : ‖u‖ ≤ 1 then IsLocalRing.residue _ ⟨u, mem_valuationSubring_iff_norm_le_one.2 h⟩ else 0

lemma residueOfNormLeOne_coe (w : (NormedField.valuation (K := P)).valuationSubring) :
    residueOfNormLeOne (w : P) = IsLocalRing.residue _ w := by
  rw [residueOfNormLeOne, dif_pos (mem_valuationSubring_iff_norm_le_one.1 w.2)]

lemma residue_eq_of_norm_sub_lt_one {w w' : (NormedField.valuation (K := P)).valuationSubring}
    (h : ‖(w : P) - w'‖ < 1) : IsLocalRing.residue _ w = IsLocalRing.residue _ w' := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  rintro ⟨v, hv⟩
  have h1 : ‖(((v⁻¹ : _ˣ) : (NormedField.valuation (K := P)).valuationSubring) : P)‖ ≤ 1 :=
    mem_valuationSubring_iff_norm_le_one.1 (((v⁻¹ : _ˣ) : (NormedField.valuation (K := P)).valuationSubring)).2
  have h2 : (((v : (NormedField.valuation (K := P)).valuationSubring)) : P) *
      (((v⁻¹ : _ˣ) : (NormedField.valuation (K := P)).valuationSubring) : P) = 1 :=
    congrArg Subtype.val (Units.mul_inv v)
  rw [hv] at h2
  have h3 := congrArg norm h2
  rw [norm_mul, norm_one] at h3
  have : ‖(((w - w' : (NormedField.valuation (K := P)).valuationSubring)) : P)‖ < 1 := by
    simpa using h
  have h4 := mul_le_of_le_one_right
    (norm_nonneg (((w - w' : (NormedField.valuation (K := P)).valuationSubring)) : P)) h1
  linarith

lemma residueOfNormLeOne_eq_of_norm_sub_lt_one {u u' : P} (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) (h : ‖u - u'‖ < 1) :
    residueOfNormLeOne u = residueOfNormLeOne u' := by
  rw [residueOfNormLeOne, residueOfNormLeOne, dif_pos hu, dif_pos hu']
  exact residue_eq_of_norm_sub_lt_one h

lemma residue_ne_zero_of_norm_eq_one {w : (NormedField.valuation (K := P)).valuationSubring}
    (h : ‖(w : P)‖ = 1) : IsLocalRing.residue _ w ≠ 0 := by
  rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    not_not]
  have hw0 : (w : P) ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; exact zero_ne_one h
  have hinv : ((w : P))⁻¹ ∈ (NormedField.valuation (K := P)).valuationSubring :=
    mem_valuationSubring_iff_norm_le_one.2 (by rw [norm_inv, h, inv_one])
  exact IsUnit.of_mul_eq_one
    (b := (⟨_, hinv⟩ : (NormedField.valuation (K := P)).valuationSubring))
    (Subtype.ext (mul_inv_cancel₀ hw0))

end Desingularization.LogResolution.AnalyticFrames.RestrictedSeriesEvaluation
