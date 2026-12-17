import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselLifting.ReductionPolynomial
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.ResidueFieldExtension
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.SeparableResidue
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
  {x : Fin r → Ω} {W : Fin s → Ω} {θ : Ω}

theorem aeval_residue (θ : Ω) (hW : ∀ l, w (W l) ≤ 1) (q : MvPolynomial (Fin s) C)
    (hq : ∀ d, w ((q.coeff d : C) : Ω) ≤ 1) :
    MvPolynomial.aeval (BaseValuationRing w W) (TameExtensionCompatibility.ResidueReduction.residueClass w C q hq) = TameExtensionCompatibility.ResidueReduction.residueMap w (evalWeight C W q) := by
  have hcomp : ((TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ).val.comp (TameExtensionCompatibility.ResidueReduction.ResidueExtension w C W θ).val).comp (TameExtensionCompatibility.ResidueReduction.residueFieldHom w C W θ) =
      MvPolynomial.aeval (BaseValuationRing w W) :=
    MvPolynomial.algHom_ext fun l => by simp [TameExtensionCompatibility.ResidueReduction.residueFieldHom, TameExtensionCompatibility.ResidueReduction.weightFunction, BaseValuationRing]
  rw [← TameExtensionCompatibility.ResidueReduction.residueMap_comp (θ := θ) hW q hq, ← hcomp]
  rfl

theorem residueField_extension_eq (hsh : IsSemistableShape w C x W θ) {c : Ω} (hc : c ∈ InitialDivisor C x W) (hc1 : w c ≤ 1) :
    ∃ Q D : MvPolynomial (Fin s) C, ∃ (_ : ∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) (_ : ∀ d, w ((D.coeff d : C) : Ω) ≤ 1),
      w (evalWeight C W D) = 1 ∧ TameExtensionCompatibility.ResidueReduction.residueMap w c * TameExtensionCompatibility.ResidueReduction.residueMap w (evalWeight C W D) = TameExtensionCompatibility.ResidueReduction.residueMap w (evalWeight C W Q) := by
  have hW : ∀ l, w (W l) ≤ 1 := fun l => (valuation_lift_eq_one hsh l).le
  obtain ⟨Q, D, hQ, hD, hD1, happ⟩ : ∃ Q D : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) ∧
      (∀ d, w ((D.coeff d : C) : Ω) ≤ 1) ∧ w (evalWeight C W D) = 1 ∧ w (c - evalWeight C W Q / evalWeight C W D) < 1 := by
    rcases lt_or_eq_of_le hc1 with hlt | heq
    · exact ⟨0, 1, by simp, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp,
        by simp [evalWeight], by simpa using hlt⟩
    · exact residueField_extension hsh hc heq
  refine ⟨Q, D, hQ, hD, hD1, ?_⟩
  have hQ1 : w (evalWeight C W Q) ≤ 1 := (TameExtensionCompatibility.ResidueReduction.residue_aeval_generators hW Q hQ).1
  have hD0 : evalWeight C W D ≠ 0 := fun h => by rw [h, map_zero] at hD1; exact zero_ne_one hD1
  have hq1 : w (evalWeight C W Q / evalWeight C W D) ≤ 1 := by rw [map_div₀, hD1, div_one]; exact hQ1
  have h0 := (TameExtensionCompatibility.ResidueReduction.residue_eq_zero_iff (w.map_sub_le hc1 hq1)).2 happ
  rw [TameExtensionCompatibility.ResidueReduction.residue_sub hc1 hq1, sub_eq_zero] at h0
  rw [h0, ← TameExtensionCompatibility.ResidueReduction.residue_mul hq1 hD1.le, div_mul_cancel₀ _ hD0]

theorem orthogonal_of (hsh : IsSemistableShape w C x W θ) {m : ℕ} (hI : HenselLiftReduction.residueIndependence w C W θ m) (c : Fin m → Ω)
    (hc : ∀ i, c i ∈ InitialDivisor C x W) : w (∑ i, c i * θ ^ (i : ℕ)) = Finset.univ.sup fun i => w (c i) := by
  classical
  have hW : ∀ l, w (W l) ≤ 1 := fun l => (valuation_lift_eq_one hsh l).le
  have hθ1 : w θ ≤ 1 := hsh.2.2.1.1
  set M := Finset.univ.sup fun i => w (c i) with hM
  have hle : w (∑ i, c i * θ ^ (i : ℕ)) ≤ M := w.map_sum_le fun i _ => by
    rw [map_mul]
    exact le_trans (mul_le_of_le_one_right' (TameExtensionCompatibility.ResidueReduction.le_pow hθ1 _)) (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i))
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hM0 : M ≠ 0 := fun h => by rw [h] at hlt; exact not_lt_zero hlt
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hM0 (by rw [hM, h, Finset.sup_empty]; rfl)
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup _ hne fun i => w (c i)
  have hc0 : c i0 ≠ 0 := fun h => hM0 (by rw [hM, hi0, h, map_zero])
  have hwc0 : w (c i0) ≠ 0 := (Valuation.ne_zero_iff w).2 hc0
  set d : Fin m → Ω := fun i => c i / c i0 with hd
  have hdE : ∀ i, d i ∈ InitialDivisor C x W := fun i => div_mem (hc i) (hc i0)
  have hd1 : ∀ i, w (d i) ≤ 1 := fun i => by
    rw [hd, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hwc0), ← hi0]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hsum : w (∑ i, d i * θ ^ (i : ℕ)) < 1 := by
    have e : ∑ i, d i * θ ^ (i : ℕ) = (∑ i, c i * θ ^ (i : ℕ)) / c i0 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by rw [hd]; ring
    rw [e, map_div₀, div_lt_one (pos_iff_ne_zero.2 hwc0), ← hi0]
    exact hlt
  choose Q D hQ hD hD1 hres using fun i => residueField_extension_eq hsh (hdE i) (hd1 i)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)), w (d i * θ ^ (i : ℕ)) ≤ 1 := fun i _ =>
    TameExtensionCompatibility.ResidueReduction.le_mul (hd1 i) (TameExtensionCompatibility.ResidueReduction.le_pow hθ1 _)
  have hz : ∑ i, TameExtensionCompatibility.ResidueReduction.residueMap w (d i) * TameExtensionCompatibility.ResidueReduction.residueMap w θ ^ (i : ℕ) = 0 := by
    have h := (TameExtensionCompatibility.ResidueReduction.residue_eq_zero_iff (TameExtensionCompatibility.ResidueReduction.le_sum _ _ hterm)).2 hsum
    rw [TameExtensionCompatibility.ResidueReduction.residue_sum _ _ hterm] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [TameExtensionCompatibility.ResidueReduction.residue_mul (hd1 i) (TameExtensionCompatibility.ResidueReduction.le_pow hθ1 _), TameExtensionCompatibility.ResidueReduction.residue_pow hθ1]
  set rD : Fin m → TameExtensionCompatibility.ResidueReduction.residueField w := fun j => TameExtensionCompatibility.ResidueReduction.residueMap w (evalWeight C W (D j))
  have hrD : ∀ j, rD j ≠ 0 := fun j => by
    intro h
    have := (TameExtensionCompatibility.ResidueReduction.residue_eq_zero_iff (hD1 j).le).1 h
    rw [hD1 j] at this
    exact lt_irrefl _ this
  let a : Fin m → MvPolynomial (Fin s) (TameExtensionCompatibility.ResidueReduction.specialFiberResidueField (w := w) C) := fun i =>
    TameExtensionCompatibility.ResidueReduction.residueClass w C (Q i) (hQ i) * ∏ j ∈ Finset.univ.erase i, TameExtensionCompatibility.ResidueReduction.residueClass w C (D j) (hD j)
  have ha : ∀ i, MvPolynomial.aeval (BaseValuationRing w W) (a i) = (∏ j, rD j) * TameExtensionCompatibility.ResidueReduction.residueMap w (d i) := fun i => by
    simp only [a, map_mul, map_prod, aeval_residue θ hW]
    rw [← Finset.mul_prod_erase Finset.univ rD (Finset.mem_univ i), ← hres i]
    ring
  have hrel : ∑ i, MvPolynomial.aeval (BaseValuationRing w W) (a i) * TameExtensionCompatibility.ResidueReduction.residueMap w θ ^ (i : ℕ) = 0 := by
    simp only [ha, mul_assoc]
    rw [← Finset.mul_sum, hz, mul_zero]
  have h0 := hI a hrel i0
  rw [ha] at h0
  have hdi0 : d i0 = 1 := by rw [hd]; exact div_self hc0
  rw [hdi0, TameExtensionCompatibility.ResidueReduction.residue_one, mul_one] at h0
  exact Finset.prod_ne_zero_iff.2 (fun j _ => hrD j) h0

end

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
  {x : Fin r → Ω} {W : Fin s → Ω} {θ : Ω}

theorem span_eq_of {m : ℕ} (hm : 0 < m) (P : Polynomial (MvPolynomial (Fin s) (valuationRing C w))) (hdeg : P.natDegree = m)
    (hLC : w (MvPolynomial.aeval W P.leadingCoeff) = 1) (hroot : (P.map (MvPolynomial.aeval W).toRingHom).eval θ = 0) :
    ∀ b ∈ grothendieckGroup C x W θ, ∃ c : Fin m → Ω, (∀ i, c i ∈ InitialDivisor C x W) ∧ b = ∑ i, c i * θ ^ (i : ℕ) := by
  classical
  set E := InitialDivisor C x W
  have hWE : ∀ l, W l ∈ E := fun l => IntermediateField.subset_adjoin C _ (Or.inr ⟨l, rfl⟩)
  let φE : MvPolynomial (Fin s) (valuationRing C w) →+* E :=
    MvPolynomial.eval₂Hom ((algebraMap C E).comp (valuationRing C w).subtype) (fun l => ⟨W l, hWE l⟩)
  have hcomp : (algebraMap E Ω).comp φE = (MvPolynomial.aeval W).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [φE]; rfl
    · intro l; simp [φE]
  set PE := P.map φE
  have hLC0 : φE P.leadingCoeff ≠ 0 := fun h => by
    have h2 : (MvPolynomial.aeval W).toRingHom P.leadingCoeff = 0 := by
      rw [← hcomp, RingHom.comp_apply, h, map_zero]
    rw [show (MvPolynomial.aeval W).toRingHom P.leadingCoeff = MvPolynomial.aeval W P.leadingCoeff from rfl] at h2
    rw [h2, map_zero] at hLC; exact zero_ne_one hLC
  have hdegE : PE.natDegree = m := by rw [natDegree_map_of_leadingCoeff_ne_zero _ hLC0, hdeg]
  have hPE0 : PE ≠ 0 := fun h => by rw [h, natDegree_zero] at hdegE; omega
  set PE' := PE * Polynomial.C (PE.leadingCoeff)⁻¹
  have hmon : PE'.Monic := monic_mul_leadingCoeff_inv hPE0
  have hdeg' : PE'.natDegree = m := by
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hPE0)), hdegE]
  have hrootE : Polynomial.aeval θ PE = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]; exact hroot
  have hroot' : Polynomial.aeval θ PE' = 0 := by rw [map_mul, hrootE, zero_mul]
  have hint : IsIntegral E θ := ⟨PE', hmon, by rw [← Polynomial.aeval_def]; exact hroot'⟩
  have hne1 : PE' ≠ 1 := fun h => by rw [h, natDegree_one] at hdeg'; omega
  intro b hb
  have hK : grothendieckGroup C x W θ = (IntermediateField.adjoin E ({θ} : Set Ω)).restrictScalars C :=
    (IntermediateField.adjoin_adjoin_left C (Set.range x ∪ Set.range W) {θ}).symm
  rw [hK, IntermediateField.mem_restrictScalars] at hb
  have hb' : b ∈ (IntermediateField.adjoin E ({θ} : Set Ω)).toSubalgebra := hb
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hb'
  obtain ⟨f, rfl⟩ := hb'
  set ρ := f %ₘ PE'
  have hρ : ρ.natDegree < m := hdeg' ▸ natDegree_modByMonic_lt f hmon hne1
  refine ⟨fun i => (ρ.coeff i : Ω), fun i => (ρ.coeff i).2, ?_⟩
  change Polynomial.aeval θ f = _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root hroot', Polynomial.aeval_eq_sum_range' hρ, Finset.sum_range]
  rfl

end

theorem exists_reduction_integers (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : HenselLiftReduction.valuationRingReduction p w C := by
  intro _ _ r s x W θ m hsh ⟨hm, ⟨P, hdeg, hLC, hroot⟩, hI⟩
  have horth := orthogonal_of (x := x) hsh hI
  exact ⟨⟨m, horth, span_eq_of hm P hdeg hLC hroot⟩, ⟨m, hm, horth, P, hdeg, hLC, hroot⟩⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
