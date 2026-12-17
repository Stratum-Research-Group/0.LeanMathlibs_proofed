import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationExtensions.HenselizationExtension
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationExtensions.Lift
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.SeparableResidueExtension
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationPrimitiveElement
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot

noncomputable abbrev henselizationFractionField {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {s : ℕ}
    (W : Fin s → Ω) (θ0 : Ω) (T : Finset Ω) : IntermediateField (liftingBase w C) (residueFieldKaehler w) :=
  adjoin (liftingBase w C) (Set.range (fun l => TameExtensionCompatibility.ResidueReduction.residueMap w (W l)) ∪
    insert (TameExtensionCompatibility.ResidueReduction.residueMap w θ0) (TameExtensionCompatibility.ResidueReduction.residueMap w '' (T : Set Ω)))

noncomputable def henselizationValuationRing {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {s : ℕ}
    (W : Fin s → Ω) (θ0 : Ω) (T : Finset Ω) (l : Fin s) : henselizationFractionField w C W θ0 T :=
  ⟨TameExtensionCompatibility.ResidueReduction.residueMap w (W l), subset_adjoin _ _ (Or.inl ⟨l, rfl⟩)⟩

noncomputable def henselizationParameterImage {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {s : ℕ}
    (W : Fin s → Ω) (θ0 : Ω) (T : Finset Ω) : henselizationFractionField w C W θ0 T :=
  ⟨TameExtensionCompatibility.ResidueReduction.residueMap w θ0, subset_adjoin _ _ (Or.inr (Set.mem_insert _ _))⟩

noncomputable def henselizationParameter {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {s : ℕ}
    (W : Fin s → Ω) (θ0 : Ω) (T : Finset Ω) (t : T) : henselizationFractionField w C W θ0 T :=
  ⟨TameExtensionCompatibility.ResidueReduction.residueMap w t, subset_adjoin _ _ (Or.inr (Set.mem_insert_of_mem _ ⟨t, t.2, rfl⟩))⟩

noncomputable abbrev henselizationExtension {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {s : ℕ}
    (W : Fin s → Ω) (θ0 : Ω) (T : Finset Ω) : IntermediateField (liftingBase w C) (henselizationFractionField w C W θ0 T) :=
  adjoin (liftingBase w C) (Set.range (henselizationValuationRing w C W θ0 T))

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}

lemma le_one_of_simple_root {F : IntermediateField C Ω} {t : Ω} (ht : rootInHenselization w F t) : w t ≤ 1 := by
  obtain ⟨G, hGm, hGc, hGt, -⟩ := ht
  by_contra hlt
  push Not at hlt
  set N := G.natDegree
  have ht0 : w t ≠ 0 := (lt_trans zero_lt_one hlt).ne'
  have hN0 : w (t ^ N) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ht0
  have hS : w (∑ i ∈ Finset.range N, G.coeff i * t ^ i) < w (t ^ N) := by
    refine w.map_sum_lt hN0 fun i hi => ?_
    rw [map_mul, map_pow, map_pow]
    calc w (G.coeff i) * w t ^ i ≤ 1 * w t ^ i := mul_le_mul_of_nonneg_right (hGc i).2 zero_le'
      _ = w t ^ i := one_mul _
      _ < w t ^ N := pow_lt_pow_right₀ hlt (Finset.mem_range.1 hi)
  have he : G.eval t = t ^ N + ∑ i ∈ Finset.range N, G.coeff i * t ^ i := by
    conv_lhs => rw [hGm.as_sum]
    simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    rfl
  have hw : w (G.eval t) = w (t ^ N) :=
    Valuation.map_eq_of_sub_lt w (by rw [he, add_sub_cancel_left]; exact hS)
  rw [hGt, map_zero] at hw
  exact hN0 hw.symm

variable {r s : ℕ} {x : Fin r → Ω} {W : Fin s → Ω} {θ0 : Ω}

lemma residueMap_mem_baseResidueField_of_henselization (hsh : IsSemistableShape w C x W θ0) (F2 : IntermediateField C Ω)
    (hF2 : (F2 : Set Ω) = henselization w (grothendieckGroup C x W θ0)) {a : Ω} (ha : a ∈ F2) (ha1 : w a ≤ 1) :
    TameExtensionCompatibility.ResidueReduction.residueMap w a ∈ TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ0 := by
  have haH : a ∈ henselization w (grothendieckGroup C x W θ0) := by rw [← hF2]; exact ha
  obtain ⟨b, hb, hab⟩ := haH.2 1 one_pos
  have hb1 : w b ≤ 1 := by
    have e : b = a - (a - b) := by ring
    rw [e]; exact w.map_sub_le ha1 hab.le
  have e2 : TameExtensionCompatibility.ResidueReduction.residueMap w a = TameExtensionCompatibility.ResidueReduction.residueMap w b := residue_eq_of_valuation_sub_lt ha1 hb1 hab
  rw [e2]; exact TameExtensionCompatibility.ResidueReduction.residue_mem_baseResidueField hsh b hb hb1

lemma residueSubfield_le (T : Finset Ω) {z : residueFieldKaehler w} (hz : z ∈ TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ0) : z ∈ henselizationFractionField w C W θ0 T := by
  have h : (TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ0).toSubfield ≤ (henselizationFractionField w C W θ0 T).toSubfield := by
    show Subfield.closure _ ≤ _
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨c, rfl⟩ | (⟨l, rfl⟩ | h))
    · obtain ⟨a, ha, -, hca⟩ := c.2
      show ((c : TameExtensionCompatibility.ResidueReduction.residueField w)) ∈ henselizationFractionField w C W θ0 T
      rw [← hca]
      exact (henselizationFractionField w C W θ0 T).algebraMap_mem (⟨_, residue_mem_of_mem_integers ⟨a, ha⟩⟩ : liftingBase w C)
    · exact subset_adjoin _ _ (Or.inl ⟨l, rfl⟩)
    · rw [Set.mem_singleton_iff.1 h]
      exact subset_adjoin _ _ (Or.inr (Set.mem_insert _ _))
  exact h hz

lemma linearIndependent (hsh : IsSemistableShape w C x W θ0) (T : Finset Ω) :
    AlgebraicIndependent (liftingBase w C) (henselizationValuationRing w C W θ0 T) := by
  show Function.Injective _
  rw [injective_iff_map_eq_zero]
  intro q hq
  by_contra hq0
  have hW1 : ∀ l, w (W l) ≤ 1 := fun l => (valuation_eq_one w hsh l).le
  obtain ⟨d, hd⟩ : ∃ d, q.coeff d ≠ 0 := by
    by_contra h
    push Not at h
    exact hq0 (MvPolynomial.ext _ _ (by simpa using h))
  have h1 : w (evalWeight C W (liftMvPolynomial q)) = 1 := hsh.2.1 (liftMvPolynomial q) (valuation_mvPolynomialLift_le q) ⟨d, by
    rw [coeff_mvPolynomialLift]
    refine TameExtensionCompatibility.ResidueReduction.valuation_eq_one_of_residue_ne_zero (residue_coeffLift _).1 ?_
    change Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w _ ≠ 0
    rw [(residue_coeffLift _).2]
    exact fun h => hd (Subtype.ext h)⟩
  have h2 := residue_eval_mvPolynomialLift W hW1 q
  have hWf : (fun l => Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (W l)) = fun l => ((henselizationValuationRing w C W θ0 T l : henselizationFractionField w C W θ0 T) : residueFieldKaehler w) := rfl
  rw [hWf, ← Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.aeval_coe, hq, ZeroMemClass.coe_zero] at h2
  have h3 := (TameExtensionCompatibility.ResidueReduction.residue_eq_zero_iff h2.1).1 h2.2
  rw [h1] at h3
  exact lt_irrefl _ h3

section
variable (K : IntermediateField (liftingBase w C) (residueFieldKaehler w)) {k' : Type u} [Field k'] [Algebra k' K]
  (F : IntermediateField k' K)

lemma eval_residue {z : Ω} (hz : w z ≤ 1) (hzK : TameExtensionCompatibility.ResidueReduction.residueMap w z ∈ K) (n : ℕ) (f : ℕ → ℕ) (a : ℕ → Ω)
    (b : ℕ → F) (ha : ∀ i, w (a i) ≤ 1) (hb : ∀ i, (((b i : K) : residueFieldKaehler w)) = TameExtensionCompatibility.ResidueReduction.residueMap w (a i)) :
    (((Polynomial.aeval (⟨TameExtensionCompatibility.ResidueReduction.residueMap w z, hzK⟩ : K)
      (∑ i ∈ Finset.range n, Polynomial.monomial (f i) (b i)) : K) : residueFieldKaehler w)) =
      TameExtensionCompatibility.ResidueReduction.residueMap w ((∑ i ∈ Finset.range n, Polynomial.monomial (f i) (a i)).eval z) := by
  classical
  have hterm : ∀ i ∈ Finset.range n, w (a i * z ^ f i) ≤ 1 :=
    fun i _ => TameExtensionCompatibility.ResidueReduction.le_mul (ha i) (TameExtensionCompatibility.ResidueReduction.le_pow hz _)
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  rw [TameExtensionCompatibility.ResidueReduction.residue_sum _ _ hterm]
  show K.val _ = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.aeval_monomial, map_mul, map_pow, TameExtensionCompatibility.ResidueReduction.residue_mul (ha i) (TameExtensionCompatibility.ResidueReduction.le_pow hz _),
    TameExtensionCompatibility.ResidueReduction.residue_pow hz, ← hb i]
  rfl

lemma isSeparable_residueField (p : Polynomial Ω) {z : Ω} (hz : w z ≤ 1) (hzK : TameExtensionCompatibility.ResidueReduction.residueMap w z ∈ K)
    (hc : ∀ i, w (p.coeff i) ≤ 1) (hcF : ∀ i, ∃ c ∈ F, ((c : K) : residueFieldKaehler w) = TameExtensionCompatibility.ResidueReduction.residueMap w (p.coeff i))
    (h0 : p.eval z = 0) (h1 : w ((derivative p).eval z) = 1) :
    IsSeparable F (⟨TameExtensionCompatibility.ResidueReduction.residueMap w z, hzK⟩ : K) := by
  classical
  choose c hcm hce using hcF
  set N := p.natDegree + 1
  have hN : p.natDegree < N := Nat.lt_succ_self _
  have hPm : p = ∑ i ∈ Finset.range N, Polynomial.monomial i (p.coeff i) :=
    Polynomial.as_sum_range' p N hN
  refine Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.isSeparable_of_isRoot F
    (∑ i ∈ Finset.range N, Polynomial.monomial i (⟨c i, hcm i⟩ : F)) _ ?_ ?_
  · have h := eval_residue K F hz hzK N (fun i => i) (fun i => p.coeff i) (fun i => ⟨c i, hcm i⟩) hc
      (fun i => hce i)
    rw [← hPm, h0, TameExtensionCompatibility.ResidueReduction.residue_zero] at h
    exact Subtype.ext h
  · intro hzero
    have hd : Polynomial.derivative (∑ i ∈ Finset.range N, Polynomial.monomial i (⟨c i, hcm i⟩ : F)) =
        ∑ i ∈ Finset.range N, Polynomial.monomial (i - 1) ((⟨c i, hcm i⟩ : F) * (i : F)) := by
      rw [map_sum]; simp only [Polynomial.derivative_monomial]
    have hd' : Polynomial.derivative p = ∑ i ∈ Finset.range N,
        Polynomial.monomial (i - 1) (p.coeff i * (i : Ω)) := by
      conv_lhs => rw [hPm]
      rw [map_sum]; simp only [Polynomial.derivative_monomial]
    have h := eval_residue K F hz hzK N (fun i => i - 1) (fun i => p.coeff i * (i : Ω))
      (fun i => (⟨c i, hcm i⟩ : F) * (i : F))
      (fun i => TameExtensionCompatibility.ResidueReduction.le_mul (hc i) (TameExtensionCompatibility.ResidueReduction.le_natCast i)) (fun i => by
        rw [TameExtensionCompatibility.ResidueReduction.residue_mul (hc i) (TameExtensionCompatibility.ResidueReduction.le_natCast i), TameExtensionCompatibility.ResidueReduction.residue_natCast, ← hce i]; push_cast; rfl)
    rw [← hd, ← hd', hzero] at h
    have h0' := (TameExtensionCompatibility.ResidueReduction.residue_eq_zero_iff h1.le).1 (by rw [← h]; rfl)
    rw [h1] at h0'
    exact lt_irrefl _ h0'

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationPrimitiveElement
