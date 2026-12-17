import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.HenselianField
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.HenselizationMembership
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

lemma natCast_le_one (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact (w.map_add _ _).trans (max_le ih (by simp))

lemma eval_le (C : Subfield Ω) {s : ℕ} (W : Fin s → Ω) (Q : MvPolynomial (Fin s) C)
    (hQ : ∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) (hW : ∀ l, w (W l) ≤ 1) : w (evalWeight C W Q) ≤ 1 := by
  show w (MvPolynomial.aeval W Q) ≤ 1
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine w.map_sum_le fun d _ => ?_
  rw [map_mul, map_prod]
  exact mul_le_one' (hQ d) (Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (hW i) _)

lemma eval_mem_of_isValueIndependent (C : Subfield Ω) {s : ℕ} (W : Fin s → Ω) (E : IntermediateField C Ω)
    (hW : ∀ l, W l ∈ E) (Q : MvPolynomial (Fin s) C) : evalWeight C W Q ∈ E := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa [SemistableNormalForm.evalWeight] using E.algebraMap_mem a
  | add f g hf hg => simpa [SemistableNormalForm.evalWeight] using add_mem hf hg
  | mul_X f i hf => simpa [SemistableNormalForm.evalWeight] using mul_mem hf (hW i)

lemma eval_mem {C : Subfield Ω} (E : IntermediateField C Ω) (g : Polynomial Ω) (hg : ∀ n, g.coeff n ∈ E)
    {θ : Ω} (hθ : θ ∈ E) : g.eval θ ∈ E := by
  rw [eval_eq_sum_range]; exact sum_mem fun n _ => mul_mem (hg n) (pow_mem hθ n)

lemma eval_sub_le (g : Polynomial Ω) (hc : ∀ n, w (g.coeff n) ≤ 1) {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) :
    w (g.eval a - g.eval b) ≤ w (a - b) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine w.map_sum_le fun n _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  have hS : w (∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) ≤ 1 :=
    w.map_sum_le fun i _ => by
      rw [map_mul, map_pow, map_pow]; exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)
  exact (mul_le_mul' (hc n) (mul_le_mul' hS (le_refl (w (a - b))))).trans (by simp)

lemma valuation_eq_one_of_residue {C : Subfield Ω} {s : ℕ} {W : Fin s → Ω}
    (h : ∀ Q : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) →
      (∃ d, w ((Q.coeff d : C) : Ω) = 1) → w (evalWeight C W Q) = 1) (l : Fin s) : w (W l) = 1 := by
  classical
  have := h (MvPolynomial.X l) (fun d => by
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp)
    ⟨Finsupp.single l 1, by simp⟩
  simpa [SemistableNormalForm.evalWeight] using this

lemma isAlgebraic_of_le {C : Subfield Ω} {E F : IntermediateField C Ω} (hle : E ≤ F) {a : Ω}
    (h : IsAlgebraic E a) : IsAlgebraic F a := by
  have hi := h.isIntegral
  refine ⟨(minpoly E a).map (inclusion hle).toRingHom, Polynomial.map_ne_zero (minpoly.ne_zero hi), ?_⟩
  rw [aeval_def, eval₂_map]
  have : (algebraMap F Ω).comp (inclusion hle).toRingHom = algebraMap E Ω := rfl
  rw [this, ← aeval_def, minpoly.aeval]

end

theorem isValueIndependent_of_isResidueAlgIndependent (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (h1 : AbhyankarType p w C) (h2 : henselRoot p w C) (h3 : HenselianField p w C) (h4 : HenselianTransfer p w C)
    (h5 : algebraicHenselization p w C) : linkOfVertex p w C := by
  intro hp hS L r s hL hI
  obtain ⟨x, W, θ0, P, hxL, hWL, hθ0L, hval, hgen, hres, hθ0, hPc, hlead, hroot0, hder0, happ⟩ :=
    h1 hp hS L r s hL hI
  have hW1 : ∀ l, w (W l) = 1 := valuation_eq_one_of_residue w hres
  obtain ⟨θ, hθh, hθd, hθroot⟩ := h2 hp hS s W θ0 P L hWL hθ0L hW1 hθ0 hPc hroot0 hder0
  have hmapc : ∀ (Q : Polynomial (MvPolynomial (Fin s) C)), (∀ n d, w (((Q.coeff n).coeff d : C) : Ω) ≤ 1) →
      ∀ n, w ((Q.map (evalWeight C W)).coeff n) ≤ 1 := fun Q hQ n => by
    rw [coeff_map]; exact eval_le w C W _ (hQ n) (fun l => (hW1 l).le)
  have hθ1 : w θ ≤ 1 := by
    have e : θ = θ0 + (θ - θ0) := by ring
    rw [e]; exact (w.map_add _ _).trans (max_le hθ0 hθd.le)
  have hQ : ∀ Q : Polynomial (MvPolynomial (Fin s) C), (∀ n d, w (((Q.coeff n).coeff d : C) : Ω) ≤ 1) →
      w ((Q.map (evalWeight C W)).eval θ - (Q.map (evalWeight C W)).eval θ0) < 1 := fun Q hQc =>
    lt_of_le_of_lt (eval_sub_le w _ (hmapc Q hQc) hθ1 hθ0) hθd
  have hder : w ((P.map (evalWeight C W)).derivative.eval θ) = 1 := by
    have hdc : ∀ n, w ((P.map (evalWeight C W)).derivative.coeff n) ≤ 1 := fun n => by
      rw [coeff_derivative, map_mul]
      exact mul_le_one' (hmapc P hPc _) ((w.map_add _ _).trans (max_le (natCast_le_one w n) (by simp)))
    have hd := lt_of_le_of_lt (eval_sub_le w _ hdc hθ1 hθ0) hθd
    rw [← hder0] at hd
    exact (Valuation.map_eq_of_sub_lt w hd).trans hder0
  obtain ⟨FL, hFL⟩ := h3 hp hS L
  have hK0FL : ((grothendieckGroup C x W θ : IntermediateField C Ω) : Set Ω) ⊆ henselization w L := by
    have hle : grothendieckGroup C x W θ ≤ FL := by
      refine adjoin_le_iff.2 ?_
      rintro _ ((⟨i, rfl⟩ | ⟨l, rfl⟩) | h)
      · rw [SetLike.mem_coe, ← SetLike.mem_coe, hFL]; exact mem_henselization_of_mem w L (hxL i)
      · rw [SetLike.mem_coe, ← SetLike.mem_coe, hFL]; exact mem_henselization_of_mem w L (hWL l)
      · rw [Set.mem_singleton_iff.1 h, SetLike.mem_coe, ← SetLike.mem_coe, hFL]; exact hθh
    intro b hb; rw [← hFL]; exact hle hb
  obtain ⟨F, hF⟩ := h3 hp hS (grothendieckGroup C x W θ)
  have hFsub : (F : Set Ω) ⊆ henselization w L := by rw [hF]; exact h4 hp hS _ L hK0FL
  have hdens : ∀ b ∈ henselization w L, b ≠ 0 → ∃ b' ∈ L, w (b - b') < w b ∧ w b' = w b := by
    intro b hb hb0
    obtain ⟨b', hb'L, hb'⟩ := hb.2 (w b) (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hb0))
    refine ⟨b', hb'L, hb', Valuation.map_eq_of_sub_lt w ?_⟩
    rw [← neg_sub, w.map_neg]; exact hb'
  have hK0 : ∀ {b : Ω}, b ∈ Set.range x ∪ Set.range W ∪ {θ} → b ∈ grothendieckGroup C x W θ :=
    fun hb => subset_adjoin _ _ hb
  have hqK0 : ∀ (Q : Polynomial (MvPolynomial (Fin s) C)) (D : MvPolynomial (Fin s) C),
      (Q.map (evalWeight C W)).eval θ / evalWeight C W D ∈ grothendieckGroup C x W θ := fun Q D => by
    have hWK : ∀ l, W l ∈ grothendieckGroup C x W θ := fun l => hK0 (by simp)
    refine div_mem (eval_mem _ _ (fun n => ?_) (hK0 (by simp))) (eval_mem_of_isValueIndependent C W _ hWK D)
    rw [coeff_map]; exact eval_mem_of_isValueIndependent C W _ hWK _
  have happ' : ∀ u ∈ L, w u = 1 → ∃ (Q : Polynomial (MvPolynomial (Fin s) C)) (D : MvPolynomial (Fin s) C),
      (∀ n d, w (((Q.coeff n).coeff d : C) : Ω) ≤ 1) ∧ (∀ d, w ((D.coeff d : C) : Ω) ≤ 1) ∧
      w (evalWeight C W D) = 1 ∧ w (u - (Q.map (evalWeight C W)).eval θ / evalWeight C W D) < 1 := by
    intro u hu hu1
    obtain ⟨Q, D, hQc, hDc, hD1, hlt⟩ := happ u hu hu1
    refine ⟨Q, D, hQc, hDc, hD1, ?_⟩
    have e : u - (Q.map (evalWeight C W)).eval θ / evalWeight C W D = (u - (Q.map (evalWeight C W)).eval θ0 / evalWeight C W D) +
        ((Q.map (evalWeight C W)).eval θ0 - (Q.map (evalWeight C W)).eval θ) / evalWeight C W D := by ring
    rw [e]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt hlt ?_)
    rw [map_div₀, hD1, div_one, ← neg_sub, w.map_neg]; exact hQ Q hQc
  have hkey : ∀ b ∈ henselization w L, b ≠ 0 → ∃ c ∈ grothendieckGroup C x W θ, w (b - c) < w b := by
    intro b hb hb0
    obtain ⟨b', hb'L, hbb', hwb'⟩ := hdens b hb hb0
    have hwb0 : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb0
    have hb'0 : b' ≠ 0 := by intro h; rw [h, map_zero] at hwb'; exact hwb0 hwb'.symm
    obtain ⟨γ, a, hγ, hwγ⟩ := hgen b' hb'L hb'0
    obtain ⟨m, hm⟩ : ∃ m : Ω, m = (γ : Ω) * ∏ i, x i ^ a i := ⟨_, rfl⟩
    have hm0 : m ≠ 0 := by
      rw [hm]
      exact mul_ne_zero (by simpa using hγ) (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hval.1 i))
    have hwm : w m = w b' := by rw [hwγ, hm, map_mul, map_prod]; simp only [map_zpow₀]
    have hmL : m ∈ L := hm ▸ mul_mem (L.algebraMap_mem γ) (prod_mem fun i _ => zpow_mem (hxL i) _)
    have hmK0 : m ∈ grothendieckGroup C x W θ :=
      hm ▸ mul_mem ((grothendieckGroup C x W θ).algebraMap_mem γ) (prod_mem fun i _ => zpow_mem (hK0 (by simp)) _)
    obtain ⟨Q, D, -, -, -, hlt⟩ := happ' (b' / m) (div_mem hb'L hmL) (by
      rw [map_div₀, hwm, div_self ((Valuation.ne_zero_iff w).2 hb'0)])
    refine ⟨m * ((Q.map (evalWeight C W)).eval θ / evalWeight C W D), mul_mem hmK0 (hqK0 Q D), ?_⟩
    have hmm : m * (b' / m) = b' := by field_simp
    have e : b - m * ((Q.map (evalWeight C W)).eval θ / evalWeight C W D) =
        (b - b') + m * (b' / m - (Q.map (evalWeight C W)).eval θ / evalWeight C W D) := by
      rw [mul_sub, hmm]; ring
    rw [e]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt hbb' ?_)
    rw [map_mul, hwm, hwb']
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 hwb0) hlt
  refine ⟨x, W, θ, F, ⟨hval, hres, ⟨hθ1, P, hPc, hlead, hθroot, hder⟩, ?_, ?_⟩, hF, hFsub, ?_⟩
  · intro b hb hb0
    obtain ⟨b', hb'L, -, hwb'⟩ := hdens b (hK0FL hb) hb0
    have hb'0 : b' ≠ 0 := by
      intro h; rw [h, map_zero] at hwb'; exact (Valuation.ne_zero_iff w).2 hb0 hwb'.symm
    obtain ⟨γ, a, hγ, h⟩ := hgen b' hb'L hb'0
    exact ⟨γ, a, hγ, hwb' ▸ h⟩
  · intro u hu hu1
    have hu0 : u ≠ 0 := by intro h; rw [h, map_zero] at hu1; exact zero_ne_one hu1
    obtain ⟨u', hu'L, hlt, hwu'⟩ := hdens u (hK0FL hu) hu0
    rw [hu1] at hlt hwu'
    obtain ⟨Q, D, hQc, hDc, hD1, hlt2⟩ := happ' u' hu'L hwu'
    refine ⟨Q, D, hQc, hDc, hD1, ?_⟩
    have e : u - (Q.map (evalWeight C W)).eval θ / evalWeight C W D =
        (u - u') + (u' - (Q.map (evalWeight C W)).eval θ / evalWeight C W D) := by ring
    rw [e]; exact lt_of_le_of_lt (w.map_add _ _) (max_lt hlt hlt2)
  · intro a ha
    constructor
    · refine isAlgebraic_of_le ?_ (h5 hp hS L r s hL hI x W hxL hWL hval hres a ha)
      refine adjoin_le_iff.2 ?_
      rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩)
      · rw [SetLike.mem_coe, ← SetLike.mem_coe, hF]; exact mem_henselization_of_mem w _ (hK0 (by simp))
      · rw [SetLike.mem_coe, ← SetLike.mem_coe, hF]; exact mem_henselization_of_mem w _ (hK0 (by simp))
    · intro b hb hb0
      have hle : (adjoin F ({a} : Set Ω)).toSubfield ≤ FL.toSubfield := by
        rw [adjoin_toSubfield]
        refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
        · rintro _ ⟨c, rfl⟩
          have := hFsub c.2
          rw [← hFL] at this; exact this
        · rw [Set.singleton_subset_iff]
          show a ∈ (FL : Set Ω); rw [hFL]; exact ha
      have hbL : b ∈ henselization w L := by rw [← hFL]; exact hle hb
      obtain ⟨c, hc, hlt⟩ := hkey b hbL hb0
      refine ⟨c, ?_, hlt⟩
      rw [← SetLike.mem_coe, hF]; exact mem_henselization_of_mem w _ hc

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
