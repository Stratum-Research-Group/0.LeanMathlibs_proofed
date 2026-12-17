import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.ResidueLiftTranscendence
open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange IntermediateField

universe u

namespace ResidueTranscendenceDegree

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem residue_eq_zero_iff (z : w.valuationSubring) :
    IsLocalRing.residue _ z = 0 ↔ w (z : Ω) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.valuationSubring.integers w).isUnit_iff_valuation_eq_one]
  exact ⟨fun h => lt_of_le_of_ne z.2 h, fun h => h.ne⟩

noncomputable def residueOrZero (x : Ω) : IsLocalRing.ResidueField w.valuationSubring :=
  if h : w x ≤ 1 then IsLocalRing.residue _ ⟨x, h⟩ else 0

theorem residueOrZero_coe (z : w.valuationSubring) : residueOrZero w (z : Ω) = IsLocalRing.residue _ z := by
  unfold residueOrZero; rw [dif_pos (show w (z : Ω) ≤ 1 from z.2)]

theorem residueOrZero_eq_zero_iff {x : Ω} (hx : w x ≤ 1) : residueOrZero w x = 0 ↔ w x < 1 := by
  have := residueOrZero_coe w ⟨x, hx⟩
  simp only at this
  rw [this, residue_eq_zero_iff]

theorem residueOrZero_eq_of_sub_lt_one {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) (h : w (x - y) < 1) : residueOrZero w x = residueOrZero w y := by
  have h1 := residueOrZero_coe w ⟨x, hx⟩
  have h2 := residueOrZero_coe w ⟨y, hy⟩
  simp only at h1 h2
  rw [h1, h2, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact h

variable (κ' : Subfield Ω) (hκle : ∀ c : κ', w (c : Ω) ≤ 1)

noncomputable def subfieldToValuationSubring : κ' →+* w.valuationSubring := κ'.subtype.codRestrict w.valuationSubring hκle

theorem residueOrZero_eval₂ {σ : Type*} (Q : MvPolynomial σ κ') (x : σ → Ω) (hx : ∀ i, w (x i) ≤ 1) :
    residueOrZero w (MvPolynomial.eval₂ (algebraMap κ' Ω) x Q) =
      MvPolynomial.eval₂ ((IsLocalRing.residue _).comp (subfieldToValuationSubring w κ' hκle)) (fun i => residueOrZero w (x i)) Q := by
  let xO : σ → w.valuationSubring := fun i => ⟨x i, hx i⟩
  have hc : (algebraMap w.valuationSubring Ω).comp (subfieldToValuationSubring w κ' hκle) = algebraMap κ' Ω :=
    RingHom.ext fun _ => rfl
  have h1 := MvPolynomial.eval₂_comp_left (algebraMap w.valuationSubring Ω) (subfieldToValuationSubring w κ' hκle) xO Q
  rw [hc] at h1
  have h1' : MvPolynomial.eval₂ (algebraMap κ' Ω) x Q =
      ((MvPolynomial.eval₂ (subfieldToValuationSubring w κ' hκle) xO Q : w.valuationSubring) : Ω) := h1.symm
  rw [h1', residueOrZero_coe, MvPolynomial.eval₂_comp_left]
  congr 1
  funext i
  exact (residueOrZero_coe w (xO i)).symm

end

theorem restrict_apply {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ' : Subfield Ω} (L' : IntermediateField κ' Ω)
    (z : L') : Desingularization.restrict w L' z = w (z : Ω) := rfl

theorem coe_aeval_eq_eval₂ {Ω : Type u} [Field Ω] (κ' : Subfield Ω) (L' : IntermediateField κ' Ω) {σ : Type*}
    (V : σ → L') (Q : MvPolynomial σ κ') :
    ((MvPolynomial.aeval V Q : L') : Ω) = MvPolynomial.eval₂ (algebraMap κ' Ω) (fun i => (V i : Ω)) Q := by
  rw [MvPolynomial.aeval_def]
  have hc : (algebraMap L' Ω).comp (algebraMap κ' L') = algebraMap κ' Ω := RingHom.ext fun _ => rfl
  have := MvPolynomial.eval₂_comp_left (algebraMap L' Ω) (algebraMap κ' L') V Q
  rw [hc] at this
  exact this

end ResidueTranscendenceDegree

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.ResidueTranscendenceDegree

variable (p : ℕ) [Fact p.Prime]

theorem resTrdegEqOfResiduallyIndep : ResTrdegEqOfResiduallyIndep.{u} p := by
  intro Ω _ _ w A hA κ' ι₀ hsurj hmove hκ' S L' hcl b W h1 h2
  have hκle : ∀ c : κ', w (c : Ω) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hκ' c hc).le
  have hind : ∀ {n : ℕ} (V : Fin n → L'), Desingularization.AlgebraicIndependentResidues κ' (Desingularization.restrict w L') V ↔
      ∀ Q : MvPolynomial (Fin n) κ', Q ≠ 0 →
        w (MvPolynomial.eval₂ (algebraMap κ' Ω) (fun i => (V i : Ω)) Q) = 1 := by
    intro n V
    simp only [Desingularization.AlgebraicIndependentResidues, restrict_apply, coe_aeval_eq_eval₂]
  have hWle : ∀ i, w (W i : Ω) ≤ 1 := fun i => by
    classical
    have := h1 (MvPolynomial.X i) (fun m => by
      rw [MvPolynomial.coeff_X]
      split_ifs
      · exact A.one_mem
      · exact A.zero_mem) ⟨Finsupp.single i 1, by simp⟩
    rw [MvPolynomial.eval_X] at this
    exact this.le
  have hE1 : ∀ Q : MvPolynomial (Fin b) κ', Q ≠ 0 →
      w (MvPolynomial.eval₂ (algebraMap κ' Ω) (fun i => (W i : Ω)) Q) = 1 := by
    intro Q hQ
    obtain ⟨P, hPA, hP1, hPd⟩ := exists_lift_coeff_sub_lt_one w A κ' ι₀ hsurj hmove hκ' Q
    have hw1 := h1 P hPA (hP1 hQ)
    have hd := valuation_eval_sub_eval_lt_one w P _ _ hWle hPd
    rw [← MvPolynomial.eval_map, ← hw1]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hw1]
    exact hd
  have hResiduesAlgIndep : Desingularization.AlgebraicIndependentResidues κ' (Desingularization.restrict w L') W := (hind W).2 hE1
  have hbound : ∀ (n : ℕ) (V : Fin n → L'), Desingularization.AlgebraicIndependentResidues κ' (Desingularization.restrict w L') V → n ≤ b := by
    intro n V hV
    rw [hind] at hV
    have hVle : ∀ i, w (V i : Ω) = 1 := fun i => by
      have := hV (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
      rwa [MvPolynomial.eval₂_X] at this
    let _ : Algebra κ' (IsLocalRing.ResidueField w.valuationSubring) :=
      ((IsLocalRing.residue _).comp (subfieldToValuationSubring w κ' hκle)).toAlgebra
    have hev : ∀ {σ : Type} (Q : MvPolynomial σ κ') (x : σ → Ω), (∀ i, w (x i) ≤ 1) →
        residueOrZero w (MvPolynomial.eval₂ (algebraMap κ' Ω) x Q) = MvPolynomial.aeval (fun i => residueOrZero w (x i)) Q := by
      intro σ Q x hx
      rw [residueOrZero_eval₂ w κ' hκle Q x hx, MvPolynomial.aeval_def]
      rfl
    let Wb : Fin b → IsLocalRing.ResidueField w.valuationSubring := fun i => residueOrZero w (W i : Ω)
    let Vb : Fin n → IsLocalRing.ResidueField w.valuationSubring := fun i => residueOrZero w (V i : Ω)
    have hWb : AlgebraicIndependent κ' Wb := by
      rw [algebraicIndependent_iff]
      intro Q hQ
      by_contra hne
      have h := hE1 Q hne
      rw [← hev Q _ hWle, residueOrZero_eq_zero_iff w h.le] at hQ
      exact (ne_of_lt hQ) h
    have hVb : AlgebraicIndependent κ' Vb := by
      rw [algebraicIndependent_iff]
      intro Q hQ
      by_contra hne
      have h := hV Q hne
      rw [← hev Q _ (fun i => (hVle i).le), residueOrZero_eq_zero_iff w h.le] at hQ
      exact (ne_of_lt hQ) h
    have halg : ∀ i, IsAlgebraic (Algebra.adjoin κ' (Set.range Wb)) (Vb i) := by
      intro i
      obtain ⟨s, hs, hds⟩ := hcl (V i : Ω) (V i).2 1 one_pos
      have hs1 : w s = 1 := by
        rw [← hVle i]
        apply Valuation.map_eq_of_sub_lt
        rw [Valuation.map_sub_swap, hVle i]
        exact hds
      have hrs : Vb i = residueOrZero w s := residueOrZero_eq_of_sub_lt_one w (hVle i).le hs1.le hds
      obtain ⟨P, hPA, hP1, hPs⟩ := h2 s hs hs1.le
      obtain ⟨Q, hQ, hQd⟩ := exists_ne_zero_coeff_sub_lt_one w A κ' ι₀ hmove P hPA hP1
      let x : Option (Fin b) → Ω := fun o => Option.elim o s (fun j => (W j : Ω))
      have hxle : ∀ o, w (x o) ≤ 1 := by
        rintro (_ | j)
        · exact hs1.le
        · exact hWle j
      have hd := valuation_eval_sub_eval_lt_one w P _ x hxle hQd
      have hsmall : w (MvPolynomial.eval₂ (algebraMap κ' Ω) x Q) < 1 := by
        rw [← MvPolynomial.eval_map]
        have : MvPolynomial.eval x (Q.map (algebraMap κ' Ω)) = MvPolynomial.eval x P -
            (MvPolynomial.eval x P - MvPolynomial.eval x (Q.map (algebraMap κ' Ω))) := by ring
        rw [this]
        exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt hPs hd)
      have hz : MvPolynomial.aeval (fun o => residueOrZero w (x o)) Q = 0 := by
        rw [← hev Q x hxle]
        exact (residueOrZero_eq_zero_iff w hsmall.le).2 hsmall
      have hni : ¬ AlgebraicIndependent κ' (fun o : Option (Fin b) => o.elim (residueOrZero w s) Wb) := by
        intro hai
        apply hQ
        refine (algebraicIndependent_iff.1 hai) Q ?_
        have hfx : (fun o : Option (Fin b) => o.elim (residueOrZero w s) Wb) = fun o => residueOrZero w (x o) := by
          funext o
          cases o <;> rfl
        rw [hfx]
        exact hz
      rw [hWb.option_iff_transcendental] at hni
      rw [hrs]
      exact not_not.1 hni
    let E := IntermediateField.adjoin κ' (Set.range Wb)
    have hint : ∀ y ∈ Set.range Vb, IsIntegral E y := by
      rintro _ ⟨i, rfl⟩
      exact (isAlgebraic_adjoin_iff.2 (halg i)).isIntegral
    have htr := trdeg_adjoin_eq_of_isIntegral E (Set.range Vb) hint
    have htrE : Algebra.trdeg κ' E ≤ b := trdeg_adjoin_range_le Wb
    let VF : Fin n → adjoin E (Set.range Vb) := fun i => ⟨Vb i, subset_adjoin _ _ ⟨i, rfl⟩⟩
    have hVF : AlgebraicIndependent κ' VF :=
      AlgebraicIndependent.of_comp (((adjoin E (Set.range Vb)).val).restrictScalars κ') hVb
    have hc := hVF.lift_cardinalMk_le_trdeg
    rw [htr] at hc
    have hnb : ((n : Cardinal.{u})) ≤ b := by
      simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at hc
      exact hc.trans htrE
    exact_mod_cast hnb
  refine ⟨hResiduesAlgIndep, ?_⟩
  show sSup _ = b
  exact IsGreatest.csSup_eq ⟨⟨W, hResiduesAlgIndep⟩, fun n ⟨V, hV⟩ => hbound n V hV⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange
