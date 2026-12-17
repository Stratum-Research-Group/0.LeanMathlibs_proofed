import Foliation.AllRanks.Local.TerminalCase.ModuloResiduesReduction

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition SplittingOperator Local.Statement Statement GradedData RuleLists Foliation.Statement TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem ev_scaledParamDerivation_derivParam_eq_ev_Bco (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S) {X : Derivation k E E}
    {fpc : S.CoordIndex → Fin S.dim → E} {aij : Fin S.dim → Fin S.dim → E} {Bco eli : Fin S.dim → Fin S.dim → E}
    {elll : Fin S.dim → Fin S.dim → Fin S.dim → E} (hE : HasCoefficientExpansions S X fpc aij Bco eli elll) (a b : Fin S.dim)
    (ha : S.numRoots ≤ (a : ℕ)) (hb : S.numRoots ≤ (b : ℕ)) :
    S.residueEval (S.scaledParamDerivation (fun _ => 0) b (Statement.derivParam S X a)) = S.residueEval (Bco a b) := by
  classical
  have hM0 : ∀ i : Fin S.dim, (fun _ : Fin S.dim => (0 : ℝ)) i ∈ divisibleValueGroup S.residueField := fun _ => zero_mem _
  have hX0 : S.liftedMonomial 0 = 1 := ExpansionFormula.xpow_zero hS hL1
  have hω : ∀ i, S.scaledParam (fun _ => 0) i = S.regularParams i := fun i => by
    unfold scaledParam; rw [hX0, div_one]
  have hDn : ∀ i, S.scaledParamDerivation (fun _ => 0) b (S.regularParams i) = if b = i then 1 else 0 := fun i => by
    rw [← hω i]; exact (ExpansionFormula.scaledParamDerivation_actsViaResidueEval_zero_and_apply_omega hS hL1 hDer hM0 b).2 i
  have hDF : ∀ f ∈ S.liftFieldAlgClosure, S.scaledParamDerivation (fun _ => 0) b f = 0 := fun f hf => ExpansionFormula.scaledParamDerivation_eq_zero_of_mem_liftFieldAlgClosure hS hL1 hDer hM0 b hf
  have hnO : ∀ i, S.regularParams i ∈ S.strictHenselization := fun i => hS.kummerNormalization_le (hS.regularParams_mem i)
  have hδO : ∀ i, S.scaledParamDerivation (fun _ => 0) b (S.regularParams i) ∈ S.strictHenselization := fun i => by
    rw [hDn i]; split_ifs
    · exact S.strictHenselization.one_mem
    · exact S.strictHenselization.zero_mem
  have hDO : ∀ s ∈ S.strictHenselization, S.scaledParamDerivation (fun _ => 0) b s ∈ S.strictHenselization :=
    DerivationFormula.derivation_mem_of_generators_of_isHenselizationAt hL1.2.2.2.2.2.2.2 (Set.union_subset (fun x hx => hx.1) (by rintro _ ⟨i, rfl⟩; exact hnO i))
      (S.scaledParamDerivation (fun _ => 0) b) (by
        rintro x (hx | ⟨i, rfl⟩)
        · rw [hDF x hx]; exact S.strictHenselization.zero_mem
        · exact hδO i)
  have hn0 : ∀ i, S.residueEval (S.regularParams i) = 0 := fun i => ev_n_eq_zero_of_isStdRg hS i
  set D := S.scaledParamDerivation (fun _ => 0) b with hDdef

  have hψadd : ∀ s ∈ S.strictHenselization, ∀ t ∈ S.strictHenselization, S.residueEval (D (s + t)) = S.residueEval (D s) + S.residueEval (D t) := fun s hs t ht => by
    rw [map_add, hS.residueEval_add _ (hDO s hs) _ (hDO t ht)]
  have hψsum : ∀ (s : Finset (Fin S.dim)) (f : Fin S.dim → E), (∀ i ∈ s, f i ∈ S.strictHenselization) →
      S.residueEval (D (∑ i ∈ s, f i)) = ∑ i ∈ s, S.residueEval (D (f i)) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [ExpansionFormula.eval_zero hS]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        hψadd _ (hf i (Finset.mem_insert_self _ _)) _ (sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]
  have hψ0 : S.residueEval (D 0) = 0 := by rw [map_zero]; exact ExpansionFormula.eval_zero hS

  have hmulR : ∀ i, ∀ s ∈ S.strictHenselization, S.residueEval (D (s * S.regularParams i)) = if b = i then S.residueEval s else 0 := by
    intro i s hs
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hS.residueEval_add _ (mul_mem hs (hδO i)) _ (mul_mem (hnO i) (hDO s hs)),
      hS.residueEval_mul _ (hnO i) _ (hDO s hs), hn0, zero_mul, add_zero, hDn]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]; exact ExpansionFormula.eval_zero hS
  have hmulL : ∀ i, ∀ s ∈ S.strictHenselization, S.residueEval (D (S.regularParams i * s)) = if b = i then S.residueEval s else 0 := fun i s hs => by
    rw [mul_comm]; exact hmulR i s hs
  have hnn : ∀ i i', ∀ s ∈ S.strictHenselization, S.residueEval (D (S.regularParams i * S.regularParams i' * s)) = 0 := by
    intro i i' s hs
    have hp : S.regularParams i * S.regularParams i' ∈ S.strictHenselization := mul_mem (hnO i) (hnO i')
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [hS.residueEval_add _ (mul_mem hp (hDO s hs)) _ (mul_mem hs (add_mem (mul_mem (hnO i) (hδO i')) (mul_mem (hnO i') (hδO i)))),
      hS.residueEval_mul _ hp _ (hDO s hs), hS.residueEval_mul _ (hnO i) _ (hnO i'), hn0, zero_mul, zero_mul, zero_add,
      hS.residueEval_mul _ hs _ (add_mem (mul_mem (hnO i) (hδO i')) (mul_mem (hnO i') (hδO i))),
      hS.residueEval_add _ (mul_mem (hnO i) (hδO i')) _ (mul_mem (hnO i') (hδO i)),
      hS.residueEval_mul _ (hnO i) _ (hδO i'), hS.residueEval_mul _ (hnO i') _ (hδO i), hn0, hn0, zero_mul, zero_mul, add_zero,
      mul_zero]
  obtain ⟨-, -, hel, -, -, hOeli, hOelll, hF⟩ := hE
  rw [hel a ha]
  have hupO : S.residueEvalInv (Statement.derivParamResidue S X a) ∈ S.strictHenselization := by
    unfold residueEvalInv; split_ifs with h
    · exact h.choose_spec.1.1
    · exact S.strictHenselization.zero_mem
  have hupF : S.residueEvalInv (Statement.derivParamResidue S X a) ∈ S.liftFieldAlgClosure ∨ S.residueEvalInv (Statement.derivParamResidue S X a) = 0 := by
    unfold residueEvalInv; split_ifs with h
    · exact Or.inl h.choose_spec.1
    · exact Or.inr rfl
  have hs1 : ∀ l' ∈ (Finset.univ : Finset (Fin S.dim)),
      (if S.numRoots ≤ (l' : ℕ) then Bco a l' * S.regularParams l' else 0) ∈ S.strictHenselization := fun l' _ => by
    split_ifs
    · exact mul_mem (hF a l').1 (hnO l')
    · exact zero_mem _
  have hs2 : ∀ i ∈ (Finset.univ : Finset (Fin S.dim)),
      (if (i : ℕ) < S.numRoots then S.regularParams i * eli a i else 0) ∈ S.strictHenselization := fun i _ => by
    split_ifs
    · exact mul_mem (hnO i) (hOeli a i)
    · exact zero_mem _
  have hs3 : ∀ l' ∈ (Finset.univ : Finset (Fin S.dim)), (∑ l'' : Fin S.dim,
      if S.numRoots ≤ (l' : ℕ) ∧ S.numRoots ≤ (l'' : ℕ) then S.regularParams l' * S.regularParams l'' * elll a l' l'' else 0) ∈ S.strictHenselization := fun l' _ =>
    sum_mem fun l'' _ => by
      split_ifs
      · exact mul_mem (mul_mem (hnO l') (hnO l'')) (hOelll a l' l'')
      · exact zero_mem _
  rw [hψadd _ (add_mem (add_mem hupO (sum_mem hs1)) (sum_mem hs2)) _ (sum_mem hs3),
    hψadd _ (add_mem hupO (sum_mem hs1)) _ (sum_mem hs2), hψadd _ hupO _ (sum_mem hs1),
    hψsum _ _ hs1, hψsum _ _ hs2, hψsum _ _ hs3]
  have e0 : S.residueEval (D (S.residueEvalInv (Statement.derivParamResidue S X a))) = 0 := by
    rcases hupF with h | h
    · rw [hDF _ h]; exact ExpansionFormula.eval_zero hS
    · rw [h]; exact hψ0
  have e2 : ∀ i ∈ (Finset.univ : Finset (Fin S.dim)),
      S.residueEval (D (if (i : ℕ) < S.numRoots then S.regularParams i * eli a i else 0)) = 0 := fun i _ => by
    split_ifs with hi
    · rw [hmulL i _ (hOeli a i), if_neg]
      intro h; rw [← h] at hi; omega
    · exact hψ0
  have e3 : ∀ l' ∈ (Finset.univ : Finset (Fin S.dim)), S.residueEval (D (∑ l'' : Fin S.dim,
      if S.numRoots ≤ (l' : ℕ) ∧ S.numRoots ≤ (l'' : ℕ) then S.regularParams l' * S.regularParams l'' * elll a l' l'' else 0)) = 0 := fun l' _ => by
    rw [hψsum _ _ fun l'' _ => by
      split_ifs
      · exact mul_mem (mul_mem (hnO l') (hnO l'')) (hOelll a l' l'')
      · exact zero_mem _]
    refine Finset.sum_eq_zero fun l'' _ => ?_
    split_ifs
    · exact hnn l' l'' _ (hOelll a l' l'')
    · exact hψ0
  rw [e0, Finset.sum_eq_zero e2, Finset.sum_eq_zero e3, zero_add, add_zero, add_zero]
  rw [Finset.sum_eq_single b]
  · rw [if_pos hb, hmulR b _ (hF a b).1, if_pos rfl]
  · intro l' _ hl'
    split_ifs
    · rw [hmulR l' _ (hF a l').1, if_neg (Ne.symm hl')]
    · exact hψ0
  · intro h; exact absurd (Finset.mem_univ b) h

theorem ev_linearCoeff_eq_of_hasCoefficientExpansions (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S) {X : Derivation k E E}
    {fpc fpc' : S.CoordIndex → Fin S.dim → E} {aij aij' : Fin S.dim → Fin S.dim → E} {Bco eli Bco' eli' : Fin S.dim → Fin S.dim → E}
    {elll elll' : Fin S.dim → Fin S.dim → Fin S.dim → E} (hE : HasCoefficientExpansions S X fpc aij Bco eli elll)
    (hE' : HasCoefficientExpansions S X fpc' aij' Bco' eli' elll') (a b : Fin S.dim) (ha : S.numRoots ≤ (a : ℕ)) (hb : S.numRoots ≤ (b : ℕ)) :
    S.residueEval (Bco a b) = S.residueEval (Bco' a b) :=
  (ev_scaledParamDerivation_derivParam_eq_ev_Bco hS hL1 hDer hE a b ha hb).symm.trans (ev_scaledParamDerivation_derivParam_eq_ev_Bco hS hL1 hDer hE' a b ha hb)

end

theorem linearCoeffResiduesAgree_of_isTerminalChart {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {TS : TerminalSettingData S Ξ}
    (hTS : TS.IsTerminalSettingData) {CS : TerminalChartData TS} (hCS : CS.IsTerminalChart) : LinearCoeffResiduesAgree CS := by
  intro j l l' a b ha hb
  have hSr := hTS.isStdG.toIsStandardRings
  have hL1 : CoefficientFieldLifts S := (hasSettingValuationFacts_of_toIsStandardRings hSr).b2L1
  have hDer : DualDerivationsExist S := CodimOne.CurvesInputs.dualDerivationsExist_of_coefficientFieldLifts S hSr hL1
  obtain ⟨fpc', aij', Bco', eli', elll', hE', -, hB', -, -⟩ := frameExpansionOfTerminalDerivation S Ξ TS hTS j
  have hra : S.numRoots ≤ (a : ℕ) := by omega
  have hrb : S.numRoots ≤ (b : ℕ) := by omega
  rw [ev_linearCoeff_eq_of_hasCoefficientExpansions hSr hL1 hDer (hCS.frameDeriv_expansion j).1 hE' a b hra hrb]
  exact hB' l l' a b ha hb

theorem frameDerivationExpansion_holds : FrameDerivInChartLattice (k := k) (Ω := Ω) (E := E) :=
  frameDerivationExpansion_of_forall_linearCoeffResiduesAgree fun _ _ _ _ _ hTS _ hCS => linearCoeffResiduesAgree_of_isTerminalChart hTS hCS

theorem terminalSpanFreeBracketClosed_holds : FrameSpanFree (k := k) (Ω := Ω) (E := E) := terminalSpan_free_bracketClosed_of_delta_mem_chartLogDerivations frameDerivationExpansion_holds

end Foliation.AllRanks.Local.TerminalCase
