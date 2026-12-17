import Foliation.AllRanks.Local.GradedData.ChartExpansionStatements
import Foliation.AllRanks.Local.GradedData.DerivationFrameExpansion
import Foliation.CodimOne.CurvesInputs.EvaluationOfLogDerivation
import Foliation.CodimOne.CurvesInputs.ExpansionChoicesExist

universe u

namespace Foliation.AllRanks.Local.GradedData

open Curves.LocalToGlobal Curves.Local.Derivations Foliation.Statement GradedData

theorem add_sum_mul_regroup {R : Type*} [CommRing R] {e : ℕ} (r' : ℕ) (n c B : Fin e → R) (d : Fin e → Fin e → R)
    (u : R) (hc : ∀ j : Fin e, r' ≤ (j : ℕ) → c j = B j + ∑ j', n j' * d j j') :
    u + ∑ j, n j * c j = u + (∑ l' : Fin e, if r' ≤ (l' : ℕ) then B l' * n l' else 0) +
      (∑ i : Fin e, if (i : ℕ) < r' then n i * (c i + ∑ j : Fin e, if r' ≤ (j : ℕ) then n j * d j i else 0)
        else 0) +
      ∑ l' : Fin e, ∑ l'' : Fin e, if r' ≤ (l' : ℕ) ∧ r' ≤ (l'' : ℕ) then n l' * n l'' * d l' l'' else 0 := by
  have hj : ∀ j : Fin e, n j * c j = ((if (j : ℕ) < r' then n j * c j else 0) +
      (if r' ≤ (j : ℕ) then B j * n j else 0)) +
      (∑ i : Fin e, if (i : ℕ) < r' ∧ r' ≤ (j : ℕ) then n i * (n j * d j i) else 0) +
      ∑ l'' : Fin e, if r' ≤ (j : ℕ) ∧ r' ≤ (l'' : ℕ) then n j * n l'' * d j l'' else 0 := by
    intro j
    by_cases h : (j : ℕ) < r'
    · have h' : ¬ r' ≤ (j : ℕ) := not_le.2 h
      simp [h, h']
    · have h' : r' ≤ (j : ℕ) := not_lt.1 h
      simp only [h, h', if_false, if_true, and_true, true_and, zero_add]
      rw [hc j h', mul_add, Finset.mul_sum, mul_comm (n j) (B j), add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : (i : ℕ) < r'
      · have hi' : ¬ r' ≤ (i : ℕ) := not_le.2 hi
        simp only [hi, hi', if_true, if_false, add_zero]; ring
      · have hi' : r' ≤ (i : ℕ) := not_lt.1 hi
        simp only [hi, hi', if_true, if_false, zero_add]; ring
  rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_comm (f := fun (j i : Fin e) => if (i : ℕ) < r' ∧ r' ≤ (j : ℕ) then n i * (n j * d j i) else 0)]
  have hi : ∀ i : Fin e, (if (i : ℕ) < r' then n i * (c i + ∑ j : Fin e, if r' ≤ (j : ℕ) then n j * d j i else 0)
      else 0) = (if (i : ℕ) < r' then n i * c i else 0) +
        ∑ j : Fin e, if (i : ℕ) < r' ∧ r' ≤ (j : ℕ) then n i * (n j * d j i) else 0 := by
    intro i
    by_cases h : (i : ℕ) < r'
    · simp only [h, if_true, true_and, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · simp [h]
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib]
  ring

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E}

theorem frameCoefficients_mem_of_inHenselLogDerivations (hS : S.IsStandardRings) {X : Derivation k E E} (hX : InHenselLogDerivations S X) :
    (∀ p, derivCoordCoeff S X p ∈ S.strictHenselization) ∧ (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → derivParamLogCoeff S X i ∈ S.strictHenselization) ∧ (∀ l, derivParam S X l ∈ S.strictHenselization) := by
  obtain ⟨s, hs, X', hX', rfl⟩ := hX
  refine ⟨fun p => ?_, fun i hi => ?_, fun l => ?_⟩
  · have e : derivCoordCoeff S (s • X') p = s * derivCoordCoeff S X' p := by
      rcases p with i | j | q <;> simp [derivCoordCoeff, Derivation.smul_apply, mul_div_assoc]
    rw [e]; exact S.strictHenselization.mul_mem hs (hS.kummerNormalization_le (derivCoordCoeff_mem_Osharp hS hX'.1 p))
  · obtain ⟨g, hg, hgeq⟩ := hX'.2 i hi
    by_cases hn : S.regularParams i = 0
    · simp [derivParamLogCoeff, hn]
    · have e : derivParamLogCoeff S (s • X') i = s * g := by
        simp only [derivParamLogCoeff, Derivation.smul_apply, smul_eq_mul, hgeq]; field_simp
      rw [e]; exact S.strictHenselization.mul_mem hs (hS.kummerNormalization_le hg)
  · show (s • X') (S.regularParams l) ∈ S.strictHenselization
    rw [Derivation.smul_apply, smul_eq_mul]
    exact S.strictHenselization.mul_mem hs (hS.kummerNormalization_le (hX'.1 _ (hS.regularParams_mem l)))

theorem frameDerivations_and_expansions (hSG : IsGradedStandard S) :
    DualDerivationsExist S ∧
    (∀ h ∈ S.strictHenselization, ∃ c : Fin S.dim → E, (∀ i, c i ∈ S.strictHenselization) ∧ h = S.residueEvalInv (S.residueEval h) + ∑ i, S.regularParams i * c i) ∧
    (∀ X : Derivation k E E, InHenselLogDerivations S X →
      ∃ (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E) (Bco eli : Fin S.dim → Fin S.dim → E)
        (elll : Fin S.dim → Fin S.dim → Fin S.dim → E), HasCoefficientExpansions S X fpc aij Bco eli elll) ∧
    ∀ X : Derivation k E E, IsLogDerivation S X → (∀ h ∈ S.kummerNormalization, S.residueEval h = 0 → S.residueEval (X h) = 0) →
      ∀ h ∈ S.kummerNormalization, S.residueEval (X h) = derivationToFun (Statement.residueDerivation S X) (S.residueEval h) := by
  have hS : S.IsStandardRings := hSG.toIsStandardRings
  have hL1 : CoefficientFieldLifts S := StrictHenselianSetting.coefficientFieldLifts_of_isHenselizationAt_of_isStdRg hS regularSystemOfParametersAlgebraicIndependent (CodimOne.CurvesInputs.isHenselizationAt_Osh_adjoin_coefficientFieldAndParams hS)
  have hDer := CodimOne.CurvesInputs.dualDerivationsExist_of_coefficientFieldLifts S hS hL1
  have hexp : ∀ h ∈ S.strictHenselization, ∃ c : Fin S.dim → E, (∀ i, c i ∈ S.strictHenselization) ∧ h = S.residueEvalInv (S.residueEval h) + ∑ i, S.regularParams i * c i :=
    fun h hh => StrictHenselianSetting.eq_up_ev_add_sum_n_mul hS hL1 (CodimOne.CurvesInputs.kerEvGeneratedByParams_of_isStandardRings hS) hh
  refine ⟨hDer, hexp, ?_, ?_⟩
  · intro X hX
    obtain ⟨hfp, hai, hel⟩ := frameCoefficients_mem_of_inHenselLogDerivations hS hX
    choose fpc hfpc1 hfpc2 using fun p => hexp _ (hfp p)
    have hai' : ∀ i : Fin S.dim, ∃ c : Fin S.dim → E, (∀ j, c j ∈ S.strictHenselization) ∧
        ((i : ℕ) < S.numRoots → derivParamLogCoeff S X i = S.residueEvalInv (S.residueEval (derivParamLogCoeff S X i)) + ∑ j, S.regularParams j * c j) := by
      intro i
      by_cases hi : (i : ℕ) < S.numRoots
      · obtain ⟨c, hc1, hc2⟩ := hexp _ (hai i hi); exact ⟨c, hc1, fun _ => hc2⟩
      · exact ⟨0, fun _ => S.strictHenselization.zero_mem, fun h => absurd h hi⟩
    choose aij haij1 haij2 using hai'
    choose cl hcl1 hcl2 using fun l => hexp _ (hel l)
    choose dd hdd1 hdd2 using fun l j => hexp _ (hcl1 l j)
    refine ⟨fpc, aij, fun l j => S.residueEvalInv (S.residueEval (cl l j)),
      fun l i => cl l i + ∑ j : Fin S.dim, (if S.numRoots ≤ (j : ℕ) then S.regularParams j * dd l j i else 0),
      fun l j j' => dd l j j', fun p => hfpc2 p, fun i hi => haij2 i hi, fun l _ => ?_, fun p i => hfpc1 p i,
      fun i j => haij1 i j, fun l i => ?_, fun l j j' => hdd1 l j j', fun l l' => ?_⟩
    · exact (hcl2 l).trans (add_sum_mul_regroup S.numRoots S.regularParams (cl l) (fun j => S.residueEvalInv (S.residueEval (cl l j))) (dd l)
        (S.residueEvalInv (S.residueEval (derivParam S X l))) (fun j _ => hdd2 l j))
    · refine S.strictHenselization.add_mem (hcl1 l i) (sum_mem fun j _ => ?_)
      split_ifs
      · exact S.strictHenselization.mul_mem (hS.kummerNormalization_le (hS.regularParams_mem j)) (hdd1 l j i)
      · exact S.strictHenselization.zero_mem
    · exact (up_spec hS hL1 (hS.residueEval_mem _ (hcl1 l l'))).1
  · intro X hX hXm h hh
    exact CodimOne.CurvesInputs.ev_apply_eq_derivationToFun_residueDerivation hS hX.1 hDer.1 hXm h hh

end Foliation.AllRanks.Local.GradedData

namespace Foliation.AllRanks.Local.GradedData

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem gradedFrameDerivationsExist : FrameExpansionsOverGradedRing (k := k) (Ω := Ω) (E := E) := fun _ hS => frameDerivations_and_expansions hS

end Foliation.AllRanks.Local.GradedData
