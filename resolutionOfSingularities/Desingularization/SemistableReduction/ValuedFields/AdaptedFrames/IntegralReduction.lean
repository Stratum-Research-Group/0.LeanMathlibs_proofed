import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DegreeEvaluation
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

lemma isIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → U.O) (hf : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f i : series j P)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral ((∑ i ∈ s, f i : U.O) : series j P) := by
  have hmem : ((∑ i ∈ s, f i : U.O) : series j P) ∈ integralSubring j P := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Subring.sum_mem _ fun i hi => hf i hi
  exact hmem

lemma isIntegral_mul_of_isIntegral {f g : U.O} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f : series j P)) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (g : series j P)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral ((f * g : U.O) : series j P) := by
  rw [MulMemClass.coe_mul]
  exact isIntegral_mul hf hg

variable {E : Type u} [Field E] {red : U.O → E}
  (hred : ∀ c c' : U.O, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c : series j P) → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c' : series j P) →
      red (c + c') = red c + red c' ∧ red (c * c') = red c * red c' ∧
        (red c = 0 ↔ supNorm (c : series j P) < 1))
include hred

lemma reduction_zero : red 0 = 0 :=
  ((hred 0 0 (fun I => by simp) (fun I => by simp)).2.2).2 (by simp [supNorm_zero])

lemma reduction_sum_of_isIntegral {ι : Type*} (s : Finset ι) (f : ι → U.O) (hf : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f i : series j P)) :
    red (∑ i ∈ s, f i) = ∑ i ∈ s, red (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reduction_zero U hred]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f i : series j P) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (hred _ _ (hf a (Finset.mem_insert_self a s)) (isIntegral_sum U s f hs)).1, ih hs]

theorem lastCoeff_eq (φ₁ : residue U.K' →+* E)
    (hφ : ∀ a : (NormedField.valuation (K := U.K')).valuationSubring,
      φ₁ (IsLocalRing.residue _ a) = red (U.taylorExpansion a))
    (G : MvPolynomial (Fin U.M) U.O) (hG : ∀ α, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral ((G.coeff α : U.O) : series j P))
    (Gb : MvPolynomial (Fin U.M) E) (hGb : ∀ α, Gb.coeff α = red (G.coeff α)) :
    ‖MvPolynomial.eval₂ U.jO (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) G‖ < 1 ↔
      Gb ∈ U.I.map (MvPolynomial.map φ₁) := by
  classical
  set S := G.support
  obtain ⟨ι, _, e, hli, hspan⟩ := exists_basis U S
  have hc : ∀ β ∈ S, ∃ c : ι → U.K', (∀ i, ‖c i‖ ≤ 1) ∧
      ‖(variableMod U β : P) - ∑ i, (c i : P) * (variableMod U (e i) : P)‖ < 1 ∧
      MvPolynomial.monomial β 1 - ∑ i, MvPolynomial.monomial (e i) (restrictScalars (c i)) ∈ U.I := fun β hβ => congr_monomial U e β (hspan β hβ)
  choose! c hc1 hc2 hc3 using hc
  obtain ⟨r, hrdef⟩ : ∃ r : (Fin U.M →₀ ℕ) → U.AA,
      r = fun β => variableMod U β - ∑ i, fractionFieldAlgebra U (c β i) * variableMod U (e i) := ⟨_, rfl⟩
  have hr : ∀ β ∈ S, ‖(r β : P)‖ < 1 := by
    intro β hβ
    have e1 : ((r β : U.AA) : P) = (variableMod U β : P) - ∑ i, (c β i : P) * (variableMod U (e i) : P) := by
      rw [hrdef]
      change ((variableMod U β - ∑ i, fractionFieldAlgebra U (c β i) * variableMod U (e i) : U.AA) : P) = _
      rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [e1]
    exact hc2 β hβ
  obtain ⟨d, hddef⟩ : ∃ d : ι → U.O, d = fun i => ∑ β ∈ S, G.coeff β * U.taylorExpansion (c β i) := ⟨_, rfl⟩
  have htay : ∀ β ∈ S, ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (U.taylorExpansion (c β i) : series j P) := fun β hβ i => isIntegral_taylor U (hc1 β hβ i)
  have hdint : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (d i : series j P) := fun i => by
    rw [hddef]
    exact isIntegral_sum U _ _ fun β hβ => isIntegral_mul_of_isIntegral U (hG β) (htay β hβ i)
  have hxm : ∀ β, U.jA (variableMod U β) = U.jA (r β) + ∑ i, U.jO (U.taylorExpansion (c β i)) * U.jA (variableMod U (e i)) := by
    intro β
    rw [hrdef]
    dsimp only
    rw [_root_.map_sub, _root_.map_sum]
    have h1 : ∀ i, U.jA (fractionFieldAlgebra U (c β i) * variableMod U (e i)) = U.jO (U.taylorExpansion (c β i)) * U.jA (variableMod U (e i)) :=
      fun i => by rw [map_mul, algebraEmbedding_mem]
    simp only [h1]
    abel
  have hdec : MvPolynomial.eval₂ U.jO (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) G =
      ∑ i, U.jO (d i) * U.jA (variableMod U (e i)) + ∑ β ∈ S, U.jO (G.coeff β) * U.jA (r β) := by
    rw [show (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) = fun a => U.jA (variableInAlgebra U a) from rfl, eval_eq]
    have hs : ∑ β ∈ S, U.jO (G.coeff β) * U.jA (variableMod U β) = ∑ β ∈ S, (U.jO (G.coeff β) * U.jA (r β) +
        ∑ i, U.jO (G.coeff β) * (U.jO (U.taylorExpansion (c β i)) * U.jA (variableMod U (e i)))) :=
      Finset.sum_congr rfl fun β _ => by rw [hxm β, mul_add, Finset.mul_sum]
    rw [hs, Finset.sum_add_distrib, add_comm]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hddef, _root_.map_sum, map_mul, Finset.sum_mul, mul_assoc]
  have herr : ‖∑ β ∈ S, U.jO (G.coeff β) * U.jA (r β)‖ < 1 := by
    refine norm_sum_lt_of_forall_lt _ _ one_pos fun β hβ => ?_
    calc ‖U.jO (G.coeff β) * U.jA (r β)‖ ≤ ‖U.jO (G.coeff β)‖ * ‖U.jA (r β)‖ := norm_mul_le _ _
      _ ≤ 1 * ‖(r β : P)‖ := by
          refine mul_le_mul ?_ (norm_algebraEmbedding_le U _) (norm_nonneg _) zero_le_one
          rw [norm_integralEmbedding]
          exact supNorm_le_of_isIntegral (hG β)
      _ < 1 := by rw [one_mul]; exact hr β hβ
  have hleft : ‖MvPolynomial.eval₂ U.jO (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) G‖ < 1 ↔
      ∀ i, supNorm (d i : series j P) < 1 := by
    rw [hdec, ← degree_lt_iff U e hli d]
    constructor
    · intro h
      have e2 : ∑ i, U.jO (d i) * U.jA (variableMod U (e i)) =
          (∑ i, U.jO (d i) * U.jA (variableMod U (e i)) + ∑ β ∈ S, U.jO (G.coeff β) * U.jA (r β)) +
            -(∑ β ∈ S, U.jO (G.coeff β) * U.jA (r β)) := by ring
      rw [e2]
      exact norm_add_lt_one h (by rw [norm_neg]; exact herr)
    · intro h
      exact norm_add_lt_one h herr
  have hred0 := reduction_zero U hred
  have hGbs : Gb = ∑ β ∈ S, MvPolynomial.monomial β (red (G.coeff β)) := by
    ext γ
    rw [coeff_sum, hGb]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hγ
    · rfl
    · rw [notMem_support_iff.1 hγ, hred0]
  have hT : ∀ β ∈ S, MvPolynomial.monomial β 1 - ∑ i, MvPolynomial.monomial (e i) (red (U.taylorExpansion (c β i))) ∈
      U.I.map (MvPolynomial.map φ₁) := by
    intro β hβ
    have hm := Ideal.mem_map_of_mem (MvPolynomial.map φ₁) (hc3 β hβ)
    rw [_root_.map_sub, _root_.map_sum, map_monomial, map_one] at hm
    simp_rw [map_monomial] at hm
    convert hm using 4 with i
    rw [residue_of (hc1 β hβ i), hφ]
  have hrd : ∀ i, red (d i) = ∑ β ∈ S, red (G.coeff β) * red (U.taylorExpansion (c β i)) := by
    intro i
    rw [hddef, reduction_sum_of_isIntegral U hred _ _ fun β hβ => isIntegral_mul_of_isIntegral U (hG β) (htay β hβ i)]
    exact Finset.sum_congr rfl fun β hβ => (hred _ _ (hG β) (htay β hβ i)).2.1
  have hid : Gb - ∑ i, MvPolynomial.monomial (e i) (red (d i)) = ∑ β ∈ S, C (red (G.coeff β)) *
      (MvPolynomial.monomial β 1 - ∑ i, MvPolynomial.monomial (e i) (red (U.taylorExpansion (c β i)))) := by
    simp only [mul_sub, Finset.mul_sum, C_mul_monomial, mul_one, Finset.sum_sub_distrib]
    rw [hGbs, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrd, _root_.map_sum]
  have hmem : Gb - ∑ i, MvPolynomial.monomial (e i) (red (d i)) ∈ U.I.map (MvPolynomial.map φ₁) := by
    rw [hid]
    exact Ideal.sum_mem _ fun β hβ => Ideal.mul_mem_left _ _ (hT β hβ)
  rw [hleft]
  constructor
  · intro h
    have h0 : ∀ i, red (d i) = 0 := fun i => ((hred _ _ (hdint i) (hdint i)).2.2).2 (h i)
    have hm := hmem
    simp only [h0, MvPolynomial.monomial_zero, Finset.sum_const_zero, sub_zero] at hm
    exact hm
  · intro h i
    have hs : ∑ i, MvPolynomial.monomial (e i) (red (d i)) ∈ U.I.map (MvPolynomial.map φ₁) := by
      have hm := Ideal.sub_mem _ h hmem
      rwa [sub_sub_cancel] at hm
    have hb := linearIndependent_basis (I := U.I) (φ := φ₁) e hli _ hs
    exact ((hred _ _ (hdint i) (hdint i)).2.2).1 (congrFun hb i)

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
