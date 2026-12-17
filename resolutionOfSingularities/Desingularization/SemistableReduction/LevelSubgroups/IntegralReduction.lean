import Desingularization.SemistableReduction.LevelSubgroups.CoordinateMonomialExpansion
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

lemma isInt_sum {ι : Type*} (s : Finset ι) (f : ι → U.O) (hf : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((∑ i ∈ s, f i : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have : ((∑ i ∈ s, f i : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∈ integralSubring j P := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Subring.sum_mem _ fun i hi => hf i hi
  exact this

lemma isInt_mul {f g : U.O} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((f * g : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [MulMemClass.coe_mul]
  exact isIntegral_mul hf hg

variable {E : Type u} [Field E] {red : U.O → E}
  (hred : ∀ c c' : U.O, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) →
      red (c + c') = red c + red c' ∧ red (c * c') = red c * red c' ∧
        (red c = 0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1))
include hred

lemma red_zero : red 0 = 0 :=
  ((hred 0 0 (fun I => by simp) (fun I => by simp)).2.2).2 (by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero])

lemma red_sum_of_isInt {ι : Type*} (s : Finset ι) (f : ι → U.O) (hf : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    red (∑ i ∈ s, f i) = ∑ i ∈ s, red (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [red_zero U hred]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (hred _ _ (hf a (Finset.mem_insert_self a s)) (isInt_sum U s f hs)).1, ih hs]

theorem norm_eval₂_lt_one_iff_mem_map (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E)
    (hφ : ∀ a : (NormedField.valuation (K := U.K')).valuationSubring,
      φ₁ (IsLocalRing.residue _ a) = red (U.taylor a))
    (G : MvPolynomial (Fin U.M) U.O) (hG : ∀ α, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((G.coeff α : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (Gb : MvPolynomial (Fin U.M) E) (hGb : ∀ α, Gb.coeff α = red (G.coeff α)) :
    ‖MvPolynomial.eval₂ U.jO (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) G‖ < 1 ↔
      Gb ∈ U.I.map (MvPolynomial.map φ₁) := by
  classical
  set S := G.support
  obtain ⟨ι, _, e, hli, hspan⟩ := exists_linearIndependent_monomialClass_span U S
  have hc : ∀ β ∈ S, ∃ c : ι → U.K', (∀ i, ‖c i‖ ≤ 1) ∧
      ‖(coordMonomialAffine U β : P) - ∑ i, (c i : P) * (coordMonomialAffine U (e i) : P)‖ < 1 ∧
      MvPolynomial.monomial β 1 - ∑ i, MvPolynomial.monomial (e i) (residue (c i)) ∈ U.I := fun β hβ => exists_coeff_approx_of_monomialClass_mem_span U e β (hspan β hβ)
  choose! c hc1 hc2 hc3 using hc
  obtain ⟨r, hrdef⟩ : ∃ r : (Fin U.M →₀ ℕ) → U.AA,
      r = fun β => coordMonomialAffine U β - ∑ i, baseToAffine U (c β i) * coordMonomialAffine U (e i) := ⟨_, rfl⟩
  have hr : ∀ β ∈ S, ‖(r β : P)‖ < 1 := by
    intro β hβ
    have e1 : ((r β : U.AA) : P) = (coordMonomialAffine U β : P) - ∑ i, (c β i : P) * (coordMonomialAffine U (e i) : P) := by
      rw [hrdef]
      change ((coordMonomialAffine U β - ∑ i, baseToAffine U (c β i) * coordMonomialAffine U (e i) : U.AA) : P) = _
      rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [e1]
    exact hc2 β hβ
  obtain ⟨d, hddef⟩ : ∃ d : ι → U.O, d = fun i => ∑ β ∈ S, G.coeff β * U.taylor (c β i) := ⟨_, rfl⟩
  have htay : ∀ β ∈ S, ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (U.taylor (c β i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun β hβ i => isIntegral_taylor U (hc1 β hβ i)
  have hdint : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (d i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun i => by
    rw [hddef]
    exact isInt_sum U _ _ fun β hβ => isInt_mul U (hG β) (htay β hβ i)
  have hxm : ∀ β, U.jA (coordMonomialAffine U β) = U.jA (r β) + ∑ i, U.jO (U.taylor (c β i)) * U.jA (coordMonomialAffine U (e i)) := by
    intro β
    rw [hrdef]
    dsimp only
    rw [map_sub, map_sum]
    have : ∀ i, U.jA (baseToAffine U (c β i) * coordMonomialAffine U (e i)) = U.jO (U.taylor (c β i)) * U.jA (coordMonomialAffine U (e i)) :=
      fun i => by rw [map_mul, affinoidEmbedding_baseToAffine]
    simp only [this]
    abel
  have hdec : MvPolynomial.eval₂ U.jO (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) G =
      ∑ i, U.jO (d i) * U.jA (coordMonomialAffine U (e i)) + ∑ β ∈ S, U.jO (G.coeff β) * U.jA (r β) := by
    rw [show (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) = fun a => U.jA (coordAffine U a) from rfl, eval₂_eq_sum_coordMonomialAffine]
    have hs : ∑ β ∈ S, U.jO (G.coeff β) * U.jA (coordMonomialAffine U β) = ∑ β ∈ S, (U.jO (G.coeff β) * U.jA (r β) +
        ∑ i, U.jO (G.coeff β) * (U.jO (U.taylor (c β i)) * U.jA (coordMonomialAffine U (e i)))) :=
      Finset.sum_congr rfl fun β _ => by rw [hxm β, mul_add, Finset.mul_sum]
    rw [hs, Finset.sum_add_distrib, add_comm]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hddef, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  have herr : ‖∑ β ∈ S, U.jO (G.coeff β) * U.jA (r β)‖ < 1 := by
    refine norm_sum_lt_of_forall_lt _ _ one_pos fun β hβ => ?_
    calc ‖U.jO (G.coeff β) * U.jA (r β)‖ ≤ ‖U.jO (G.coeff β)‖ * ‖U.jA (r β)‖ := norm_mul_le _ _
      _ ≤ 1 * ‖(r β : P)‖ := by
          refine mul_le_mul ?_ (norm_affinoidEmbedding_le U _) (norm_nonneg _) zero_le_one
          rw [norm_seriesEmbedding]
          exact supNorm_le_one_of_isIntegral (hG β)
      _ < 1 := by rw [one_mul]; exact hr β hβ
  have hleft : ‖MvPolynomial.eval₂ U.jO (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) G‖ < 1 ↔
      ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (d i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1 := by
    rw [hdec, ← norm_sum_lt_one_iff U e hli d]
    constructor
    · intro h
      have e2 : ∑ i, U.jO (d i) * U.jA (coordMonomialAffine U (e i)) =
          (∑ i, U.jO (d i) * U.jA (coordMonomialAffine U (e i)) + ∑ β ∈ S, U.jO (G.coeff β) * U.jA (r β)) +
            -(∑ β ∈ S, U.jO (G.coeff β) * U.jA (r β)) := by ring
      rw [e2]
      exact norm_add_lt_one h (by rw [norm_neg]; exact herr)
    · intro h
      exact norm_add_lt_one h herr
  have hred0 := red_zero U hred
  have hGbs : Gb = ∑ β ∈ S, MvPolynomial.monomial β (red (G.coeff β)) := by
    ext γ
    rw [coeff_sum, hGb]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hγ
    · rfl
    · rw [notMem_support_iff.1 hγ, hred0]
  have hT : ∀ β ∈ S, MvPolynomial.monomial β 1 - ∑ i, MvPolynomial.monomial (e i) (red (U.taylor (c β i))) ∈
      U.I.map (MvPolynomial.map φ₁) := by
    intro β hβ
    have := Ideal.mem_map_of_mem (MvPolynomial.map φ₁) (hc3 β hβ)
    rw [map_sub, map_sum, map_monomial, map_one] at this
    simp_rw [map_monomial] at this
    convert this using 4 with i
    rw [residue_eq_isLocalRing_residue (hc1 β hβ i), hφ]
  have hrd : ∀ i, red (d i) = ∑ β ∈ S, red (G.coeff β) * red (U.taylor (c β i)) := by
    intro i
    rw [hddef, red_sum_of_isInt U hred _ _ fun β hβ => isInt_mul U (hG β) (htay β hβ i)]
    exact Finset.sum_congr rfl fun β hβ => (hred _ _ (hG β) (htay β hβ i)).2.1
  have hid : Gb - ∑ i, MvPolynomial.monomial (e i) (red (d i)) = ∑ β ∈ S, C (red (G.coeff β)) *
      (MvPolynomial.monomial β 1 - ∑ i, MvPolynomial.monomial (e i) (red (U.taylor (c β i)))) := by
    simp only [mul_sub, Finset.mul_sum, C_mul_monomial, mul_one, Finset.sum_sub_distrib]
    rw [hGbs, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrd, map_sum]
  have hmem : Gb - ∑ i, MvPolynomial.monomial (e i) (red (d i)) ∈ U.I.map (MvPolynomial.map φ₁) := by
    rw [hid]
    exact Ideal.sum_mem _ fun β hβ => Ideal.mul_mem_left _ _ (hT β hβ)
  rw [hleft]
  constructor
  · intro h
    have h0 : ∀ i, red (d i) = 0 := fun i => ((hred _ _ (hdint i) (hdint i)).2.2).2 (h i)
    have := hmem
    simp only [h0, MvPolynomial.monomial_zero, Finset.sum_const_zero, sub_zero] at this
    exact this
  · intro h i
    have hs : ∑ i, MvPolynomial.monomial (e i) (red (d i)) ∈ U.I.map (MvPolynomial.map φ₁) := by
      have := Ideal.sub_mem _ h hmem
      rwa [sub_sub_cancel] at this
    have := eq_zero_of_sum_monomial_mem_map (I := U.I) (φ := φ₁) e hli _ hs
    exact ((hred _ _ (hdint i) (hdint i)).2.2).1 (congrFun this i)

end

end Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
