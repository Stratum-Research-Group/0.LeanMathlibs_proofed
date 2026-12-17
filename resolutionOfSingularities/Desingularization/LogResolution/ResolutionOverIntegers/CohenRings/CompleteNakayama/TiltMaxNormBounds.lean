import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltReesPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UniformizerFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartFormOfSamePoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UniformizerSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormTiltBound
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.exists_localSeminorm_of_isChartForm (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (τP : TiltPoint V kb Kb) (τ : D.S →+* O)
    (hτ : D.IsChartForm V τP τ) :
    ∃ w : LocalSeminorm kb Kb, (∀ f, w.v f = τP.seminorm f) ∧ (D.Rb : Subalgebra kb Kb) ≤ w.R ∧ ∀ f ∈ D.Rb, w.v f ≤ 1 := by
  obtain ⟨w, hwR, hwv⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_liesOver_of_seminorm_le_one V τP
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_algebraMap_le_one_of_isChartForm V D τP τ hτ)
  refine ⟨w, hwv, fun x hx => hwR ▸ hτ.1 ⟨x, hx⟩, fun f hf => ?_⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨f, hf⟩)
  rw [hwv, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm V D τP τ hτ ⟨f, hf⟩ s hs]
  exact_mod_cast V.le_one _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.seminorm_nonneg (V : PerfectCompleteValuation p O) (τP : TiltPoint V kb Kb) (f : Kb) : 0 ≤ τP.seminorm f := by
  unfold TiltPoint.seminorm; split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.seminorm_le_tiltMaxNorm_pow_of_mem_idealIntegralClosure (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (τP : TiltPoint V kb Kb) (τ : D.S →+* O)
    (hτ : D.IsChartForm V τP τ) (Tb : Finset Kb) (hTb : ∀ f ∈ Tb, f ∈ D.Rb) (d : ℕ) (c : Kb) (hc : c ∈ D.Rb)
    (hci : c ∈ idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ d : Submodule D.Rb Kb) : Set Kb)) :
    τP.seminorm c ≤ tiltMaxNorm τP Tb ^ d := by
  obtain ⟨w, hwv, hR, hle1⟩ := exists_localSeminorm_of_isChartForm V D τP τ hτ
  have ht0 : 0 ≤ tiltMaxNorm τP Tb := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg Tb _ (seminorm_nonneg V τP)
  have hb := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.le_pow_of_mem_span_pow hR hle1 (I := (Tb : Set Kb)) (fun f hf => hR (hTb f hf)) ht0
    (fun g hg => by rw [hwv]; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem Tb (fun f => τP.seminorm f) hg) d
  rw [← hwv]
  exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.le_of_mem_idealIntegralClosure hR hle1 (fun x hx => (hb x hx).1) (hR hc) hci (pow_nonneg ht0 d)
    (fun g hg => (hb g hg).2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.boundaryMonomialAt_pow_le_tiltMaxNorm (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (Tb : Finset Kb)
    (hTb : ∀ f ∈ Tb, f ∈ D.Rb)
    (m : ℕ) (c : Tb → Kb) (hc : ((D.πRb : Kb)) ^ m = ∑ f : Tb, c f * f) (hcR : ∀ f, c f ∈ D.Rb)
    (τP : TiltPoint V kb Kb) (τ : D.S →+* O) (hτ : D.IsChartForm V τP τ) :
    (V.v (boundaryMonomialAt D.C τ) : ℝ) ^ m ≤ tiltMaxNorm τP Tb := by
  obtain ⟨w, hwv, hR, hle1⟩ := exists_localSeminorm_of_isChartForm V D τP τ hτ
  have ht0 : 0 ≤ tiltMaxNorm τP Tb := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg Tb _ (seminorm_nonneg V τP)
  have hb := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.le_pow_of_mem_span_pow hR hle1 (I := (Tb : Set Kb)) (fun f hf => hR (hTb f hf)) ht0
    (fun g hg => by rw [hwv]; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem Tb (fun f => τP.seminorm f) hg) 1
  have hmem : ((D.πRb : Kb)) ^ m ∈ (Submodule.span D.Rb (Tb : Set Kb) ^ 1 : Submodule D.Rb Kb) := by
    rw [pow_one, hc]
    refine Submodule.sum_mem _ fun f _ => ?_
    have h := Submodule.smul_mem (Submodule.span D.Rb (Tb : Set Kb)) (⟨c f, hcR f⟩ : D.Rb)
      (Submodule.subset_span (show (f : Kb) ∈ (Tb : Set Kb) from f.2))
    rwa [Subalgebra.smul_def] at h
  have h2 := (hb _ hmem).2
  rw [pow_one, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.toFun_pow (hR (D.πRb).2), hwv, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltUniformizer_of_isChartForm V D τP τ hτ] at h2
  exact h2
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.inOpenPolydiscTilt_of_tiltDist_le (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (σ τ' : S →+* O)
    (ht : IsTiltPoint V C σ) (r₀ : ℕ) (γ : Fin n → ℕ) (I : Finset (Fin n)) (hr : 2 * I.card + 1 ≤ r₀)
    (hα : ∀ i, C.α i = r₀ * γ i) (hTiltUniformlyNear : TiltUniformlyNear V σ τ') (hdB : tiltDist V C σ τ' ≤ V.v (boundaryMonomialAt C σ)) :
    InOpenPolydiscTilt (V := V) C σ τ' (fun i => if i ∈ I then (V.v (σ (∏ l, C.coord l ^ γ l)) : ℝ) else 1) ∧
    ∀ i, 0 < (fun i => if i ∈ I then (V.v (σ (∏ l, C.coord l ^ γ l)) : ℝ) else 1) i ∧
      (fun i => if i ∈ I then (V.v (σ (∏ l, C.coord l ^ γ l)) : ℝ) else 1) i ≤ 1 := by
  set g := V.v (σ (∏ l, C.coord l ^ γ l)) with hg
  have hx : boundaryMonomialAt C σ = (σ (∏ l, C.coord l ^ γ l)) ^ r₀ := by
    simp only [boundaryMonomialAt, map_prod, map_pow, hα, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  have hvx : V.v (boundaryMonomialAt C σ) = g ^ r₀ := by rw [hx, map_pow]
  have hx0 : V.v (boundaryMonomialAt C σ) ≠ 0 := fun h0 => ht.1 (V.eq_zero _ h0)
  have hx1 : V.v (boundaryMonomialAt C σ) < 1 := ht.2
  have hr1 : 1 ≤ r₀ := by omega
  have hg0 : 0 < g := pos_iff_ne_zero.2 fun h => hx0 (by rw [hvx, h, zero_pow (by omega)])
  have hg1 : g < 1 := by
    by_contra h; push Not at h
    have : 1 ≤ g ^ r₀ := one_le_pow₀ h
    rw [← hvx] at this; exact absurd hx1 (not_lt.2 this)
  have hlt : ∀ i, (V.v (boundaryMonomialAt C σ) : ℝ) < (fun i => if i ∈ I then (g : ℝ) else 1) i := by
    intro i
    by_cases hi : i ∈ I
    · simp only [hi, if_true]
      have hc : 1 ≤ I.card := Finset.card_pos.2 ⟨i, hi⟩
      rw [hvx]
      exact_mod_cast pow_lt_self_of_lt_one₀ hg0 hg1 (by omega)
    · simp only [hi, if_false]; exact_mod_cast hx1
  refine ⟨⟨hTiltUniformlyNear, fun i => ?_⟩, fun i => ?_⟩
  · have hν : 0 < V.v (σ (C.logFactor i)) := by
      unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
      split_ifs with hi
      · refine pos_iff_ne_zero.2 fun h0 => ht.1 ?_
        have h0' := V.eq_zero _ h0
        unfold boundaryMonomialAt
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0']; exact zero_pow (by have := C.α_pos i hi; omega))
      · rw [map_one, map_one]; exact one_pos
    have hle : V.v (τ' (C.coord i) - σ (C.coord i)) / V.v (σ (C.logFactor i)) ≤ V.v (boundaryMonomialAt C σ) :=
      le_trans (Finset.le_sup (f := fun i => V.v (τ' (C.coord i) - σ (C.coord i)) / V.v (σ (C.logFactor i))) (Finset.mem_univ i)) hdB
    rw [div_le_iff₀ hν] at hle
    have hle' : (V.v (τ' (C.coord i) - σ (C.coord i)) : ℝ) ≤ (V.v (boundaryMonomialAt C σ) : ℝ) * V.v (σ (C.logFactor i)) := by exact_mod_cast hle
    calc (V.v (τ' (C.coord i) - σ (C.coord i)) : ℝ) ≤ (V.v (boundaryMonomialAt C σ) : ℝ) * V.v (σ (C.logFactor i)) := hle'
      _ < _ := mul_lt_mul_of_pos_right (hlt i) (by exact_mod_cast hν)
  · by_cases hi : i ∈ I
    · simp only [hi, if_true]; exact ⟨by exact_mod_cast hg0, by exact_mod_cast hg1.le⟩
    · simp only [hi, if_false]; exact ⟨one_pos, le_rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt.untiltNorm_constCoeff_eq_prod_untiltNorm_roots (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (D0 : ℕ) (hD0 : 1 ≤ D0)
    (b lam : Fin D0 → WittVector p O)
    (hpoly : (Polynomial.X ^ D0 + ∑ i : Fin D0, Polynomial.C (Ideal.Quotient.mk (Ideal.span {ξ}) (b i)) *
        Polynomial.X ^ (D0 - 1 - (i : ℕ)) : Polynomial (UntiltRing V ξ)) =
      ∏ k : Fin D0, (Polynomial.X - Polynomial.C (Ideal.Quotient.mk (Ideal.span {ξ}) (lam k)))) :
    untiltNorm V ξ (b ⟨D0 - 1, by omega⟩) = ∏ k, untiltNorm V ξ (lam k) := by
  have he := congrArg (Polynomial.eval 0) hpoly
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, zero_sub] at he
  rw [zero_pow (by omega), zero_add, Finset.sum_eq_single (⟨D0 - 1, by omega⟩ : Fin D0)] at he
  · rw [Nat.sub_self, pow_zero, mul_one] at he
    have he' : Ideal.Quotient.mk (Ideal.span {ξ}) (b ⟨D0 - 1, by omega⟩) =
        Ideal.Quotient.mk (Ideal.span {ξ}) (∏ k, -lam k) := by
      rw [he, map_prod]; simp only [map_neg]
    rw [Ideal.Quotient.eq] at he'
    rw [(hN ξ hξ).2.2.2.2.2.2.1 _ _ he', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart.untiltNorm_prod V hN hξ]
    exact Finset.prod_congr rfl fun k _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.untiltNorm_neg V hN hξ _
  · intro i _ hi
    have : D0 - 1 - (i : ℕ) ≠ 0 := by
      intro h0; apply hi; ext; simp only; have := i.2; omega
    rw [zero_pow this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt
