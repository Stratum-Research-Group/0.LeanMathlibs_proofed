import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PairedPolydiscPoints
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.BoundaryMonomialNorm
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.NormPositivity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormTiltBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormTiltBoundSupplement
section
open NNReal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.exists_localSeminorm_eq_tiltPoint (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O)
    (hτ : D.IsChartTiltOf V τP τ) :
    ∃ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb, (∀ f, w.v f = τP.seminorm f) ∧ (D.Rb : Subalgebra kb Kb) ≤ w.R ∧ ∀ f ∈ D.Rb, w.v f ≤ 1 := by
  obtain ⟨w, hwR, hwv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.exists_liesOver_of_isLinearOverBase V τP (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.isLinearOverBase_of_isChartTiltOf V D τP τ hτ)
  refine ⟨w, hwv, fun x hx => hwR ▸ hτ.1 ⟨x, hx⟩, fun f hf => ?_⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨f, hf⟩)
  rw [hwv, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_eq_v_of_isChartTiltOf V D τP τ hτ ⟨f, hf⟩ s hs]
  exact_mod_cast V.le_one _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.tiltPoint_seminorm_nonneg (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (f : Kb) : 0 ≤ τP.seminorm f := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm; split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.tiltSeminorm_le_pow_of_mem_idealIntegralClosure (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O)
    (hτ : D.IsChartTiltOf V τP τ) (Tb : Finset Kb) (hTb : ∀ f ∈ Tb, f ∈ D.Rb) (d : ℕ) (c : Kb) (hc : c ∈ D.Rb)
    (hci : c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ d : Submodule D.Rb Kb) : Set Kb)) :
    τP.seminorm c ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb ^ d := by
  obtain ⟨w, hwv, hR, hle1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.exists_localSeminorm_eq_tiltPoint V D τP τ hτ
  have ht0 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg Tb _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.tiltPoint_seminorm_nonneg V τP)
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.le_pow_of_mem_span_pow hR hle1 (I := (Tb : Set Kb)) (fun f hf => hR (hTb f hf)) ht0
    (fun g hg => by rw [hwv]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem Tb (fun f => τP.seminorm f) hg) d
  rw [← hwv]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.le_of_mem_idealIntegralClosure hR hle1 (fun x hx => (hb x hx).1) (hR hc) hci (pow_nonneg ht0 d) (fun g hg => (hb g hg).2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.tiltUniformizer_pow_le_maxSeminorm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (Tb : Finset Kb) (hTb : ∀ f ∈ Tb, f ∈ D.Rb)
    (m : ℕ) (c : Tb → Kb) (hc : ((D.πRb : Kb)) ^ m = ∑ f : Tb, c f * f) (hcR : ∀ f, c f ∈ D.Rb)
    (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O) (hτ : D.IsChartTiltOf V τP τ) :
    (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) : ℝ) ^ m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb := by
  obtain ⟨w, hwv, hR, hle1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.exists_localSeminorm_eq_tiltPoint V D τP τ hτ
  have ht0 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg Tb _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.tiltPoint_seminorm_nonneg V τP)
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.le_pow_of_mem_span_pow hR hle1 (I := (Tb : Set Kb)) (fun f hf => hR (hTb f hf)) ht0
    (fun g hg => by rw [hwv]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem Tb (fun f => τP.seminorm f) hg) 1
  have hmem : ((D.πRb : Kb)) ^ m ∈ (Submodule.span D.Rb (Tb : Set Kb) ^ 1 : Submodule D.Rb Kb) := by
    rw [pow_one, hc]
    refine Submodule.sum_mem _ fun f _ => ?_
    have h := Submodule.smul_mem (Submodule.span D.Rb (Tb : Set Kb)) (⟨c f, hcR f⟩ : D.Rb)
      (Submodule.subset_span (show (f : Kb) ∈ (Tb : Set Kb) from f.2))
    rwa [Subalgebra.smul_def] at h
  have h2 := (hb _ hmem).2
  rw [pow_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.toFun_pow (hR (D.πRb).2), hwv, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_tiltUniformizer_eq_v_tiltUniformizer V D τP τ hτ] at h2
  exact h2
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.memTiltPolydisc_of_tiltChartDist_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (σ τ' : S →+* O)
    (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C σ) (r₀ : ℕ) (γ : Fin n → ℕ) (I : Finset (Fin n)) (hr : 2 * I.card + 1 ≤ r₀)
    (hα : ∀ i, C.α i = r₀ * γ i) (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V σ τ') (hdB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C σ τ' ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C σ)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemTiltPolydisc (V := V) C σ τ' (fun i => if i ∈ I then (V.v (σ (∏ l, C.coord l ^ γ l)) : ℝ) else 1) ∧
    ∀ i, 0 < (fun i => if i ∈ I then (V.v (σ (∏ l, C.coord l ^ γ l)) : ℝ) else 1) i ∧
      (fun i => if i ∈ I then (V.v (σ (∏ l, C.coord l ^ γ l)) : ℝ) else 1) i ≤ 1 := by
  set g := V.v (σ (∏ l, C.coord l ^ γ l)) with hg
  have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C σ = (σ (∏ l, C.coord l ^ γ l)) ^ r₀ := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow, hα, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  have hvx : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C σ) = g ^ r₀ := by rw [hx, map_pow]
  have hx0 : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C σ) ≠ 0 := fun h0 => ht.1 (V.eq_zero _ h0)
  have hx1 : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C σ) < 1 := ht.2
  have hr1 : 1 ≤ r₀ := by omega
  have hg0 : 0 < g := pos_iff_ne_zero.2 fun h => hx0 (by rw [hvx, h, zero_pow (by omega)])
  have hg1 : g < 1 := by
    by_contra h; push Not at h
    have : 1 ≤ g ^ r₀ := one_le_pow₀ h
    rw [← hvx] at this; exact absurd hx1 (not_lt.2 this)
  have hlt : ∀ i, (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C σ) : ℝ) < (fun i => if i ∈ I then (g : ℝ) else 1) i := by
    intro i
    by_cases hi : i ∈ I
    · simp only [hi, if_true]
      have hc : 1 ≤ I.card := Finset.card_pos.2 ⟨i, hi⟩
      rw [hvx]
      exact_mod_cast pow_lt_self_of_lt_one₀ hg0 hg1 (by omega)
    · simp only [hi, if_false]; exact_mod_cast hx1
  refine ⟨⟨hSC, fun i => ?_⟩, fun i => ?_⟩
  · have hν : 0 < V.v (σ (C.logCoordOrOne i)) := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
      split_ifs with hi
      · refine pos_iff_ne_zero.2 fun h0 => ht.1 ?_
        have h0' := V.eq_zero _ h0
        unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0']; exact zero_pow (by have := C.α_pos i hi; omega))
      · rw [map_one, map_one]; exact one_pos
    have hle : V.v (τ' (C.coord i) - σ (C.coord i)) / V.v (σ (C.logCoordOrOne i)) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C σ) :=
      le_trans (Finset.le_sup (f := fun i => V.v (τ' (C.coord i) - σ (C.coord i)) / V.v (σ (C.logCoordOrOne i))) (Finset.mem_univ i)) hdB
    rw [div_le_iff₀ hν] at hle
    have hle' : (V.v (τ' (C.coord i) - σ (C.coord i)) : ℝ) ≤ (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C σ) : ℝ) * V.v (σ (C.logCoordOrOne i)) := by exact_mod_cast hle
    calc (V.v (τ' (C.coord i) - σ (C.coord i)) : ℝ) ≤ (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C σ) : ℝ) * V.v (σ (C.logCoordOrOne i)) := hle'
      _ < _ := mul_lt_mul_of_pos_right (hlt i) (by exact_mod_cast hν)
  · by_cases hi : i ∈ I
    · simp only [hi, if_true]; exact ⟨by exact_mod_cast hg0, by exact_mod_cast hg1.le⟩
    · simp only [hi, if_false]; exact ⟨one_pos, le_rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair.untiltNorm_constCoeff_eq_prod_roots (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (D0 : ℕ) (hD0 : 1 ≤ D0)
    (b lam : Fin D0 → WittVector p O)
    (hpoly : (Polynomial.X ^ D0 + ∑ i : Fin D0, Polynomial.C (Ideal.Quotient.mk (Ideal.span {ξ}) (b i)) *
        Polynomial.X ^ (D0 - 1 - (i : ℕ)) : Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ)) =
      ∏ k : Fin D0, (Polynomial.X - Polynomial.C (Ideal.Quotient.mk (Ideal.span {ξ}) (lam k)))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (b ⟨D0 - 1, by omega⟩) = ∏ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (lam k) := by
  have he := congrArg (Polynomial.eval 0) hpoly
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, zero_sub] at he
  rw [zero_pow (by omega), zero_add, Finset.sum_eq_single (⟨D0 - 1, by omega⟩ : Fin D0)] at he
  · rw [Nat.sub_self, pow_zero, mul_one] at he
    have he' : Ideal.Quotient.mk (Ideal.span {ξ}) (b ⟨D0 - 1, by omega⟩) =
        Ideal.Quotient.mk (Ideal.span {ξ}) (∏ k, -lam k) := by
      rw [he, map_prod]; simp only [map_neg]
    rw [Ideal.Quotient.eq] at he'
    rw [(hN ξ hξ).2.2.2.2.2.2.1 _ _ he', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.untiltNorm_prod V hN hξ]
    exact Finset.prod_congr rfl fun k _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_neg V hN hξ _
  · intro i _ hi
    have : D0 - 1 - (i : ℕ) ≠ 0 := by
      intro h0; apply hi; ext; simp only; have := i.2; omega
    rw [zero_pow this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormTiltBoundSupplement
