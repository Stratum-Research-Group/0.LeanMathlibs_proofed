import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.InitialFrames.ReductionRingHom
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem isInt_substTaylor_of_norm_le_one (Z : Y.FullHull) (x : L.KK) (hx : ‖(x : E.Q)‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (substTaylor Z x) :=
  fun I => (norm_coeff_substTaylor_le Z x I).trans hx

theorem isAlgebraic_reduction_substTaylor_of_isAlgebraic_residue (Z : Y.FullHull) {s : ℕ} (y : Fin s → E.Q) (hyW : ∀ l, MemPointSpan L Y.S.M (y l))
    (hy : ∀ l, ‖y l‖ ≤ 1)
    (hAI : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (fun l => reduction (substTaylor Z ⟨y l, mem_completedField_of_memPointSpan Y (hyW l)⟩)))
    (v : L.KK) (hv1 : ‖(v : E.Q)‖ ≤ 1)
    (halg : IsAlgebraic (Algebra.adjoin (residueBaseField L) (Set.range fun l => residue (y l))) (residue (v : E.Q))) :
    IsAlgebraic (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range fun l => reduction (substTaylor Z ⟨y l, mem_completedField_of_memPointSpan Y (hyW l)⟩)))
      (reduction (substTaylor Z v)) := by
  classical
  set T : Fin s → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q := fun l => substTaylor Z ⟨y l, mem_completedField_of_memPointSpan Y (hyW l)⟩ with hTdef
  set ρ : Fin s → MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := fun l => reduction (T l) with hρdef
  obtain ⟨Pl, hP0, hPv⟩ := halg
  have hcoef : ∀ i, ∃ Qi : MvPolynomial (Fin s) (residueBaseField L),
      MvPolynomial.aeval (fun l => residue (y l)) Qi = (Pl.coeff i : Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := by
    intro i
    have h2 : (Pl.coeff i : Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) ∈ (MvPolynomial.aeval (R := residueBaseField L) (fun l => residue (y l))).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (Pl.coeff i).2
    obtain ⟨Qi, hQi⟩ := (AlgHom.mem_range _).1 h2
    exact ⟨Qi, hQi⟩
  choose Qs hQs using hcoef
  have hlift : ∀ i d, ∃ c : E.Q, c ∈ L.K' ∧ ‖c‖ ≤ 1 ∧ residue c = (((Qs i).coeff d : ↥(residueBaseField L)) : Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := by
    intro i d
    obtain ⟨c, hc1, hc2⟩ := (mem_residueSubfield_iff L.K'.subtype _).1 ((Qs i).coeff d).2
    exact ⟨c, c.2, hc1, hc2⟩
  choose c hcK hc1 hcr using hlift
  let G : ℕ → MvPolynomial (Fin s) E.Q := fun i =>
    ∑ d ∈ (Qs i).support, MvPolynomial.monomial d (c i d)
  have hGc : ∀ i d, (G i).coeff d = if d ∈ (Qs i).support then c i d else 0 := by
    intro i d
    simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    split_ifs with hd
    · rw [Finset.sum_eq_single d (fun b _ hb => if_neg hb) (fun h => absurd hd h), if_pos rfl]
    · exact Finset.sum_eq_zero fun b hb => if_neg (fun (h : b = d) => hd (h ▸ hb))
  have hGK : ∀ i d, (G i).coeff d ∈ L.K' := fun i d => by
    rw [hGc]; split_ifs
    · exact hcK i d
    · exact L.K'.zero_mem
  have hG1 : ∀ i d, ‖(G i).coeff d‖ ≤ 1 := fun i d => by
    rw [hGc]; split_ifs
    · exact hc1 i d
    · simp
  have hGr : ∀ i d, (((Qs i).coeff d : residueBaseField L) : Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) = residue ((G i).coeff d) := fun i d => by
    rw [hGc]; split_ifs with hd
    · rw [hcr]
    · rw [MvPolynomial.notMem_support_iff] at hd; rw [hd, residue_zero]; rfl
  have hw : ∀ i, MemPointSpan L Y.S.M (MvPolynomial.eval y (G i)) := fun i => MemPointSpan.eval hyW (G i) (hGK i)
  have hwK : ∀ i, MvPolynomial.eval y (G i) ∈ L.KK := fun i => mem_completedField_of_memPointSpan Y (hw i)
  have hwr : ∀ i, ‖MvPolynomial.eval y (G i)‖ ≤ 1 ∧
      residue (MvPolynomial.eval y (G i)) = (Pl.coeff i : Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := by
    intro i
    have := ResidueOfEvaluation.residue_eval_eq_aeval_residue y hy (G i) (hG1 i) (Qs i) (fun d => hGr i d)
    exact ⟨this.1, this.2.trans (hQs i)⟩
  set N := Pl.natDegree
  let Ev : L.KK := ∑ i ∈ Finset.range (N + 1), (⟨MvPolynomial.eval y (G i), hwK i⟩ : L.KK) * v ^ i
  have hterm : ∀ i, ‖MvPolynomial.eval y (G i) * (v : E.Q) ^ i‖ ≤ 1 := fun i => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hwr i).1 (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hv1)
  have hEvc : (Ev : E.Q) = ∑ i ∈ Finset.range (N + 1), MvPolynomial.eval y (G i) * (v : E.Q) ^ i := by
    simp [Ev]
  have hEv1 : ‖(Ev : E.Q)‖ ≤ 1 := by
    rw [hEvc]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => hterm i
  have hEvr : residue (Ev : E.Q) = 0 := by
    rw [hEvc, residue_sum_of_norm_le_one _ _ fun i _ => hterm i, ← hPv, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [residue_mul (hwr i).1 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv1),
      residue_pow hv1, (hwr i).2, Algebra.smul_def]
    rfl
  have hEvs : ‖(Ev : E.Q)‖ < 1 := (residue_eq_zero_iff_norm_lt_one hEv1).1 hEvr
  have hred0 : reduction (substTaylor Z Ev) = 0 :=
    (reduction_eq_zero_iff (isInt_substTaylor_of_norm_le_one Z Ev hEv1)).2 fun I => (norm_coeff_substTaylor_le Z Ev I).trans_lt hEvs
  have hTint : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (T l) := fun l => isInt_substTaylor_of_norm_le_one Z _ (hy l)
  have hRA : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (MvPolynomial.aeval T (G i)) ∧ reduction (MvPolynomial.aeval T (G i)) =
      MvPolynomial.aeval ρ ((Qs i).map (residueBaseField L).subtype) := fun i =>
    isInt_aeval_and_reduction_aeval T hTint (G i) (hG1 i) _ (fun d => by rw [MvPolynomial.coeff_map]; exact hGr i d)
  have hθ : substTaylor Z Ev = ∑ i ∈ Finset.range (N + 1), MvPolynomial.aeval T (G i) * substTaylor Z v ^ i := by
    rw [← substTaylorRingHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, substTaylorRingHom_apply, substTaylorRingHom_apply,
      substTaylor_eval_eq_aeval Z y (fun l => mem_completedField_of_memPointSpan Y (hyW l)) (G i) (hGK i) (hwK i)]
  let Fi : ℕ → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q := fun i => ⟨MvPolynomial.aeval T (G i), (hRA i).1⟩
  let Vs : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q := ⟨substTaylor Z v, isInt_substTaylor_of_norm_le_one Z v hv1⟩
  have hsum0 : ∑ i ∈ Finset.range (N + 1), MvPolynomial.aeval ρ ((Qs i).map (residueBaseField L).subtype) *
      reduction (substTaylor Z v) ^ i = 0 := by
    have h1 : ((∑ i ∈ Finset.range (N + 1), Fi i * Vs ^ i : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) =
        substTaylor Z Ev := by
      rw [hθ]; simp [Fi, Vs]
    rw [← hred0, ← h1, ← reductionRingHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, reductionRingHom_apply, reductionRingHom_apply]
    exact congrArg₂ _ (hRA i).2.symm rfl
  have hmem : ∀ i, MvPolynomial.aeval ρ ((Qs i).map (residueBaseField L).subtype) ∈
      Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range ρ) := fun i => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
  let Pρ : Polynomial (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range ρ)) :=
    ∑ i ∈ Finset.range (N + 1), Polynomial.C ⟨_, hmem i⟩ * Polynomial.X ^ i
  refine ⟨Pρ, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun f => Polynomial.coeff f N) h0
    simp only [Pρ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single N (fun b _ hb => if_neg (Ne.symm hb))
      (fun h => absurd (Finset.self_mem_range_succ N) h), if_pos rfl] at hc
    have hc' : MvPolynomial.aeval ρ ((Qs N).map (residueBaseField L).subtype) = 0 := congrArg Subtype.val hc
    have hQ0 := (algebraicIndependent_iff.1 hAI) _ hc'
    have hQsEqZero : Qs N = 0 := MvPolynomial.map_injective _ Subtype.val_injective (by rw [hQ0, map_zero])
    have := hQs N
    rw [hQsEqZero, map_zero] at this
    have hlc : Pl.coeff N = 0 := Subtype.ext this.symm
    exact hP0 (Polynomial.leadingCoeff_eq_zero.1 hlc)
  · simp only [Pρ, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact hsum0
end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
