import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ReductionRingHom
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} {Y : TowerLayer L}

theorem isIntegral_eval (Z : Y.BaseHull) (x : L.KK) (hx : ‖(x : E.Q)‖ ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (theta Z x) :=
  fun I => (norm_coeff_theta_le Z x I).trans hx

theorem isAlgebraic_map (Z : Y.BaseHull) {s : ℕ} (y : Fin s → E.Q) (hyW : ∀ l, IsOfWeight L Y.S.M (y l))
    (hy : ∀ l, ‖y l‖ ≤ 1)
    (hAI : AlgebraicIndependent (residue E.Q) (fun l => reduction (theta Z ⟨y l, mem_of_mem_subfield Y (hyW l)⟩)))
    (v : L.KK) (hv1 : ‖(v : E.Q)‖ ≤ 1)
    (halg : IsAlgebraic (Algebra.adjoin (compositum L) (Set.range fun l => residuePolynomial (y l))) (residuePolynomial (v : E.Q))) :
    IsAlgebraic (Algebra.adjoin (residue E.Q) (Set.range fun l => reduction (theta Z ⟨y l, mem_of_mem_subfield Y (hyW l)⟩)))
      (reduction (theta Z v)) := by
  classical
  set T : Fin s → series (n - j) E.Q := fun l => theta Z ⟨y l, mem_of_mem_subfield Y (hyW l)⟩ with hTdef
  set ρ : Fin s → MvPowerSeries (Fin (n - j)) (residue E.Q) := fun l => reduction (T l) with hρdef
  obtain ⟨Pl, hP0, hPv⟩ := halg
  have hcoef : ∀ i, ∃ Qi : MvPolynomial (Fin s) (compositum L),
      MvPolynomial.aeval (fun l => residuePolynomial (y l)) Qi = (Pl.coeff i : residue E.Q) := by
    intro i
    have h2 : (Pl.coeff i : residue E.Q) ∈
        (MvPolynomial.aeval (R := compositum L) (fun l => residuePolynomial (y l))).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (Pl.coeff i).2
    obtain ⟨Qi, hQi⟩ := (AlgHom.mem_range _).1 h2
    exact ⟨Qi, hQi⟩
  choose Qs hQs using hcoef
  have hlift : ∀ i d, ∃ c : E.Q, c ∈ L.K' ∧ ‖c‖ ≤ 1 ∧
      residuePolynomial c = (((Qs i).coeff d : ↥(compositum L)) : residue E.Q) := by
    intro i d
    obtain ⟨c, hc1, hc2⟩ := (mem_residueField L.K'.subtype _).1 ((Qs i).coeff d).2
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
  have hGr : ∀ i d, (((Qs i).coeff d : compositum L) : residue E.Q) = residuePolynomial ((G i).coeff d) := fun i d => by
    rw [hGc]; split_ifs with hd
    · rw [hcr]
    · rw [MvPolynomial.notMem_support_iff] at hd; rw [hd, residue_zero]; rfl
  have hw : ∀ i, IsOfWeight L Y.S.M (MvPolynomial.eval y (G i)) := fun i => IsOfWeight.eval hyW (G i) (hGK i)
  have hwK : ∀ i, MvPolynomial.eval y (G i) ∈ L.KK := fun i => mem_of_mem_subfield Y (hw i)
  have hwr : ∀ i, ‖MvPolynomial.eval y (G i)‖ ≤ 1 ∧
      residuePolynomial (MvPolynomial.eval y (G i)) = (Pl.coeff i : residue E.Q) := by
    intro i
    have := PolynomialEvaluation.map_eval y hy (G i) (hG1 i) (Qs i) (fun d => hGr i d)
    exact ⟨this.1, this.2.trans (hQs i)⟩
  set N := Pl.natDegree
  let Ev : L.KK := ∑ i ∈ Finset.range (N + 1),
    (⟨MvPolynomial.eval y (G i), hwK i⟩ : L.KK) * v ^ i
  have hterm : ∀ i, ‖MvPolynomial.eval y (G i) * (v : E.Q) ^ i‖ ≤ 1 := fun i => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hwr i).1 (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hv1)
  have hEvc : (Ev : E.Q) =
      ∑ i ∈ Finset.range (N + 1), MvPolynomial.eval y (G i) * (v : E.Q) ^ i := by
    simp [Ev]
  have hEv1 : ‖(Ev : E.Q)‖ ≤ 1 := by
    rw [hEvc]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => hterm i
  have hEvr : residuePolynomial (Ev : E.Q) = 0 := by
    rw [hEvc, map_sum_eq _ _ fun i _ => hterm i, ← hPv, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [residue_mul (hwr i).1 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv1),
      residue_pow hv1, (hwr i).2, Algebra.smul_def]
    rfl
  have hEvs : ‖(Ev : E.Q)‖ < 1 := (residue_eq_zero_iff_norm_lt_one hEv1).1 hEvr
  have hred0 : reduction (theta Z Ev) = 0 :=
    (reduction_eq_zero_iff (isIntegral_eval Z Ev hEv1)).2 fun I => (norm_coeff_theta_le Z Ev I).trans_lt hEvs
  have hTint : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (T l) := fun l => isIntegral_eval Z _ (hy l)
  have hRA : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (MvPolynomial.aeval T (G i)) ∧ reduction (MvPolynomial.aeval T (G i)) =
      MvPolynomial.aeval ρ ((Qs i).map (compositum L).subtype) := fun i =>
    map_aeval T hTint (G i) (hG1 i) _ (fun d => by rw [MvPolynomial.coeff_map]; exact hGr i d)
  have hθ : theta Z Ev =
      ∑ i ∈ Finset.range (N + 1), MvPolynomial.aeval T (G i) * theta Z v ^ i := by
    rw [← thetaHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, thetaHom_apply, thetaHom_apply,
      eval_eq Z y (fun l => mem_of_mem_subfield Y (hyW l)) (G i) (hGK i) (hwK i)]
  let Fi : ℕ → SeriesComposition.integralSubring (n - j) E.Q := fun i => ⟨MvPolynomial.aeval T (G i), (hRA i).1⟩
  let Vs : SeriesComposition.integralSubring (n - j) E.Q := ⟨theta Z v, isIntegral_eval Z v hv1⟩
  have hsum0 : ∑ i ∈ Finset.range (N + 1), MvPolynomial.aeval ρ ((Qs i).map (compositum L).subtype) *
      reduction (theta Z v) ^ i = 0 := by
    have h1 : ((∑ i ∈ Finset.range (N + 1), Fi i * Vs ^ i : SeriesComposition.integralSubring (n - j) E.Q) :
        series (n - j) E.Q) = theta Z Ev := by
      rw [hθ]; simp [Fi, Vs]
    rw [← hred0, ← h1, ← reductionHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, reductionHom_apply, reductionHom_apply]
    exact congrArg₂ _ (hRA i).2.symm rfl
  have hmem : ∀ i, MvPolynomial.aeval ρ ((Qs i).map (compositum L).subtype) ∈
      Algebra.adjoin (residue E.Q) (Set.range ρ) := fun i => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
  let Pρ : Polynomial (Algebra.adjoin (residue E.Q) (Set.range ρ)) :=
    ∑ i ∈ Finset.range (N + 1), Polynomial.C ⟨_, hmem i⟩ * Polynomial.X ^ i
  refine ⟨Pρ, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun f => Polynomial.coeff f N) h0
    simp only [Pρ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single N (fun b _ hb => if_neg (Ne.symm hb))
      (fun h => absurd (Finset.self_mem_range_succ N) h), if_pos rfl] at hc
    have hc' : MvPolynomial.aeval ρ ((Qs N).map (compositum L).subtype) = 0 := congrArg Subtype.val hc
    have hQ0 := (algebraicIndependent_iff.1 hAI) _ hc'
    have hQN : Qs N = 0 :=
      MvPolynomial.map_injective _ Subtype.val_injective (by rw [hQ0, map_zero])
    have := hQs N
    rw [hQN, map_zero] at this
    have hlc : Pl.coeff N = 0 := Subtype.ext this.symm
    exact hP0 (Polynomial.leadingCoeff_eq_zero.1 hlc)
  · simp only [Pρ, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact hsum0
end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
