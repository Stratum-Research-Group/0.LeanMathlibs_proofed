import Desingularization.LogResolution.ContractionFlows.ConjugatePairBaseMap
import Desingularization.CompleteValuedFields.IntegralSeries
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p j : ℕ}

lemma evalTsum_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (fun _ => (0 : P)) f = constantCoeff f := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [tsum_eq_single 0]
  · simp
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, m ∈ I.support := by
      by_contra h
      push Not at h
      exact hI (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h))
    rw [Finsupp.prod, Finset.prod_eq_zero hm, mul_zero]
    rw [zero_pow (Finsupp.mem_support_iff.1 hm)]

lemma hasBoundedCoeffs_jacobian {F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F a)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F) :=
  hasBoundedCoeffs_det _ (fun a b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hF a) b)

lemma hasConstantNorm_of_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (subst w F)) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm F := by
  obtain ⟨hw0, -, ⟨d, bas, hbas, hdec, horth⟩, -⟩ := hw
  have hw0' : ∀ m, constantCoeff (w m) = 0 := fun m => (hw0 m).2
  have hS : HasSubst w := hasSubst_of_constantCoeff_zero hw0'
  have hcc : constantCoeff (subst w F) = constantCoeff F := by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0', constantCoeff_comp]
    simp only [hw0']
    exact evalTsum_zero F
  obtain ⟨e, he, he1⟩ := hdec 1 Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
  have hex : ∃ i, 1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm (e i) := by
    by_contra hno
    push Not at hno
    have hsum : (1 : P) = ∑ i, constantCoeff (e i) * constantCoeff (bas i) := by
      have := congrArg constantCoeff he1
      rw [map_one, map_sum] at this
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0', constantCoeff_comp]
      simp only [hw0']
      rw [evalTsum_zero]
    rcases (Finset.univ : Finset (Fin d)).eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.sum_empty] at hsum
      exact one_ne_zero hsum
    · obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        (fun i => constantCoeff (e i) * constantCoeff (bas i))
      rw [← hsum, norm_one, norm_mul] at hi
      have h1 : ‖constantCoeff (e i)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (e i) := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (he i) 0
      have h2 : ‖constantCoeff (bas i)‖ ≤ 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        exact hbas i 0
      have := hno i
      nlinarith [norm_nonneg (constantCoeff (e i)), norm_nonneg (constantCoeff (bas i))]
  obtain ⟨i0, hi0⟩ := hex
  have hb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F * e i) := fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hF (he i)
  have h3 := horth (fun i => F * e i) hb i0
  have hsum2 : ∑ i', subst w (F * e i') * bas i' = subst w F := by
    have : ∑ i', subst w (F * e i') * bas i' = subst w F * ∑ i', subst w (e i') * bas i' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [subst_mul hS, mul_assoc]
    rw [this, ← he1, mul_one]
  rw [hsum2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul hF (he i0)] at h3
  have h4 : Desingularization.NonarchimedeanAnalysis.supNorm (subst w F) ≤ ‖constantCoeff F‖ := by
    rw [← hcc]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) h.2
  have h5 : Desingularization.NonarchimedeanAnalysis.supNorm F ≤ ‖constantCoeff F‖ := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F
    nlinarith
  exact ⟨fun h0 => h.1 (by rw [hcc, h0]), fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF I).trans h5⟩

variable [CompleteSpace P]

theorem hasConstantNorm_jacobian_of_jacobian_subst {w β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w) (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m))
    (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => subst w (β' m))) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') := by
  have hw0' : ∀ m, constantCoeff (w m) = 0 := fun m => (hw.1 m).2
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w := fun m => ⟨(hw.1 m).1, by rw [hw0', norm_zero]⟩
  have h1 : (fun m => subst w (β' m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (β' m) :=
    funext fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0' _).symm
  rw [h1, jacobian_comp_eq_mul hadm hβ' le_rfl zero_lt_one] at h
  have hb1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β')) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm le_rfl zero_le_one (hasBoundedCoeffs_jacobian hβ')
  have hb2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w) := ⟨1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian (fun m => (hw.1 m).1)⟩
  have h2 := hasConstantNorm_left_of_mul hb1 hb2 h
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0'] at h2
  exact hasConstantNorm_of_subst hw (hasBoundedCoeffs_jacobian hβ') h2

end

end Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation
