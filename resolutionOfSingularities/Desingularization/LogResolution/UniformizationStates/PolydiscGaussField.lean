import Desingularization.CompleteValuedFields.CompletionPBasisSum
import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.CompletionPBasisSeries
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime]
  [CharP P p]

lemma completionPBasisSum_zero : Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.completionPBasisSum p (0 : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.CompletedBoundedSeriesField j P) = 0 := by
  simp [Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.completionPBasisSum, zero_pow (Fact.out : p.Prime).ne_zero]

lemma exists_div_eq_completionPBasisSum [IsAlgClosed P] (f b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :
    ∃ a : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.CompletedBoundedSeriesField j P, Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion j P f / Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion j P b = Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.completionPBasisSum p a := by
  have hp := (Fact.out : p.Prime)
  by_cases hb : Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion j P b = 0
  · exact ⟨0, by rw [hb, div_zero, completionPBasisSum_zero]⟩
  obtain ⟨c, hc, hfc⟩ := Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.exists_eq_seriesPBasisSum (p := p) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_boundedSeries.1 (f * b ^ (p - 1)).2)
  let cB : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P := fun I => ⟨c I, hc I⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion j P (f * b ^ (p - 1)) = Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.completionPBasisSum p fun I => Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion j P (cB I) := by
    rw [← Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion_seriesPBasisSum]; congr 1; exact Subtype.ext hfc
  refine ⟨fun I => Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion j P (cB I) / Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion j P b, ?_⟩
  have e : (Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.completionPBasisSum p fun I => Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion j P (cB I) / Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion j P b) = (Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.completionPBasisSum p fun I => Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion j P (cB I)) /
      Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion j P b ^ p := by
    simp only [Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.completionPBasisSum, div_pow, Finset.sum_div, mul_div_assoc]
  rw [e, ← h1, map_mul, map_pow]
  rw [div_eq_div_iff hb (pow_ne_zero p hb), mul_assoc, ← pow_succ,
    Nat.sub_add_cancel hp.one_lt.le]

theorem exists_eq_completionPBasisSum [IsAlgClosed P] (x : Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.CompletedBoundedSeriesField j P) : ∃ a : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.CompletedBoundedSeriesField j P, x = Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.completionPBasisSum p a := by
  have hp := (Fact.out : p.Prime)
  choose f b hfb using fun n : ℕ => Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.exists_norm_sub_div_boundedSeriesToCompletion_lt j P x (1 / ((n : ℝ) + 1)) (by positivity)
  choose a ha using fun n => exists_div_eq_completionPBasisSum (p := p) (f n) (b n)
  set xs : ℕ → Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.CompletedBoundedSeriesField j P := fun n => Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion j P (f n) / Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion j P (b n) with hxs
  have hdist : ∀ n m : ℕ, n ≤ m → ‖xs m - xs n‖ < 1 / ((n : ℝ) + 1) := by
    intro n m hnm
    have e : xs m - xs n = -(x - xs m) + (x - xs n) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (hfb n))
    rw [norm_neg]
    refine (hfb m).trans_le ?_
    gcongr
  have hcau : ∀ I, CauchySeq fun n => a n I := by
    intro I
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (pow_pos hε p)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.norm_pow_le_norm_completionPBasisSum (p := p) (a n - a N) I
    rw [← Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.completionPBasisSum_sub, ← ha n, ← ha N] at h1
    have h2 := h1.trans_lt ((hdist N n hn).trans hN)
    simp only [Pi.sub_apply] at h2
    exact lt_of_pow_lt_pow_left₀ p hε.le h2
  choose lim hlim using fun I => cauchySeq_tendsto_of_complete (hcau I)
  refine ⟨lim, ?_⟩
  have hx : Tendsto xs atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine (hfb n).trans_le (le_trans ?_ hN.le)
    gcongr
  have hTendstoPBasisSum : Tendsto (fun n => Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.completionPBasisSum p (a n)) atTop (𝓝 (Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.completionPBasisSum p lim)) := by
    unfold Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.completionPBasisSum
    exact tendsto_finsetSum _ fun I _ => ((hlim I).pow p).const_mul _
  have e : (fun n => Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.completionPBasisSum p (a n)) = xs := funext fun n => (ha n).symm
  rw [e] at hTendstoPBasisSum
  exact tendsto_nhds_unique hx hTendstoPBasisSum

variable (j P p) in
theorem isOrthonormalPBasis_coordInCompletion [IsAlgClosed P] : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p fun m : Fin j => (Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.coordInCompletion m : Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.CompletedBoundedSeriesField j P) :=
  ⟨fun x => exists_eq_completionPBasisSum x, fun a J => ⟨Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.norm_pow_le_norm_completionPBasisSum a J, fun m => Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.norm_coordInCompletion_le_one m⟩⟩

end

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

noncomputable def polydiscGaussField (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P := by
  have : IsAlgClosed P := hP.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have := Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.charP_completedBoundedSeriesField j P p
  let T := (Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap (p := p) (Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.CompletedBoundedSeriesField j P) (Fin j) (fun m => (Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.coordInCompletion m : Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.CompletedBoundedSeriesField j P))
    (isOrthonormalPBasis_coordInCompletion j P p))
  exact
    { O := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P
      O_eq := fun f => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_boundedSeries
      E := Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.CompletedBoundedSeriesField j P
      ψ := Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedSeriesToCompletion j P
      iso := Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.norm_boundedSeriesToCompletion j P
      dense := Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.exists_norm_sub_div_boundedSeriesToCompletion_lt j P
      u := Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.boundedX
      u_eq := fun m => rfl
      opb := isOrthonormalPBasis_coordInCompletion j P p
      taylor := T.choose
      constantCoeff_taylor := T.choose_spec.1.const
      taylor_coordinate := T.choose_spec.1.gen
      norm_coeff_taylor_le := T.choose_spec.1.le }

end

end Desingularization.LogResolution.AlgClosedValuedFields.CompletionPBasisSeries
