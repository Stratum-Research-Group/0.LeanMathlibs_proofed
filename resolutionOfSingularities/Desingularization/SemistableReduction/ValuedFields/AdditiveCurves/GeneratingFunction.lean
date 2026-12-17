import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.OrthogonalFractions
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorExpansion
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesExpansion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime]
  [CharP P p]

lemma map_zero : supportSet p (0 : (Fin j → Fin p) → ExtensionField j P) = 0 := by
  simp [supportSet, zero_pow (Fact.out : p.Prime).ne_zero]

lemma span_fraction [IsAlgClosed P] (f b : bounded (Fin j) P) :
    ∃ a : (Fin j → Fin p) → ExtensionField j P, psi j P f / psi j P b = supportSet p a := by
  have hp := (Fact.out : p.Prime)
  by_cases hb : psi j P b = 0
  · exact ⟨0, by rw [hb, div_zero, map_zero]⟩
  obtain ⟨c, hc, hfc⟩ := exists_series (p := p) (mem_bounded.1 (f * b ^ (p - 1)).2)
  let cB : (Fin j → Fin p) → bounded (Fin j) P := fun I => ⟨c I, hc I⟩
  have h1 : psi j P (f * b ^ (p - 1)) = supportSet p fun I => psi j P (cB I) := by
    rw [← psi_series]; congr 1; exact Subtype.ext hfc
  refine ⟨fun I => psi j P (cB I) / psi j P b, ?_⟩
  have e : (supportSet p fun I => psi j P (cB I) / psi j P b) = (supportSet p fun I => psi j P (cB I)) /
      psi j P b ^ p := by
    simp only [supportSet, div_pow, Finset.sum_div, mul_div_assoc]
  rw [e, ← h1, map_mul, map_pow]
  rw [div_eq_div_iff hb (pow_ne_zero p hb), mul_assoc, ← pow_succ,
    Nat.sub_add_cancel hp.one_lt.le]

theorem span_eq [IsAlgClosed P] (x : ExtensionField j P) : ∃ a : (Fin j → Fin p) → ExtensionField j P, x = supportSet p a := by
  have hp := (Fact.out : p.Prime)
  choose f b hfb using fun n : ℕ => denseRange_psi j P x (1 / ((n : ℝ) + 1)) (by positivity)
  choose a ha using fun n => span_fraction (p := p) (f n) (b n)
  set xs : ℕ → ExtensionField j P := fun n => psi j P (f n) / psi j P (b n) with hxs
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
    have h1 := isOrthogonal (p := p) (a n - a N) I
    rw [← sub_mem_span, ← ha n, ← ha N] at h1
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
  have hSupportTendsto : Tendsto (fun n => supportSet p (a n)) atTop (𝓝 (supportSet p lim)) := by
    unfold supportSet
    exact tendsto_finsetSum _ fun I _ => ((hlim I).pow p).const_mul _
  have e : (fun n => supportSet p (a n)) = xs := funext fun n => (ha n).symm
  rw [e] at hSupportTendsto
  exact tendsto_nhds_unique hx hSupportTendsto

variable (j P p) in
theorem orthogonal_comap [IsAlgClosed P] : IsOrthogonalBasis p fun m : Fin j => (unitMap m : ExtensionField j P) :=
  ⟨fun x => span_eq x, fun a J => ⟨isOrthogonal a J, fun m => norm_unit_le m⟩⟩

end

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

noncomputable def generatingFunction (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (hP : LargeAction k P) : GlobalFrames.GlobalFrame p j P := by
  have : IsAlgClosed P := hP.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have := charP_field j P p
  let T := (Desingularization.SemistableReduction.RegularModels.HullDynamics.exists_taylorExpansion (p := p) (ExtensionField j P) (Fin j) (fun m => (unitMap m : ExtensionField j P))
    (orthogonal_comap j P p))
  exact
    { O := bounded (Fin j) P
      O_eq := fun f => mem_bounded
      E := ExtensionField j P
      ψ := psi j P
      iso := norm_inverseMap j P
      dense := denseRange_psi j P
      u := boundedX
      u_eq := fun m => rfl
      opb := orthogonal_comap j P p
      taylor := T.choose
      taylor_coeff := T.choose_spec.1.const
      taylor_unit := T.choose_spec.1.gen
      taylor_le := T.choose_spec.1.le }

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesExpansion
