import Desingularization.SemistableReduction.LevelSubgroups.SphericallyCompleteApproximation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

def IsOrthonormal {s : ℕ} (m : Fin s → U.AA) : Prop := (∀ i, ‖(m i : P)‖ = 1) ∧
  ∀ c : Fin s → P, (∀ i, c i ∈ U.K') → ∀ i, ‖c i‖ ≤ ‖∑ i, c i * (m i : P)‖

lemma exists_mem_coeffField_norm_eq : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ U.K', ‖x‖ = r := fun r hr => by
  obtain ⟨x, hx, hxr⟩ := U.scal.2 r hr
  exact ⟨x, U.le₁ hx, hxr⟩

lemma exists_sum_isOrthonormal_norm_sub_lt_one (f : U.OO) (hf : ‖f‖ ≤ 1) : ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
    (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧ IsOrthonormal U m ∧ ‖f - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 := by
  obtain ⟨s₀, c₀, g, hfg⟩ := U.dense f 1 one_pos
  obtain ⟨r, m', a, hm, ha, horth, hwa⟩ := exists_orthonormal_family_of_mem U.K' U.sph (exists_mem_coeffField_norm_eq U) U.AA U.aff.2.2.1 s₀
    (fun i => η (g i)) (fun i => U.hL _)
  let m : Fin r → U.AA := fun l => ⟨m' l, (hm l).1⟩
  let d : Fin r → U.O := fun l => ∑ i, c₀ i * U.taylor ⟨a i l, ha i l⟩
  have hsum : ∑ i, U.jO (c₀ i) * U.jA ⟨η (g i), U.hL (g i)⟩ = ∑ l, U.jO (d l) * U.jA (m l) := by
    have e1 : ∀ i, (⟨η (g i), U.hL (g i)⟩ : U.AA) = ∑ l, ofBaseField U ⟨a i l, ha i l⟩ * m l := by
      intro i
      apply Subtype.ext
      change η (g i) = _
      rw [hwa i]
      push_cast [ofBaseField, m]
      rfl
    simp only [e1, map_sum, map_mul, affinoidEmbedding_ofBaseField, Finset.mul_sum, d, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum] at hfg
  have hg1 : ‖∑ l, U.jO (d l) * U.jA (m l)‖ ≤ 1 := by
    have e : ∑ l, U.jO (d l) * U.jA (m l) = f + -(f - ∑ l, U.jO (d l) * U.jA (m l)) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hf (by rw [norm_neg]; exact hfg.le))
  have hint := (U.orthO r m (fun l => (hm l).2.le) horth d 1 zero_le_one).1 hg1
  exact ⟨r, d, m, fun l => isIntegral_of_supNorm_le_one ((U.O_eq _).1 (d l).2) (hint l),
    ⟨fun l => (hm l).2, horth⟩, hfg⟩

end

end Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
