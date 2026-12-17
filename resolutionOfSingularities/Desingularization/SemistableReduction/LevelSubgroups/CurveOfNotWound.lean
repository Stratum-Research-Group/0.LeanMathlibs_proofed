import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.CoefficientFieldReduction
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction

lemma InvariantSubringReduction.coeff_X_sub_C_mem_and_norm_le_one {P : Type u} [NormedField P] (CC : Subring P) (z : P) (hz : z ∈ CC) (hz1 : ‖z‖ ≤ 1) :
    ∀ i, (Polynomial.X - Polynomial.C z).coeff i ∈ CC ∧ ‖(Polynomial.X - Polynomial.C z).coeff i‖ ≤ 1 := by
  intro i
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs with h1 h0
  · omega
  · simp [CC.one_mem]
  · simp [CC.neg_mem hz, hz1]
  · simp [CC.zero_mem]

theorem approxSubringWithCurveOfNotWound_of_countable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hNN : ApproxSubringNullArcsOfCountable k p) (hR : TriangularSubstActsOnEchelonBasis.{u}) : ApproxSubringWithCurveOfNotWound k p := by
  intro K P _ _ _ _ _ _ v η j U hv hCnt hAct J hJ hW
  let G0 : ApproxSubring U :=
    { subring := U.AA
      le := le_rfl
      closed := U.aff.2.1
      hL := U.hL
      ι := U.K'.subtype
      ι_mem := fun g => U.aff.2.2.1 g.2
      ι_near := ⟨0, by norm_num, fun g => by simp⟩
      int := fun a => ⟨_, Polynomial.monic_X_sub_C (U.x a), InvariantSubringReduction.coeff_X_sub_C_mem_and_norm_le_one U.AA _ (U.aff.1 a).1 (U.aff.1 a).2,
        by simp⟩
      Cb := ⊤
      Cb_eq := by
        intro Gb
        simp only [Algebra.mem_top, true_iff]
        obtain ⟨G, hG⟩ := exists_hasReduction_coe Gb
        exact ⟨G, hG, evalCoeffField U.K' U.x G, evalCoeffField_mem U.K' U.x U.AA U.aff.2.2.1 (fun a => (U.aff.1 a).1) G,
          by simp⟩ }
  exact ⟨{ toApproxSubring := G0
           nn := hNN K P v η j U hv hCnt G0
           curve := ⟨1, fun F hF => not_isWound_boundedRelations hR U.I J hJ hW (eq_zero_of_sum_C_mul_X_mem_residueIdeal U) F hF⟩
           act := by
             intro h hh
             obtain ⟨H, σ, hIs, -⟩ := hAct h hh
             refine ⟨H, σ, hIs, ?_⟩
             intro y _ hy1
             obtain ⟨s, c, m, hc, hm, happ⟩ := exists_sum_isOrthonormal_norm_sub_lt_one U (H (U.jA y))
               (by rw [hIs.1]; exact (norm_affinoidEmbedding_le U y).trans hy1)
             exact ⟨s, c, m, fun i => ⟨hc i, (m i).2, (hm.1 i).le⟩, happ⟩ }⟩

end Desingularization.SemistableReduction.AnalyticFrames
