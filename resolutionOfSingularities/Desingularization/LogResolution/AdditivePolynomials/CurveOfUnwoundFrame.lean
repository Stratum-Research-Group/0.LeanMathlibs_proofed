import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.FrameReduction
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AnalyticFrames.ReducedInvariants

lemma ReducedInvariants.coeff_X_sub_C_mem_and_norm_le_one {P : Type u} [NormedField P] (CC : Subring P) (z : P) (hz : z ∈ CC) (hz1 : ‖z‖ ≤ 1) :
    ∀ i, (Polynomial.X - Polynomial.C z).coeff i ∈ CC ∧ ‖(Polynomial.X - Polynomial.C z).coeff i‖ ≤ 1 := by
  intro i
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs with h1 h0
  · omega
  · simp [CC.one_mem]
  · simp [CC.neg_mem hz, hz1]
  · simp [CC.zero_mem]

theorem existsCurveOfUnwoundFrame {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hNN : ConstantResidueOfCountable k p) (hR : TriangularSubstActsOnEchelonBasis.{u}) : ExistsCurveOfUnwoundFrame k p := by
  intro K P _ _ _ _ _ _ v η j U hv hCnt hAct J hJ hW
  let G0 : CurveSubring U :=
    { subring := U.AA
      le := le_rfl
      closed := U.aff.2.1
      hL := U.hL
      ι := U.K'.subtype
      ι_mem := fun g => U.aff.2.2.1 g.2
      ι_near := ⟨0, by norm_num, fun g => by simp⟩
      int := fun a => ⟨_, Polynomial.monic_X_sub_C (U.x a), ReducedInvariants.coeff_X_sub_C_mem_and_norm_le_one U.AA _ (U.aff.1 a).1 (U.aff.1 a).2,
        by simp⟩
      Cb := ⊤
      Cb_eq := by
        intro Gb
        simp only [Algebra.mem_top, true_iff]
        obtain ⟨G, hG⟩ := exists_isReduction Gb
        exact ⟨G, hG, evalCoeffField U.K' U.x G, evalCoeffField_mem U.K' U.x U.AA U.aff.2.2.1 (fun a => (U.aff.1 a).1) G,
          by simp⟩ }
  exact ⟨{ toCurveSubring := G0
           nn := hNN K P v η j U hv hCnt G0
           curve := ⟨1, fun F hF => not_isWound_boundedDegreeRelations hR U.I J hJ hW (eq_zero_of_sum_C_mul_X_mem_residueIdeal U) F hF⟩
           act := by
             intro h hh
             obtain ⟨H, σ, hIs, -⟩ := hAct h hh
             refine ⟨H, σ, hIs, ?_⟩
             intro y _ hy1
             obtain ⟨s, c, m, hc, hm, happ⟩ := exists_orthonormal_approx_lt_one U (H (U.jA y))
               (by rw [hIs.1]; exact (norm_ofAdjoinRange_le U y).trans hy1)
             exact ⟨s, c, m, fun i => ⟨hc i, (m i).2, (hm.1 i).le⟩, happ⟩ }⟩

end Desingularization.LogResolution.AnalyticFrames
