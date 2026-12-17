import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ResidueLift
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk

lemma SeriesExtensionStalk.isIntegral_linearCombination {P : Type u} [NormedField P] (CC : Subring P) (z : P) (hz : z ∈ CC) (hz1 : ‖z‖ ≤ 1) :
    ∀ i, (Polynomial.X - Polynomial.C z).coeff i ∈ CC ∧ ‖(Polynomial.X - Polynomial.C z).coeff i‖ ≤ 1 := by
  intro i
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs with h1 h0
  · omega
  · simp [CC.one_mem]
  · simp [CC.neg_mem hz, hz1]
  · simp [CC.zero_mem]

theorem groupAction_of_continuous {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hNN : countNonneg k p) (hR : CoordinateRepresentation.{u}) : curveActionDataOfDeckGroup k p := by
  intro K P _ _ _ _ _ _ v η j U hv hCnt hAct J hJ hW
  let G0 : CurveData U :=
    { C := U.AA
      le := le_rfl
      closed := U.aff.2.1
      hL := U.hL
      ι := U.K'.subtype
      ι_mem := fun g => U.aff.2.2.1 g.2
      ι_near := ⟨0, by norm_num, fun g => by simp⟩
      int := fun a => ⟨_, Polynomial.monic_X_sub_C (U.x a), SeriesExtensionStalk.isIntegral_linearCombination U.AA _ (U.aff.1 a).1 (U.aff.1 a).2,
        by simp⟩
      Cb := ⊤
      Cb_eq := by
        intro Gb
        simp only [Algebra.mem_top, true_iff]
        obtain ⟨G, hG⟩ := exists_residue_lift Gb
        exact ⟨G, hG, evalAtField U.K' U.x G, evaluation_mem U.K' U.x U.AA U.aff.2.2.1 (fun a => (U.aff.1 a).1) G,
          by simp⟩ }
  exact ⟨{ toCurveData := G0
           nn := hNN K P v η j U hv hCnt G0
           curve := ⟨1, fun F hF => curve_isGenerated hR U.I J hJ hW (linearIndependent U) F hF⟩
           act := by
             intro h hh
             obtain ⟨H, σ, hIs, -⟩ := hAct h hh
             refine ⟨H, σ, hIs, ?_⟩
             intro y _ hy1
             obtain ⟨s, c, m, hc, hm, happ⟩ := exists_approximation U (H (U.jA y))
               (by rw [hIs.1]; exact (norm_lift_le U y).trans hy1)
             exact ⟨s, c, m, fun i => ⟨hc i, (m i).2, (hm.1 i).le⟩, happ⟩ }⟩

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
