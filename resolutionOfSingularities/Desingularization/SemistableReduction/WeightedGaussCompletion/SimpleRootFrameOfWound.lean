import Desingularization.SemistableReduction.WeightedGaussCompletion.OrthonormalPBasisSum
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

theorem isOrthonormalPBasis_empty {p : ℕ} {S : Type u} [NormedField S] (hperf : ∀ x : S, ∃ y, y ^ p = x) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Fin.elim0 : Fin 0 → S) := by
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => m.elim0⟩⟩
  · obtain ⟨y, hy⟩ := hperf x
    refine ⟨fun _ => y, ?_⟩
    rw [Fintype.sum_unique]
    simp [hy]
  · rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, norm_pow]
    rw [Subsingleton.elim J default]

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

theorem exists_simple_root_adjoin_frame_of_isWound (h3 : UnipotentFrames.ExistsFrameOverEtaleExtension.{u} p) (Z : ReductionSetup p KK) (hW : IsWound (initialReductions Z.F.M Z.F.I)) :
    ∃ (θ : Z.K') (g : Polynomial Z.Kc) (K1 : Subfield Z.K'), K1 = Z.Kc ⊔ Subfield.closure {θ} ∧
      Z.θ₀ ∈ K1 ∧ g.Monic ∧ (∀ i, ‖g.coeff i‖ ≤ 1) ∧ Polynomial.aeval θ g = 0 ∧
      ‖Polynomial.aeval θ (Polynomial.derivative g)‖ = 1 ∧
      ∃ M', IsLowerTriangularWithDiagIn K1 (fun a => Z.F.M a a) M' ∧ MatrixDistLe M' Z.F.M 1 := by
  haveI : CompleteSpace Z.K' := Z.cpl.completeSpace_coe
  have hP : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Fin.elim0 : Fin 0 → Z.F.P) := isOrthonormalPBasis_empty fun x => by
    obtain ⟨y, hy, hyx⟩ := Z.F.perf x x.2
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  obtain ⟨θ, g, K1, hK1, hθ₀, hm, hg1, hg0, hg', M', hM', hW'⟩ := h3 Z.K' Z.K' Z.F (RingHom.id _)
    Z.F.P Z.Kc 0 Z.e 0 Fin.elim0 Z.s Fin.elim0 Z.θ₀ hW (fun x => rfl) Z.sph (fun x hx => hx) hP
    (isOrthonormalPBasis_sumElim_left Z.opb _) (isOrthonormalPBasis_sumElim_right Z.F.opb _) Z.Kc_eq Z.sep (fun x hx => Z.B_le hx)
  refine ⟨θ, g, K1, hK1, hθ₀, hm, hg1, hg0, hg', M', hM', ?_⟩
  exact hW'

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
