import Desingularization.LogResolution.FFiniteResolution.GroundChange.EnlargedNormalFrame
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroundTies
import Desingularization.LogResolution.OrthonormalFrames.OrthonormalFrame
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ]

def frameDataToGroundFrame (F : AnchorMovingBasis.FrobeniusFiniteFrame p E κ) : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.FFiniteGroundFrame p E κ :=
  { P := F.P, perf := F.perf, onto := F.onto, j := F.j, u := F.u, opb := F.opb, m := F.m, M := F.M, diag := F.diag, tri := F.tri, e0 := F.e0, e'' := F.e'', s0 := F.s0, ss := F.ss, pbst := F.pbst, al := F.al, al_le := F.al_le, ρ := F.ρ, ρ_lt := F.ρ_lt, M1 := F.M1, a := F.a, m_pos := F.m_pos, nt := F.nt, tIdx := F.tIdx, t_row := F.t_row, s0_t := F.s0_t, ssIdx := F.ssIdx, alT := F.alT, alT_s0 := F.alT_s0, alT_ss := F.alT_ss, alT_le := F.alT_le, alT_cong := F.alT_cong, nf := F.nf, f := F.f, Tpol := F.Tpol, pbA := F.pbA, dg := F.dg, Ibar := F.Ibar, alT_in := F.alT_in, M00 := F.M00, mτ := F.mτ }

theorem groundFrameToFrameData_frameDataToGroundFrame (F : AnchorMovingBasis.FrobeniusFiniteFrame p E κ) : groundFrameToFrameData (frameDataToGroundFrame F) = F := rfl
end

theorem existsNormalFrameExtension_of_existsEnlargedNormalFrame (p : ℕ) (h : AnchorMovingBasis.ExistsEnlargedNormalFrame.{u} p) : Desingularization.LogResolution.DeckTransformations.OrthonormalFrames.ExistsNormalFrameExtension.{u} p := by
  intro E Pf _ _ _ _ _ _ _ κ _ F ι x hsph hι hFV hInd hF0 hAff
  obtain ⟨F', x', e, e1, ψ, h1, hFV', hInd', hF0', hN', hP, hρ, hal, hj, h0, h1', hnt, he0, hM, hM0, ha, ha0, hτ,
    hψ, hQ, hv⟩ := h E Pf κ (groundFrameToFrameData F) ι x hsph hι hFV hInd hF0 hAff
  exact ⟨frameDataToGroundFrame F', x', e, e1, ψ, h1, hFV', hInd', hF0', hN', hP, hρ, hal, hj, h0, h1', hnt, he0, hM, hM0, ha, ha0,
    hτ, hψ, hQ, hv⟩

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
