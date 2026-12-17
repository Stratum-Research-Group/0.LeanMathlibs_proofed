import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroundDataGroundField
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameDatum
import Desingularization.LogResolution.UniformizationStates.FrameMatrices
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
open Desingularization.LogResolution.ThickLocalUniformization

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ]

def groundFrameToFrameData (F : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.FFiniteGroundFrame p E κ) : AnchorMovingBasis.FrobeniusFiniteFrame p E κ :=
  { P := F.P, perf := F.perf, onto := F.onto, j := F.j, u := F.u, opb := F.opb, m := F.m, M := F.M, diag := F.diag, tri := F.tri, e0 := F.e0, e'' := F.e'', s0 := F.s0, ss := F.ss, pbst := F.pbst, al := F.al, al_le := F.al_le, ρ := F.ρ, ρ_lt := F.ρ_lt, M1 := F.M1, a := F.a, m_pos := F.m_pos, nt := F.nt, tIdx := F.tIdx, t_row := F.t_row, s0_t := F.s0_t, ssIdx := F.ssIdx, alT := F.alT, alT_s0 := F.alT_s0, alT_ss := F.alT_ss, alT_le := F.alT_le, alT_cong := F.alT_cong, nf := F.nf, f := F.f, Tpol := F.Tpol, pbA := F.pbA, dg := F.dg, Ibar := F.Ibar, alT_in := F.alT_in, M00 := F.M00, mτ := F.mτ }

@[simp] theorem groundFrameToFrameData_reducedIdeal (F : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.FFiniteGroundFrame p E κ) : (groundFrameToFrameData F).Ibar = F.Ibar := rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P] [IsUltrametricDist P]
  {p : ℕ} {v : Valuation K ℝ≥0} {G : Desingularization.LogResolution.AlgClosedValuedFields.GroundField p K v} {η : K →ₐ[k] P}

theorem isFrame_groundFieldToGroundData {n : ℕ} {t : Fin n → K} {s e' : ℕ} (h : Desingularization.LogResolution.AlgClosedValuedFields.ValuedPBasisFrame k p v G t s e') :
    AnchorMovingBasis.GroundFrame p (groundFieldToGroundData G) t s e' where
  vff := h.vff
  thick := h.thick
  pb := h.sep
  gr := h.gr
  le := h.le
  lay := by
    obtain ⟨e0, d0, r, h1, h2, h3, h4, h5, -⟩ := h.lay
    exact ⟨e0, d0, r, h1, h2, h3, h4, h5⟩
  lay6 := h.lay

abbrev settingWithGroundTies {n n' j : ℕ} (T : Desingularization.LogResolution.DeckTransformations.UltrametricSetting p η n n' j) (hl : T.l = j) (hk : T.an.kap = G.kap) :
    AnchorMovingBasis.GroundSetting p η n n' j (groundFieldToGroundData G) :=
  { toUltrametricSetting := T, l_eqj := hl, kapG := hk }

abbrev fullSettingWithGroundTies {n n' j m : ℕ} (T : Desingularization.LogResolution.DeckTransformations.SettingWithHull p η n n' j m) (hl : T.l = j) (hk : T.an.kap = G.kap) :
    AnchorMovingBasis.HullSetting p η n n' j m (groundFieldToGroundData G) :=
  { toGroundSetting := settingWithGroundTies T.toUltrametricSetting hl hk, big := T.big, H := T.H, lift := T.lift, lift_int := T.lift_int,
    lift_L := T.lift_L, lift_st := T.lift_st, indep := T.indep, nK := by rw [T.nK, hl], ysep := T.ysep }

def descentLevelWithGroundTies {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : Desingularization.LogResolution.DeckTransformations.QuotientKind} (Y : Desingularization.LogResolution.DeckTransformations.DescentLevel p η t j hj κ)
    (hk : Y.T.an.kap = G.kap) : AnchorMovingBasis.GroundDescentLevel p η t j hj κ (groundFieldToGroundData G) Y.sF Y.eF :=
  { T := fullSettingWithGroundTies Y.T Y.l_eq hk,
    P₀ := Y.P₀,
    instNormedFieldModelField := Y.instNormedFieldBaseField,
    um := Y.um,
    instAlgebraModelField := Y.instAlgebraBaseField,
    big₀ := Y.big₀,
    ι₀ := Y.ι₀,
    iso₀ := Y.iso₀,
    S₀ := Y.S₀,
    J₀ := Y.J₀,
    w₀ := Y.w₀,
    β₀ := Y.β₀,
    st₀ := Y.st₀,
    i₀ := Y.i₀,
    cnt := Y.cnt,
    P₀_eq := Y.P₀_eq,
    B₀_eq := Y.B₀_eq,
    O := Y.O,
    O_eq := Y.O_eq,
    ξ := Y.ξ,
    ξ_iso := Y.ξ_iso,
    ξ_C := Y.ξ_C,
    ξ_L := Y.ξ_L,
    K'_O := Y.K'_O,
    K'_imm := Y.K'_imm,
    u_eq := Y.u_eq,
    Kj := Y.Kj,
    KKj := Y.KKj,
    Kj_eq := Y.Kj_eq,
    Kj_sph := Y.Kj_sph,
    uj := Y.uj,
    uj_eq := Y.uj_eq,
    opbj := Y.opbj,
    KKj_closed := Y.KKj_closed,
    Kj_le := Y.Kj_le,
    O_le := Y.O_le,
    KK_eq := Y.KK_eq,
    εj := Y.εj,
    εj_eq := Y.εj_eq,
    opbKj := Y.opbKj,
    ζ := Y.ζ,
    ζ_add := Y.ζ_add,
    ζ_mul := Y.ζ_mul,
    ζ_iso := Y.ζ_iso,
    ζ_C := Y.ζ_C,
    ζ_O := Y.ζ_O,
    ζ_dense := Y.ζ_dense,
    S := Y.S,
    M_eq := Y.M_eq,
    Φ_eq := Y.Φ_eq,
    J := Y.J,
    tayj := Y.tayj,
    tayj_c := Y.tayj_c,
    tayj_ε := Y.tayj_ε,
    tayj_le := Y.tayj_le,
    c := Y.c,
    c_int := Y.c_int,
    taylor_anchorCoeff := Y.taylor_eq_subst_coordSeries_taylorCompleted,
    w := Y.w,
    β' := Y.β',
    st := Y.st,
    w_eq := Y.w_eq,
    tay' := Y.tay',
    tay'_c := Y.tay'_c,
    tay'_u := Y.tay'_u,
    tay'_le := Y.tay'_le,
    tay'_eq := Y.tay'_eq,
    Hj := Y.Hj,
    Hj_over := Y.Hj_over,
    levelHull_isCartesian := Y.hull_matrix_compatible,
    small₀ := Y.small₀,
    fiberNearConstantBase := Y.fiberCloseToConstantBase,
    fiberNearConstant := Y.fiberCloseToConstant,
    kst_le := Y.kst_le,
    sg0 := Y.sg0,
    sg0_int := Y.sg0_int,
    al0 := Y.al0,
    al0_int := Y.al0_int,
    al0_ss := Y.al0_ss,
    al0_lnk := Y.al0_lnk,
    al_eq := Y.al_eq,
    e''_eq := Y.e''_eq,
    tb_eq := fun i => by
      have := Y.tb_eq (Fin.cast Y.l_eq.symm i)
      simpa [fullSettingWithGroundTies, settingWithGroundTies] using this,
    ss_eq := fun b => by
      obtain ⟨m, hm, hm'⟩ := Y.ss_eq b
      exact ⟨m, by omega, hm'⟩,
    ss_idx := Y.ss_eq }

def frameWithGroundTies {n n' j : ℕ} {T : Desingularization.LogResolution.DeckTransformations.UltrametricSetting p η n n' j} (hl : T.l = j) (hk : T.an.kap = G.kap) (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame T) :
    AnchorMovingBasis.CoeffFrame (settingWithGroundTies T hl hk) :=
  { M := F.M, h := F.h, A := F.A, A_mem := F.A_mem, diag := F.diag, tri := F.tri, one := F.one, x := F.x, x_eq := F.x_eq, x_le := F.x_le, orth := F.orth, aff := F.aff, gen := F.gen, N := F.N, rel := F.rel, M1 := F.M1, h1 := F.h1, a := F.a, a_mem := F.a_mem, a_eq := F.a_eq, tb_mem := F.tb_mem, ss_mem := F.ss_mem, Aring := F.Aring, Aring_eq := F.Aring_eq, frac := F.frac, ypb := F.ypb, nf := F.nf, f := F.f, f_ker := F.f_ker }

def datumWithGroundTies [Fact p.Prime] {n n' j : ℕ} {T : Desingularization.LogResolution.DeckTransformations.UltrametricSetting p η n n' j} (hl : T.l = j) (hk : T.an.kap = G.kap)
    {F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame T} (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F) : AnchorMovingBasis.FrameDatum (frameWithGroundTies hl hk F) :=
  { Fr := groundFrameToFrameData Δ.Fr, em := Δ.em, ej := Δ.ej, P_eq := Δ.P_eq, u_eq := Δ.u_eq, M_eq := Δ.M_eq, Ibar_eq := Δ.Ibar_eq, e0_eq := Δ.e0_eq, e''_eq := Δ.e''_eq, s0_eq := Δ.s0_eq, ss_eq := Δ.ss_eq, al_eq := Δ.al_eq, M1_eq := Δ.M1_eq, a_eq := Δ.a_eq, nf_eq := Δ.nf_eq, normal := Δ.normal, f_eq := Δ.f_eq, dg_eq := Δ.dg_eq, rho_eq := Δ.rho_eq, t_idx := Δ.t_idx, ss_idx := Δ.ss_idx,
    nt_eq := Δ.nt_eq.trans hl,
    mt_eq := by have h := Δ.mt_eq; rw [hl] at h; exact h }

end

theorem notWoundAtEnd_of_notWoundAtLastCoordinate (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] (hE : AnchorMovingBasis.NotWoundAtLastCoordinate k p) : Desingularization.LogResolution.DeckTransformations.NotWoundAtEnd k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hs he hk hjs hjn hD F Δ hO hW
  subst hs he
  exact hE K P v (groundFieldToGroundData G) η n t Y.sF Y.eF j hj hη (isFrame_groundFieldToGroundData hFr) hsj (descentLevelWithGroundTies Y hk) hjs hjn hD
    (frameWithGroundTies Y.l_eq hk F) (datumWithGroundTies Y.l_eq hk Δ) hO hW

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
