import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SeminormBoundedByIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageSubalgebra
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] {p e m : ℕ} {t : Fin m → Λ}
variable {S : EmbeddedPointData.{u} Λ p e t} {XT : BlowupTorsorTower S} {j : ℕ} {H : BundledBoundaryVariety.{u} Λ p t j}
variable {ym : EquivariantMapToProductAffineSpace S H} {xm : TowerGenericPoint XT H} {w₀ : LocalSeminorm Λ S.K} {w' : LocalSeminorm Λ (XT.KT j)} {wH : LocalSeminorm Λ H.K}

theorem idealNorm_eq_of_mem_lifts (hag : AgreeOnGenericPoint ym xm) (hw' : w' ∈ XT.lifts j w₀) (hov : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PointOverResidue xm.η xm.ρ wH w')
    (hcx : ∃ x ∈ H.F.X, wH.IsCentredAt x) (hwL : w₀ ∈ S.F.normSphere) :
    idealNorm H.F.X H.F.π wH = idealNorm S.F.X S.F.π w₀ := by
  obtain ⟨R, hRX, c₀⟩ := hwL.1.2.2
  have M0 := idealNorm_nonneg S.F w₀
  have ub : ∀ t ∈ {t | ∃ R ∈ H.F.X, wH.IsCentredAt R ∧ ∃ f ∈ H.F.π R, t = wH.v f},
      t ≤ idealNorm S.F.X S.F.π w₀ := by
    rintro t ⟨R', hR'X, cR', f, hf, rfl⟩
    rw [ym.πeq _ hR'X] at hf
    change f ∈ Submodule.span R' _ at hf
    suffices h : f ∈ R' ∧ wH.v f ≤ idealNorm S.F.X S.F.π w₀ from h.2
    induction hf using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y', RY', hY', hle', hy', hm', rfl⟩ := hz
      obtain ⟨_, m, vv⟩ := exists_toFun_le_idealNorm hag hw' hov hRX c₀ hR'X cR' hY' hle' hm' hy'
      exact ⟨m, vv⟩
    | zero => exact ⟨zero_mem _, by rw [toFun_zero]; exact M0⟩
    | add a b _ _ ha hb =>
      exact ⟨add_mem ha.1 hb.1, (wH.add _ (cR'.1 ha.1) _ (cR'.1 hb.1)).trans (max_le ha.2 hb.2)⟩
    | smul r a _ ha =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨mul_mem r.2 ha.1, ?_⟩
      rw [wH.mul _ (cR'.1 r.2) _ (cR'.1 ha.1)]
      exact (mul_le_of_le_one_left (wH.nonneg _) (cR'.2 _ r.2).1).trans ha.2
  have sub : {t | ∃ R ∈ S.F.X, w₀.IsCentredAt R ∧ ∃ f ∈ S.F.π R, t = w₀.v f} ⊆
      {t | ∃ R ∈ H.F.X, wH.IsCentredAt R ∧ ∃ f ∈ H.F.π R, t = wH.v f} := by
    rintro t ⟨R1, hR1X, c1, f, hf, rfl⟩
    obtain ⟨x, hxX, cx⟩ := hcx
    obtain ⟨RY0, hY0, hle0, hR⟩ := (S.e.pts _).1 hR1X
    rw [hR, S.e.π_eq _ hY0 hle0] at hf
    obtain ⟨y, hyπ, rfl⟩ := hf
    obtain ⟨RY, hY, hle, hm⟩ := ym.dom x hxX
    have e := imageCenter_eq_of_mem_lifts hag hw' hov cx hY hle hm c1 hY0 hle0 hR
    subst e
    have hyR : (y : S.KY) ∈ RY := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.subset_of_isCoherentIdeal S.FY.var S.FY.idl hY hyπ
    obtain ⟨hx, -, -⟩ := hag y
    have hg := (hm ⟨y, hx⟩ hyR).1
    refine ⟨x, hxX, cx, ym.ρ ⟨y, hx⟩, ?_, (toFun_eq_of_mem_lifts hag hw' hov y ⟨y, hx⟩ rfl (cx.1 hg)).symm⟩
    rw [ym.πeq _ hxX]
    exact Submodule.subset_span ⟨⟨y, hx⟩, RY, hY, hle, hyπ, fun z hz => (hm z hz).1, rfl⟩
  have neX : {t | ∃ R ∈ S.F.X, w₀.IsCentredAt R ∧ ∃ f ∈ S.F.π R, t = w₀.v f}.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h2 := hwL.2
    unfold idealNorm at h2
    rw [hne, Real.sSup_empty] at h2
    exact (Real.exp_pos (-1)).ne h2
  apply le_antisymm
  · exact csSup_le (neX.mono sub) ub
  · exact csSup_le_csSup ⟨_, ub⟩ neX sub

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing
