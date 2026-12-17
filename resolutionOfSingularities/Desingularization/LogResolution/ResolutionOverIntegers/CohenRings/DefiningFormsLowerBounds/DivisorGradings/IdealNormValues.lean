import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SupportImageRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageSubalgebra
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] {p e m : ℕ} {t : Fin m → Λ}
variable {S : EmbeddedPointData.{u} Λ p e t} {XT : BlowupTorsorTower S} {j : ℕ} {H : BundledBoundaryVariety.{u} Λ p t j}
variable {ym : EquivariantMapToProductAffineSpace S H} {xm : TowerGenericPoint XT H} {w₀ : LocalSeminorm Λ S.K} {w' : LocalSeminorm Λ (XT.KT j)} {wH : LocalSeminorm Λ H.K}

theorem one_mem_boundaryIdeal_of_mem_lifts (hag : AgreeOnGenericPoint ym xm) (hw' : w' ∈ XT.lifts j w₀) (hov : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PointOverResidue xm.η xm.ρ wH w') (hwH : wH.R ∈ H.F.X)
    (hw₀ : w₀.R ∈ S.F.X) (h1 : (1 : S.K) ∈ S.F.π w₀.R) : (1 : H.K) ∈ H.F.π wH.R := by
  obtain ⟨RY1, hY1, hle1, hm1⟩ := ym.dom wH.R hwH
  obtain ⟨RYw, hYw, hlew, hRw⟩ := (S.e.pts _).1 hw₀
  have e := imageSupport_eq_of_mem_lifts hag hw' hov (point_mem_level_of_mem_lifts XT j hw') hY1 hle1 hm1 hYw hlew hRw
  subst e
  rw [hRw, S.e.π_eq _ hYw hlew] at h1
  obtain ⟨y, hyπ, hy1⟩ := h1
  have hyR : (y : S.KY) ∈ RY1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.subset_of_isCoherentIdeal S.FY.var S.FY.idl hYw hyπ
  obtain ⟨hx, -, -⟩ := hag y
  have hg := (hm1 ⟨y, hx⟩ hyR).1
  have hv : wH.v (ym.ρ ⟨y, hx⟩) = 1 := by rw [toFun_eq_of_mem_lifts hag hw' hov y ⟨y, hx⟩ rfl hg, hy1, w₀.one]
  have hu : IsUnitIn wH.R (ym.ρ ⟨y, hx⟩) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.isUnitIn_point_of_toFun_ne_zero hg (by rw [hv]; exact one_ne_zero)
  rw [ym.πeq _ hwH]
  have hs : ym.ρ ⟨y, hx⟩ ∈ Submodule.span wH.R {z | ∃ x : ym.η, ∃ RY ∈ S.FY.X, RY ≤ ym.η ∧
      (x : S.KY) ∈ S.FY.π RY ∧ (∀ y : ym.η, (y : S.KY) ∈ RY → ym.ρ y ∈ wH.R) ∧ z = ym.ρ x} :=
    Submodule.subset_span ⟨⟨y, hx⟩, RY1, hY1, hle1, hyπ, fun y hy => (hm1 y hy).1, rfl⟩
  have := Submodule.smul_mem _ (⟨(ym.ρ ⟨y, hx⟩)⁻¹, hu.2.2⟩ : wH.R) hs
  rw [Subalgebra.smul_def, smul_eq_mul] at this
  show (1 : H.K) ∈ Submodule.span _ _
  simpa [inv_mul_cancel₀ hu.2.1] using this

theorem bddAbove_idealNormValues {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {i : ℕ} (F : EquivariantBoundaryVariety k K i)
    (w : LocalSeminorm k K) : BddAbove {t | ∃ R ∈ F.X, w.IsCentredAt R ∧ ∃ f ∈ F.π R, t = w.v f} := by
  refine ⟨1, ?_⟩
  rintro t ⟨R, hR, c, f, hf, rfl⟩
  exact (c.2 f (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.subset_of_isCoherentIdeal F.var F.idl hR hf)).1

theorem idealNorm_nonneg {k K : Type u} [CommRing k] [Field K] [Algebra k K] {i : ℕ} (F : EquivariantBoundaryVariety k K i) (w : LocalSeminorm k K) :
    0 ≤ idealNorm F.X F.π w :=
  Real.sSup_nonneg fun _ ⟨_, _, _, f, _, ht⟩ => ht ▸ w.nonneg f

theorem toFun_zero {L : Type u} [Field L] [Algebra Λ L] (w : LocalSeminorm Λ L) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).2 fun h => h.2.1 rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing
