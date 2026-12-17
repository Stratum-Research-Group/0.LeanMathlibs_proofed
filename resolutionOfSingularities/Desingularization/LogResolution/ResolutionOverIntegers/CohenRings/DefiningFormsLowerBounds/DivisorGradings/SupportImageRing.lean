import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageSubalgebra
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] {p e m : ℕ} {t : Fin m → Λ}
variable {S : EmbeddedPointData.{u} Λ p e t} {XT : BlowupTorsorTower S} {j : ℕ} {H : BundledBoundaryVariety.{u} Λ p t j}
variable {ym : EquivariantMapToProductAffineSpace S H} {xm : TowerGenericPoint XT H} {w₀ : LocalSeminorm Λ S.K} {w' : LocalSeminorm Λ (XT.KT j)} {wH : LocalSeminorm Λ H.K}

theorem toFun_eq_of_mem_lifts (hag : AgreeOnGenericPoint ym xm) (hw' : w' ∈ XT.lifts j w₀) (hov : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PointOverResidue xm.η xm.ρ wH w') (y : S.e.η) (z : ym.η)
    (hz : (z : S.KY) = y) (hm : ym.ρ z ∈ wH.R) : wH.v (ym.ρ z) = w₀.v (S.e.ρ y) := by
  obtain ⟨hx, hy, he⟩ := hag y
  have : z = ⟨y, hx⟩ := Subtype.ext hz
  subst this
  rw [hov.2.2 ⟨_, hy⟩ hm, he, (toFun_toLevelField_of_mem_lifts XT j hw' _).1]

theorem imageCenter_eq_of_mem_lifts (hag : AgreeOnGenericPoint ym xm) (hw' : w' ∈ XT.lifts j w₀) (hov : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PointOverResidue xm.η xm.ρ wH w')
    {x : Subalgebra Λ H.K} (cx : wH.IsCentredAt x) {RY : Subalgebra Λ S.KY} (hY : RY ∈ S.FY.X) (hle : RY ≤ ym.η)
    (hm : ∀ z : ym.η, (z : S.KY) ∈ RY → ym.ρ z ∈ x ∧ (¬ IsUnitIn RY (z : S.KY) → ¬ IsUnitIn x (ym.ρ z)))
    {R₀ : Subalgebra Λ S.K} (c₀ : w₀.IsCentredAt R₀)
    {RY0 : Subalgebra Λ S.KY} (hY0 : RY0 ∈ S.FY.X) (hle0 : RY0 ≤ S.e.η) (hR₀ : R₀ = (RY0.comap S.e.η.val).map S.e.ρ) :
    RY = RY0 := by
  obtain ⟨O, hO, hd⟩ := AwayLocalization.exists_isValuationSubalgebra_dominates (isLocalSubalgebra_imageLocalRing ym xm w')
  exact S.FY.var.2 _ hY _ hY0 O hO (NormalAffineChart.dominates_trans hd (imageLocalRing_dominates_of_center hov cx hle hm))
    (NormalAffineChart.dominates_trans hd (imageLocalRing_dominates_of_mem_lifts hag hw' c₀ hY0 hle0 hR₀))

def ambientLocalRingOverSupport (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (w' : LocalSeminorm Λ (XT.KT j)) : Subalgebra Λ S.KY :=
  preimage ym.η ym.ρ (preimage xm.η xm.ρ w'.R)

theorem mem_supportImageRing (zz : ym.η) (hy : ym.ρ zz ∈ xm.η) (hb : xm.ρ ⟨_, hy⟩ ∈ w'.R) : (zz : S.KY) ∈ ambientLocalRingOverSupport ym xm w' :=
  mem_preimage_of_mem (x := zz) (mem_preimage_of_mem (x := ⟨_, hy⟩) hb)

theorem not_isUnitIn_supportImageRing (zz : ym.η) (hy : ym.ρ zz ∈ xm.η) (hb : xm.ρ ⟨_, hy⟩ ∈ w'.R) (h0 : w'.v (xm.ρ ⟨_, hy⟩) = 0) :
    ¬ IsUnitIn (ambientLocalRingOverSupport ym xm w') (zz : S.KY) :=
  not_isUnitIn_preimage (x := zz) (mem_supportImageRing zz hy hb) (not_isUnitIn_preimage (x := ⟨_, hy⟩) (mem_preimage_of_mem (x := ⟨_, hy⟩) hb) ((w'.supp _ hb).1 h0))

theorem imageSupport_eq_of_mem_lifts (hag : AgreeOnGenericPoint ym xm) (hw' : w' ∈ XT.lifts j w₀) (hov : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PointOverResidue xm.η xm.ρ wH w')
    (hw'R : w'.R ∈ (XT.FX j).X) {RY : Subalgebra Λ S.KY} (hY : RY ∈ S.FY.X) (hle : RY ≤ ym.η)
    (hm : ∀ z : ym.η, (z : S.KY) ∈ RY → ym.ρ z ∈ wH.R ∧ (¬ IsUnitIn RY (z : S.KY) → ¬ IsUnitIn wH.R (ym.ρ z)))
    {RY0 : Subalgebra Λ S.KY} (hY0 : RY0 ∈ S.FY.X) (hle0 : RY0 ≤ S.e.η)
    (hR₀ : w₀.R = (RY0.comap S.e.η.val).map S.e.ρ) : RY = RY0 := by
  have hl : IsLocalSubalgebra (ambientLocalRingOverSupport ym xm w') :=
    isLocalSubalgebra_preimage ym.ker (isLocalSubalgebra_preimage xm.ker (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.isLocalSubalgebra_of_mem (XT.FX j).var hw'R))
  obtain ⟨O, hO, hd⟩ := AwayLocalization.exists_isValuationSubalgebra_dominates hl
  have dH : Dominates (ambientLocalRingOverSupport ym xm w') RY := by
    have hin : ∀ z (hz : z ∈ RY), ∃ hy : ym.ρ ⟨z, hle hz⟩ ∈ xm.η, xm.ρ ⟨_, hy⟩ ∈ w'.R := by
      intro z hz
      have h1 := (hm ⟨z, hle hz⟩ hz).1
      exact ⟨hov.1 h1, by rw [hov.2.1]; exact Subalgebra.mem_map.2 ⟨⟨_, hov.1 h1⟩, h1, rfl⟩⟩
    refine ⟨fun z hz => ?_, ?_⟩
    · obtain ⟨hy, hb⟩ := hin z hz; exact mem_supportImageRing ⟨z, hle hz⟩ hy hb
    · rintro z ⟨hz, hn⟩
      obtain ⟨hy, hb⟩ := hin z hz
      refine ⟨mem_supportImageRing ⟨z, hle hz⟩ hy hb, not_isUnitIn_supportImageRing ⟨z, hle hz⟩ hy hb ?_⟩
      have h1 := hm ⟨z, hle hz⟩ hz
      rw [← hov.2.2 ⟨_, hy⟩ h1.1]
      exact (wH.supp _ h1.1).2 (h1.2 hn)
  have dX : Dominates (ambientLocalRingOverSupport ym xm w') RY0 := by
    have key : ∀ z (hz : z ∈ RY0), ∃ (hx : z ∈ ym.η) (hy : ym.ρ ⟨z, hx⟩ ∈ xm.η),
        xm.ρ ⟨_, hy⟩ = XT.toLevelField j (S.e.ρ ⟨z, hle0 hz⟩) ∧ S.e.ρ ⟨z, hle0 hz⟩ ∈ w₀.R := by
      intro z hz
      obtain ⟨hx, hy, he⟩ := hag ⟨z, hle0 hz⟩
      exact ⟨hx, hy, he, by rw [hR₀]; exact Subalgebra.mem_map.2 ⟨⟨z, hle0 hz⟩, hz, rfl⟩⟩
    refine ⟨fun z hz => ?_, ?_⟩
    · obtain ⟨hx, hy, he, hR⟩ := key z hz
      exact mem_supportImageRing ⟨z, hx⟩ hy (by rw [he, (toFun_toLevelField_of_mem_lifts XT j hw' _).2]; exact hR)
    · rintro z ⟨hz, hn⟩
      obtain ⟨hx, hy, he, hR⟩ := key z hz
      have hb : xm.ρ ⟨_, hy⟩ ∈ w'.R := by rw [he, (toFun_toLevelField_of_mem_lifts XT j hw' _).2]; exact hR
      refine ⟨mem_supportImageRing ⟨z, hx⟩ hy hb, not_isUnitIn_supportImageRing ⟨z, hx⟩ hy hb ?_⟩
      rw [he, (toFun_toLevelField_of_mem_lifts XT j hw' _).1]
      refine (w₀.supp _ hR).2 fun hu => hn ?_
      rw [hR₀] at hu
      exact isUnitIn_of_isUnitIn_map S.e.ker hle0 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.isLocalSubalgebra_of_mem S.FY.var hY0) _ hz hu
  exact S.FY.var.2 _ hY _ hY0 O hO (NormalAffineChart.dominates_trans hd dH) (NormalAffineChart.dominates_trans hd dX)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing
