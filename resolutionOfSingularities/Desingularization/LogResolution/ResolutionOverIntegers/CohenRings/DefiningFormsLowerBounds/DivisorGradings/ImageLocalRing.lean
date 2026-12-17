import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftedPointLevel
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageSubalgebra
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] {p e m : ℕ} {t : Fin m → Λ}
variable {S : EmbeddedPointData.{u} Λ p e t} {XT : BlowupTorsorTower S} {j : ℕ} {H : BundledBoundaryVariety.{u} Λ p t j}

def AgreeOnGenericPoint (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) : Prop :=
  ∀ x : S.e.η, ∃ hx : (x : S.KY) ∈ ym.η, ∃ hy : ym.ρ ⟨x, hx⟩ ∈ xm.η, xm.ρ ⟨_, hy⟩ = XT.toLevelField j (S.e.ρ x)

def ambientLocalRingOverBall (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (w' : LocalSeminorm Λ (XT.KT j)) : Subalgebra Λ S.KY :=
  preimage ym.η ym.ρ (preimage xm.η xm.ρ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.unitBall w'))

theorem isLocalSubalgebra_imageLocalRing (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (w' : LocalSeminorm Λ (XT.KT j)) : IsLocalSubalgebra (ambientLocalRingOverBall ym xm w') :=
  isLocalSubalgebra_preimage ym.ker (isLocalSubalgebra_preimage xm.ker (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.isLocalSubalgebra_unitBall w'))

theorem not_isUnitIn_ball_of_lt_one {L : Type u} [Field L] [Algebra Λ L] {w : LocalSeminorm Λ L} {g : L} (hg : g ∈ w.R) (hlt : w.v g < 1) :
    ¬ IsUnitIn (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.unitBall w) g := by
  rintro ⟨-, h0, hi⟩
  obtain ⟨hi1, hi2⟩ := hi
  have := w.mul g hg g⁻¹ hi1
  rw [mul_inv_cancel₀ h0, w.one] at this
  nlinarith [w.nonneg g, w.nonneg g⁻¹]

theorem mem_imageLocalRing (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (w' : LocalSeminorm Λ (XT.KT j)) (zz : ym.η) (hy : ym.ρ zz ∈ xm.η)
    (hb : xm.ρ ⟨_, hy⟩ ∈ w'.R) (hv : w'.v (xm.ρ ⟨_, hy⟩) ≤ 1) : (zz : S.KY) ∈ ambientLocalRingOverBall ym xm w' :=
  mem_preimage_of_mem (x := zz) (mem_preimage_of_mem (x := ⟨_, hy⟩) (show xm.ρ ⟨_, hy⟩ ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.unitBall w' from ⟨hb, hv⟩))

theorem not_isUnitIn_imageLocalRing (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (w' : LocalSeminorm Λ (XT.KT j)) (zz : ym.η) (hy : ym.ρ zz ∈ xm.η)
    (hb : xm.ρ ⟨_, hy⟩ ∈ w'.R) (hlt : w'.v (xm.ρ ⟨_, hy⟩) < 1) : ¬ IsUnitIn (ambientLocalRingOverBall ym xm w') (zz : S.KY) :=
  not_isUnitIn_preimage (x := zz) (mem_imageLocalRing ym xm w' zz hy hb hlt.le)
    (not_isUnitIn_preimage (x := ⟨_, hy⟩) (mem_preimage_of_mem (x := ⟨_, hy⟩) (show xm.ρ ⟨_, hy⟩ ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.unitBall w' from ⟨hb, hlt.le⟩))
      (not_isUnitIn_ball_of_lt_one hb hlt))

variable {ym : EquivariantMapToProductAffineSpace S H} {xm : TowerGenericPoint XT H} {w₀ : LocalSeminorm Λ S.K} {w' : LocalSeminorm Λ (XT.KT j)} {wH : LocalSeminorm Λ H.K}

theorem imageLocalRing_dominates_of_mem_lifts (hag : AgreeOnGenericPoint ym xm) (hw' : w' ∈ XT.lifts j w₀) {R₀ : Subalgebra Λ S.K} (c₀ : w₀.IsCentredAt R₀)
    {RY0 : Subalgebra Λ S.KY} (hY0 : RY0 ∈ S.FY.X) (hle : RY0 ≤ S.e.η) (hR₀ : R₀ = (RY0.comap S.e.η.val).map S.e.ρ) :
    Dominates (ambientLocalRingOverBall ym xm w') RY0 := by
  have key : ∀ z (hz : z ∈ RY0), ∃ (zz : ym.η) (hy : ym.ρ zz ∈ xm.η), (zz : S.KY) = z ∧ S.e.ρ ⟨z, hle hz⟩ ∈ R₀ ∧
      xm.ρ ⟨_, hy⟩ = XT.toLevelField j (S.e.ρ ⟨z, hle hz⟩) := by
    intro z hz
    obtain ⟨hx, hy, he⟩ := hag ⟨z, hle hz⟩
    exact ⟨⟨z, hx⟩, hy, rfl, by rw [hR₀]; exact Subalgebra.mem_map.2 ⟨⟨z, hle hz⟩, hz, rfl⟩, he⟩
  have hmem : ∀ z ∈ RY0, z ∈ ambientLocalRingOverBall ym xm w' := by
    intro z hz
    obtain ⟨zz, hy, rfl, hR, he⟩ := key z hz
    have lv := toFun_toLevelField_of_mem_lifts XT j hw' (S.e.ρ ⟨_, hle hz⟩)
    refine mem_imageLocalRing ym xm w' zz hy ?_ ?_
    · rw [he, lv.2]; exact c₀.1 hR
    · rw [he, lv.1]; exact (c₀.2 _ hR).1
  refine ⟨hmem, ?_⟩
  rintro z ⟨hz, hn⟩
  refine ⟨hmem z hz, ?_⟩
  obtain ⟨zz, hy, rfl, hR, he⟩ := key _ hz
  have lv := toFun_toLevelField_of_mem_lifts XT j hw' (S.e.ρ ⟨_, hle hz⟩)
  have hn' : ¬ IsUnitIn R₀ (S.e.ρ ⟨_, hle hz⟩) := by
    intro hu; rw [hR₀] at hu
    exact hn (isUnitIn_of_isUnitIn_map S.e.ker hle (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.isLocalSubalgebra_of_mem S.FY.var hY0) _ hz hu)
  refine not_isUnitIn_imageLocalRing ym xm w' zz hy ?_ ?_
  · rw [he, lv.2]; exact c₀.1 hR
  · rw [he, lv.1]; exact (c₀.2 _ hR).2.2 hn'

theorem le_imageLocalRing_of_center (hov : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PointOverResidue xm.η xm.ρ wH w') {x : Subalgebra Λ H.K} (cx : wH.IsCentredAt x) {RY : Subalgebra Λ S.KY}
    (hle : RY ≤ ym.η) (hm : ∀ z : ym.η, (z : S.KY) ∈ RY → ym.ρ z ∈ x) : RY ≤ ambientLocalRingOverBall ym xm w' := by
  intro z hz
  have h1 : ym.ρ ⟨z, hle hz⟩ ∈ wH.R := cx.1 (hm _ hz)
  refine mem_imageLocalRing ym xm w' ⟨z, hle hz⟩ (hov.1 h1) ?_ ?_
  · rw [hov.2.1]; exact Subalgebra.mem_map.2 ⟨⟨_, hov.1 h1⟩, h1, rfl⟩
  · rw [← hov.2.2 ⟨_, hov.1 h1⟩ h1]; exact (cx.2 _ (hm _ hz)).1

theorem imageLocalRing_dominates_of_center (hov : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PointOverResidue xm.η xm.ρ wH w') {x : Subalgebra Λ H.K} (cx : wH.IsCentredAt x) {RY : Subalgebra Λ S.KY}
    (hle : RY ≤ ym.η) (hm : ∀ z : ym.η, (z : S.KY) ∈ RY → ym.ρ z ∈ x ∧ (¬ IsUnitIn RY (z : S.KY) → ¬ IsUnitIn x (ym.ρ z))) :
    Dominates (ambientLocalRingOverBall ym xm w') RY := by
  have hsub := le_imageLocalRing_of_center hov cx hle fun z hz => (hm z hz).1
  refine ⟨hsub, ?_⟩
  rintro z ⟨hz, hn⟩
  refine ⟨hsub hz, ?_⟩
  have h0 := (hm ⟨z, hle hz⟩ hz)
  have h1 : ym.ρ ⟨z, hle hz⟩ ∈ wH.R := cx.1 h0.1
  refine not_isUnitIn_imageLocalRing ym xm w' ⟨z, hle hz⟩ (hov.1 h1) ?_ ?_
  · rw [hov.2.1]; exact Subalgebra.mem_map.2 ⟨⟨_, hov.1 h1⟩, h1, rfl⟩
  · rw [← hov.2.2 ⟨_, hov.1 h1⟩ h1]; exact (cx.2 _ h0.1).2.2 (h0.2 hn)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing
