import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.IdealNormValues
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageSubalgebra
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] {p e m : ℕ} {t : Fin m → Λ}
variable {S : EmbeddedPointData.{u} Λ p e t} {XT : BlowupTorsorTower S} {j : ℕ} {H : BundledBoundaryVariety.{u} Λ p t j}
variable {ym : EquivariantMapToProductAffineSpace S H} {xm : TowerGenericPoint XT H} {w₀ : LocalSeminorm Λ S.K} {w' : LocalSeminorm Λ (XT.KT j)} {wH : LocalSeminorm Λ H.K}

theorem exists_toFun_le_idealNorm (hag : AgreeOnGenericPoint ym xm) (hw' : w' ∈ XT.lifts j w₀) (hov : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PointOverResidue xm.η xm.ρ wH w')
    {R : Subalgebra Λ S.K} (hRX : R ∈ S.F.X) (c₀ : w₀.IsCentredAt R)
    {R' : Subalgebra Λ H.K} (hR'X : R' ∈ H.F.X) (cR' : wH.IsCentredAt R')
    {RY' : Subalgebra Λ S.KY} (hY' : RY' ∈ S.FY.X) (hle' : RY' ≤ ym.η)
    (hm' : ∀ y : ym.η, (y : S.KY) ∈ RY' → ym.ρ y ∈ R') {a : S.KY} (ha : a ∈ S.FY.π RY') :
    ∃ h : a ∈ ym.η, ym.ρ ⟨a, h⟩ ∈ R' ∧ wH.v (ym.ρ ⟨a, h⟩) ≤ idealNorm S.F.X S.F.π w₀ := by
  obtain ⟨RY0, hY0, hle0, hR⟩ := (S.e.pts _).1 hRX
  obtain ⟨RY, hY, hle, hm⟩ := ym.dom R' hR'X
  have e := imageCenter_eq_of_mem_lifts hag hw' hov cR' hY hle hm c₀ hY0 hle0 hR
  subst e
  obtain ⟨A', hA', hRA', hA'X⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.exists_isNormalAffineChart_of_mem S.FY.var hY'
  obtain ⟨Sg, -, hSgA, -, hSg⟩ := S.FY.idl A' hA' hA'X
  have hA'Q : A' ≤ ambientLocalRingOverBall ym xm w' := (NormalAffineChart.le_of_mem_spec hRA').trans (le_imageLocalRing_of_center hov cR' hle' hm')
  obtain ⟨R'', ⟨hR''A, hdom⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates (isLocalSubalgebra_imageLocalRing ym xm w') hA'Q
  obtain ⟨O, hO, hd⟩ := AwayLocalization.exists_isValuationSubalgebra_dominates (isLocalSubalgebra_imageLocalRing ym xm w')
  have e2 : R'' = RY := S.FY.var.2 _ (hA'X hR''A) _ hY O hO (NormalAffineChart.dominates_trans hd hdom)
    (NormalAffineChart.dominates_trans hd (imageLocalRing_dominates_of_mem_lifts hag hw' c₀ hY hle0 hR))
  have hRYA : RY ∈ spec A' := e2 ▸ hR''A
  have bdd := bddAbove_idealNormValues S.F w₀
  have M0 := idealNorm_nonneg S.F w₀
  rw [hSg RY' hRA'] at ha
  change a ∈ Submodule.span RY' Sg at ha
  induction ha using Submodule.span_induction with
  | mem s hs =>
    have hsA : s ∈ A' := hSgA hs
    have hsY' : s ∈ RY' := NormalAffineChart.le_of_mem_spec hRA' hsA
    have hsη : s ∈ ym.η := hle' hsY'
    have hsRY : s ∈ RY := NormalAffineChart.le_of_mem_spec hRYA hsA
    have hsπ : s ∈ S.FY.π RY := by rw [hSg RY hRYA]; exact Submodule.subset_span hs
    have hf : S.e.ρ ⟨s, hle0 hsRY⟩ ∈ S.F.π R := by
      rw [hR, S.e.π_eq _ hY hle0]; exact ⟨⟨s, hle0 hsRY⟩, hsπ, rfl⟩
    have hmR := hm' ⟨s, hsη⟩ hsY'
    refine ⟨hsη, hmR, ?_⟩
    rw [toFun_eq_of_mem_lifts hag hw' hov ⟨s, hle0 hsRY⟩ ⟨s, hsη⟩ rfl (cR'.1 hmR)]
    exact le_csSup bdd ⟨R, hRX, c₀, _, hf, rfl⟩
  | zero =>
    have e0 : (⟨0, zero_mem _⟩ : ym.η) = 0 := rfl
    refine ⟨zero_mem _, ?_, ?_⟩
    · rw [e0, map_zero]; exact zero_mem _
    · rw [e0, map_zero, toFun_zero]; exact M0
  | add a b _ _ ha hb =>
    obtain ⟨h1, m1, v1⟩ := ha
    obtain ⟨h2, m2, v2⟩ := hb
    have e0 : (⟨a + b, add_mem h1 h2⟩ : ym.η) = ⟨a, h1⟩ + ⟨b, h2⟩ := rfl
    refine ⟨add_mem h1 h2, ?_, ?_⟩
    · rw [e0, map_add]; exact add_mem m1 m2
    · rw [e0, map_add]; exact (wH.add _ (cR'.1 m1) _ (cR'.1 m2)).trans (max_le v1 v2)
  | smul r a _ ha =>
    have hr : (r : S.KY) ∈ ym.η := hle' r.2
    have es : r • a = (r : S.KY) * a := by rw [Subalgebra.smul_def, smul_eq_mul]
    obtain ⟨h1, m1, v1⟩ := ha
    have mr := hm' ⟨r, hr⟩ r.2
    rw [es]
    have e0 : (⟨(r : S.KY) * a, mul_mem hr h1⟩ : ym.η) = ⟨r, hr⟩ * ⟨a, h1⟩ := rfl
    refine ⟨mul_mem hr h1, ?_, ?_⟩
    · rw [e0, map_mul]; exact mul_mem mr m1
    · rw [e0, map_mul, wH.mul _ (cR'.1 mr) _ (cR'.1 m1)]
      exact (mul_le_of_le_one_left (wH.nonneg _) (cR'.2 _ mr).1).trans v1

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing
