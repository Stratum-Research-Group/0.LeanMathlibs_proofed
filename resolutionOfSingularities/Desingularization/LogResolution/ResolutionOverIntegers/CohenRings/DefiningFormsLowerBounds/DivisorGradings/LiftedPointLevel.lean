import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PreimageLocalSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerSncStructureDescent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LiftSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageSubalgebra
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {S : EmbeddedPointData.{u} Λ p e t} (XT : BlowupTorsorTower S)

theorem toFun_toLevelField_of_mem_lifts : ∀ (j : ℕ) {w₀ : LocalSeminorm Λ S.K} {w' : LocalSeminorm Λ (XT.KT j)}, w' ∈ XT.lifts j w₀ →
    ∀ f : S.K, w'.v (XT.toLevelField j f) = w₀.v f ∧ (XT.toLevelField j f ∈ w'.R ↔ f ∈ w₀.R)
  | 0, w₀, w', ⟨_, hR, hv⟩, f => by
    refine ⟨hv f, ?_⟩
    show XT.base f ∈ w'.R ↔ f ∈ w₀.R
    rw [hR]
    constructor
    · rintro ⟨g, hg, he⟩
      rwa [XT.base.injective he] at hg
    · intro hf
      exact ⟨f, hf, rfl⟩
  | j + 1, w₀, w', ⟨_, w'', hw'', hres, _⟩, f => by
    obtain ⟨ih1, ih2⟩ := toFun_toLevelField_of_mem_lifts j hw'' f
    have e : XT.toLevelField (j + 1) f = algebraMap (XT.KT j) (XT.KT (j + 1)) (XT.toLevelField j f) := rfl
    refine ⟨by rw [e, ← hres.2, ih1], ?_⟩
    rw [e, ← ih2, ← Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointLiftDescent.mem_comapBase_iff, ← hres.1]

theorem point_mem_level_of_mem_lifts : ∀ (j : ℕ) {w₀ : LocalSeminorm Λ S.K} {w' : LocalSeminorm Λ (XT.KT j)}, w' ∈ XT.lifts j w₀ → w'.R ∈ (XT.FX j).X
  | 0, _, _, h => h.1
  | _ + 1, _, _, h => h.1

end

section
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem localSeminorm_ext {L : Type u} [Field L] [Algebra Λ L] {w w' : LocalSeminorm Λ L} (hR : w.R = w'.R) (hv : w.v = w'.v) : w = w' := by
  cases w; cases w'; cases hR; cases hv; rfl

theorem eq_of_over_of_over {S : EmbeddedPointData.{u} Λ p e t} {XT : BlowupTorsorTower S} {j : ℕ} {H : BundledBoundaryVariety.{u} Λ p t j} (xm : TowerGenericPoint XT H)
    {w' : LocalSeminorm Λ (XT.KT j)} (hw' : w'.R ∈ (XT.FX j).X) {w1 w2 : LocalSeminorm Λ H.K} (h1 : w1.R ∈ H.F.X) (h2 : w2.R ∈ H.F.X)
    (o1 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PointOverResidue xm.η xm.ρ w1 w') (o2 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.PointOverResidue xm.η xm.ρ w2 w') : w1 = w2 := by
  obtain ⟨le1, im1, v1⟩ := o1
  obtain ⟨le2, im2, v2⟩ := o2
  have hl : IsLocalSubalgebra (preimage xm.η xm.ρ w'.R) := isLocalSubalgebra_preimage xm.ker (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.isLocalSubalgebra_of_mem (XT.FX j).var hw')
  obtain ⟨O, hO, hd⟩ := AwayLocalization.exists_isValuationSubalgebra_dominates hl
  have d1 := dominates_preimage xm.ker le1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.isLocalSubalgebra_of_mem H.F.var h1) im1
  have d2 := dominates_preimage xm.ker le2 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.isLocalSubalgebra_of_mem H.F.var h2) im2
  have hR : w1.R = w2.R :=
    H.F.var.2 _ h1 _ h2 O hO (NormalAffineChart.dominates_trans hd d1) (NormalAffineChart.dominates_trans hd d2)
  refine localSeminorm_ext hR (funext fun z => ?_)
  by_cases hz : z ∈ w1.R
  · have hz2 : z ∈ w2.R := hR ▸ hz
    rw [v1 ⟨z, le1 hz⟩ hz, v2 ⟨z, le2 hz2⟩ hz2]
  · have hz2 : z ∉ w2.R := hR ▸ hz
    rw [w1.junk z hz, w2.junk z hz2]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageLocalRing
