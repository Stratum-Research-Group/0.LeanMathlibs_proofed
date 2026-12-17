import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.EvaluationAgreeingOnSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.IdealNormConstantOfPolydiscLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem existsPolydiscLiftAgreeingOnBase_of_agreeingOnSubalgebra (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ)
    (hBΛ : ChartAxioms Λ) (hE : ExistsPolydiscLiftAgreeingOnSubalgebra V Λ kb hB) : ExistsPolydiscLiftAgreeingOnBase V Λ kb hB := by
  intro hAC K Kh Kb _ _ _ _ _ _ _ _ _ jj r F T ι X Th r₀ D zc x γ hD hzc hprod hr₀ hx hα hTh
  obtain ⟨I, hI, hE'⟩ := hE hAC K Kh Kb jj r F T ι X Th r₀ D zc x γ hD hzc hprod hr₀ hx hα hTh
  refine ⟨I, hI, fun P Q j j' hP hQ hQR hpoly => ?_⟩
  obtain ⟨P'', j'', hP'', hP''R, hpoly'', hξ, hag⟩ := hE' P Q j j' hP hQ hQR hpoly
  obtain ⟨h1, h2⟩ := UntiltFieldNorm.support_iff_and_eval_heq_of_agree_on_subalgebra V hBΛ hprod hP''R hQR hξ hag
  exact ⟨P'', j'', hP'', hP''R, hpoly'', hξ, h1, h2⟩

theorem idealNormConstantOnPolydisc_of_liftAgreeingOnSubalgebra (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ)
    (hBΛ : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hPF : ValuativePointProperties Λ) (hE : ExistsPolydiscLiftAgreeingOnSubalgebra V Λ kb hB) :
    IdealNormConstantOnPolydisc V Λ kb hB :=
  idealNormConstantOnPolydisc_of_existsPolydiscLift V Λ kb hB hBΛ hVa hId hPF (existsPolydiscLiftAgreeingOnBase_of_agreeingOnSubalgebra V Λ kb hB hBΛ hE)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
