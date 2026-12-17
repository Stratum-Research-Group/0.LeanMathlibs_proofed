import Desingularization.LogResolution.StableChartRefinement.MapPointByAutomorphism
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismAction
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem mapPointByAut_thetaMap [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (b : Bool) (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (hjs : ∀ i, j (s i) = s i) (P : ChartDynamics.Point Z)
    (hP : ExtendsToLargerChartRing X P.1) : mapPointByAut Z j (ChartDynamics.thetaMap Z b s P) = ChartDynamics.thetaMap Z b s (mapPointByAut Z j P) := by
  have e := comp_letterMove j hj P.1 hP b s hs
  have hs' : (fun i => j (s i)) = s := funext hjs
  rw [hs'] at e
  simp only [mapPointByAut, ChartDynamics.thetaMap]
  rw [e]

theorem mapPointByAut_symm_mem_disc_of_mem [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω))
    (hL : D.Lev = ChartDynamics.levelSet Z) (hT : D.Θ = ChartDynamics.thetaMap Z true) (hTi : D.Θi = ChartDynamics.thetaMap Z false) (hE : D.E1 = ChartDynamics.IsConjugateOverChartPoint Z)
    (hb : D.b1 = ChartDynamics.SameChartBall Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (hjs : ∀ i, j (s i) = s i) (P P' : ChartDynamics.Point Z)
    (hP : ExtendsToLargerChartRing X P.1) (hP' : ExtendsToLargerChartRing X P'.1) (hE1 : ChartDynamics.IsConjugateOverChartPoint Z (ChartDynamics.thetaMap Z true s (mapPointByAut Z j P)))
    (hD : P' ∈ D.disc (mapPointByAut Z j P) s) : mapPointByAut Z j.symm P' ∈ D.disc P s := by
  have hjs' : ∀ i, j.symm (s i) = s i := fun i => by
    rw [AlgEquiv.symm_apply_eq]; exact (hjs i).symm
  have hj' : ∀ z, ‖j.symm z‖ = ‖z‖ := fun z => by
    rw [← hj (j.symm z), AlgEquiv.apply_symm_apply]
  simp only [Desingularization.HenselianFunctions.TranslationDynamics.disc, hT, hTi, hb, Set.mem_image, Set.mem_setOf_eq] at hD ⊢
  obtain ⟨Q, hQ, rfl⟩ := hD
  have hQ6 : Q ∈ D.Lev 6 := D.b1_lev _ Q (hE ▸ hE1) (hb ▸ hQ)
  rw [hL] at hQ6
  have hQ2 : Q.1 ∈ X.Lev 2 := pointLevel_subset_pointLevel_of_le X (by norm_num) hQ6.1
  have hjP : ExtendsToLargerChartRing X (mapPointByAut Z j P).1 := extendsToLargerChartRing_comp X j hj P.1 hP
  refine ⟨mapPointByAut Z j.symm Q, ?_, ?_⟩
  · have h1 := sameChartBall_mapPointByAut Z j.symm hj' _ _ hQ
    rwa [mapPointByAut_thetaMap Z j.symm hj' true s hs hjs' _ hjP, mapPointByAut_symm_mapPointByAut] at h1
  · have hP'' : ExtendsToLargerChartRing X (mapPointByAut Z j.symm (ChartDynamics.thetaMap Z false s Q)).1 :=
      extendsToLargerChartRing_comp X j.symm hj' _ hP'
    have hTQ : ChartDynamics.thetaMap Z true s (ChartDynamics.thetaMap Z false s Q) = Q := by
      have hm := (X.m_inv Q.1 hQ2 false).1 s hs
      simp only [Bool.not_false] at hm
      exact Prod.ext hm rfl
    have e1 := mapPointByAut_thetaMap Z j.symm hj' true s hs hjs' _ hP'
    rw [hTQ] at e1
    rw [e1]
    have hL2 : (mapPointByAut Z j.symm (ChartDynamics.thetaMap Z false s Q)).1 ∈ X.Lev 2 :=
      pointLevel_subset_pointLevel_of_le X (by norm_num) (mem_pointLevel_six_of_extendsToLargerChartRing X _ hP'')
    have hm := (X.m_inv _ hL2 true).1 s hs
    simp only [Bool.not_true] at hm
    exact Prod.ext hm rfl

end
end AutomorphismAction
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
