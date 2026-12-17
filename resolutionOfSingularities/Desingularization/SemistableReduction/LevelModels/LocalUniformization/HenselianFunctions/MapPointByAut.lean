import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AutomorphismActionOnPoints
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace PointsUnderAutomorphisms
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem mapPointByAut_theta [CompleteSpace Ω] [IsAlgClosed Ω] (Z : LaterGaussExtension Y) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (b : Bool) (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (hjs : ∀ i, j (s i) = s i) (P : BallDynamics.ChartPoint Z)
    (hP : IsRestrictionOfPoint X P.1) : mapPointByAut Z j (BallDynamics.theta Z b s P) = BallDynamics.theta Z b s (mapPointByAut Z j P) := by
  have e := aut_comp_letterMove j hj P.1 hP b s hs
  have hs' : (fun i => j (s i)) = s := funext hjs
  rw [hs'] at e
  simp only [mapPointByAut, BallDynamics.theta]
  rw [e]

theorem mapPointByAut_symm_mem_domain [CompleteSpace Ω] [IsAlgClosed Ω] (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω))
    (hL : D.Lev = BallDynamics.level Z) (hT : D.Θ = BallDynamics.theta Z true) (hTi : D.Θi = BallDynamics.theta Z false) (hE : D.E1 = BallDynamics.IsConjugateOverGenericPoint Z)
    (hb : D.b1 = BallDynamics.SameUnitBall Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (hjs : ∀ i, j (s i) = s i) (P P' : BallDynamics.ChartPoint Z)
    (hP : IsRestrictionOfPoint X P.1) (hP' : IsRestrictionOfPoint X P'.1) (hE1 : BallDynamics.IsConjugateOverGenericPoint Z (BallDynamics.theta Z true s (mapPointByAut Z j P)))
    (hD : P' ∈ D.domain (mapPointByAut Z j P) s) : mapPointByAut Z j.symm P' ∈ D.domain P s := by
  have hjs' : ∀ i, j.symm (s i) = s i := fun i => by
    rw [AlgEquiv.symm_apply_eq]; exact (hjs i).symm
  have hj' : ∀ z, ‖j.symm z‖ = ‖z‖ := fun z => by
    rw [← hj (j.symm z), AlgEquiv.apply_symm_apply]
  simp only [ThetaDynamics.domain, hT, hTi, hb, Set.mem_image, Set.mem_setOf_eq] at hD ⊢
  obtain ⟨Q, hQ, rfl⟩ := hD
  have hQ6 : Q ∈ D.Lev 6 := D.b1_lev _ Q (hE ▸ hE1) (hb ▸ hQ)
  rw [hL] at hQ6
  have hQ2 : Q.1 ∈ X.Lev 2 := level_subset_of_le X (by norm_num) hQ6.1
  have hjP : IsRestrictionOfPoint X (mapPointByAut Z j P).1 := isRestrictionOfPoint_aut_comp X j hj P.1 hP
  refine ⟨mapPointByAut Z j.symm Q, ?_, ?_⟩
  · have h1 := sameUnitBall_mapPointByAut Z j.symm hj' _ _ hQ
    rwa [mapPointByAut_theta Z j.symm hj' true s hs hjs' _ hjP, mapPointByAut_symm_mapPointByAut] at h1
  · have hP'' : IsRestrictionOfPoint X (mapPointByAut Z j.symm (BallDynamics.theta Z false s Q)).1 :=
      isRestrictionOfPoint_aut_comp X j.symm hj' _ hP'
    have hTQ : BallDynamics.theta Z true s (BallDynamics.theta Z false s Q) = Q := by
      have hm := (X.m_inv Q.1 hQ2 false).1 s hs
      simp only [Bool.not_false] at hm
      exact Prod.ext hm rfl
    have e1 := mapPointByAut_theta Z j.symm hj' true s hs hjs' _ hP'
    rw [hTQ] at e1
    rw [e1]
    have hL2 : (mapPointByAut Z j.symm (BallDynamics.theta Z false s Q)).1 ∈ X.Lev 2 :=
      level_subset_of_le X (by norm_num) (mem_level_six_of_isRestrictionOfPoint X _ hP'')
    have hm := (X.m_inv _ hL2 true).1 s hs
    simp only [Bool.not_true] at hm
    exact Prod.ext hm rfl

end
end PointsUnderAutomorphisms
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
