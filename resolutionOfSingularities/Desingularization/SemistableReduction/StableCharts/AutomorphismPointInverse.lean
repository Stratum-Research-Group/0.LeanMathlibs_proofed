import Desingularization.SemistableReduction.StableCharts.AutomorphismPoints
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismPoints
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem autPoint_actParameter [CompleteSpace Ω] [IsAlgClosed Ω] (Z : LaterGaussExtension Y) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (b : Bool) (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (hjs : ∀ i, j (s i) = s i) (P : TowerExtensions.Point Z)
    (hP : IsRestrictionOfSecondChartPoint X P.1) : autPoint Z j (TowerExtensions.actParameter Z b s P) = TowerExtensions.actParameter Z b s (autPoint Z j P) := by
  have h := comp_letterMove j hj P.1 hP b s hs
  have hsj : (fun i => j (s i)) = s := funext hjs
  rw [hsj] at h
  simp only [autPoint, TowerExtensions.actParameter]
  rw [h]

theorem autPoint_symm_mem_of_mem_autPoint [CompleteSpace Ω] [IsAlgClosed Ω] (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω))
    (hL : D.Lev = TowerExtensions.levelSet Z) (hT : D.Θ = TowerExtensions.actParameter Z true) (hTi : D.Θi = TowerExtensions.actParameter Z false) (hE : D.E1 = TowerExtensions.IsConjugateOfLaterIdentity Z)
    (hb : D.b1 = TowerExtensions.SameUnitBall Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (hjs : ∀ i, j (s i) = s i) (P P' : TowerExtensions.Point Z)
    (hP : IsRestrictionOfSecondChartPoint X P.1) (hP' : IsRestrictionOfSecondChartPoint X P'.1) (hE1 : TowerExtensions.IsConjugateOfLaterIdentity Z (TowerExtensions.actParameter Z true s (autPoint Z j P)))
    (hD : P' ∈ D.disc (autPoint Z j P) s) : autPoint Z j.symm P' ∈ D.disc P s := by
  have hsymm : ∀ i, j.symm (s i) = s i := fun i => by
    rw [AlgEquiv.symm_apply_eq]; exact (hjs i).symm
  have hnorm : ∀ z, ‖j.symm z‖ = ‖z‖ := fun z => by
    rw [← hj (j.symm z), AlgEquiv.apply_symm_apply]
  simp only [Desingularization.HenselianFunctions.TranslationDynamics.disc, hT, hTi, hb, Set.mem_image, Set.mem_setOf_eq] at hD ⊢
  obtain ⟨Q, hQ, rfl⟩ := hD
  have hQ6 : Q ∈ D.Lev 6 := D.b1_lev _ Q (hE ▸ hE1) (hb ▸ hQ)
  rw [hL] at hQ6
  have hQ2 : Q.1 ∈ X.Lev 2 := pointLevel_subset_of_le X (by norm_num) hQ6.1
  have hjP : IsRestrictionOfSecondChartPoint X (autPoint Z j P).1 := isRestrictionOfSecondChartPoint_comp X j hj P.1 hP
  refine ⟨autPoint Z j.symm Q, ?_, ?_⟩
  · have h1 := sameUnitBall_autPoint Z j.symm hnorm _ _ hQ
    rwa [autPoint_actParameter Z j.symm hnorm true s hs hsymm _ hjP, autPoint_symm_autPoint] at h1
  · have hP'' : IsRestrictionOfSecondChartPoint X (autPoint Z j.symm (TowerExtensions.actParameter Z false s Q)).1 :=
      isRestrictionOfSecondChartPoint_comp X j.symm hnorm _ hP'
    have hTQ : TowerExtensions.actParameter Z true s (TowerExtensions.actParameter Z false s Q) = Q := by
      have hm := (X.m_inv Q.1 hQ2 false).1 s hs
      simp only [Bool.not_false] at hm
      exact Prod.ext hm rfl
    have e1 := autPoint_actParameter Z j.symm hnorm true s hs hsymm _ hP'
    rw [hTQ] at e1
    rw [e1]
    have hL2 : (autPoint Z j.symm (TowerExtensions.actParameter Z false s Q)).1 ∈ X.Lev 2 :=
      pointLevel_subset_of_le X (by norm_num) (mem_pointLevel_six_of_isRestrictionOfSecondChartPoint X _ hP'')
    have hm := (X.m_inv _ hL2 true).1 s hs
    simp only [Bool.not_true] at hm
    exact Prod.ext hm rfl

end
end AutomorphismPoints
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
