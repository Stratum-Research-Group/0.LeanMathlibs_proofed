import Desingularization.LogResolution.StableChartRefinement.NormalizedParameterBounds
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem restrictToCenterSubring_eq_comp_restrictPoint (P : adjoinTuple K a →ₐ[k] Ω) (j : Ω ≃ₐ[k] Ω) (hjP : ∀ f : adjoinTuple K a, j f = P f) :
    restrictToCenterSubring X.C₂ (secondChart_centerRing_le_centerSubalgebraAdjoin X) (P.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X))) =
      ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (restrictPoint K.val (centerSubring X.C₂)) := by
  ext r
  show P ⟨((r : K) : Ω), _⟩ = j ((r : K) : Ω)
  rw [← hjP]

theorem letterMove_eq_comp_point (hB : IsLargeHahnField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (Y : PushedValuation X) (hT : ImageEqTransitionAtBasePoint Y)
    (S : Subalgebra k Ω) (h1S : centerSubalgebraSupAdjoin X.C₁ a ≤ S) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (P : adjoinTuple K a →ₐ[k] Ω) (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖) (hPa : ∀ i, P ⟨a i, apply_mem_adjoinTuple i⟩ = a i)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ w, ‖j w‖ = ‖w‖) (hjP : ∀ f : adjoinTuple K a, j f = P f)
    (z : Fin X.e → Ω) (hjz : ∀ i, j (normalizedParameter Y i) = z i) (hz : ∀ i, ‖z i‖₊ ≤ X.ρ) :
    X.mΘ true z ((P.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X))).comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart)) =
      ((j : Ω →ₐ[k] Ω).comp π).comp (Subalgebra.inclusion h1S) := by
  set π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω := P.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X)) with hπ₂def
  have hπ₂ : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π₂ := isCentredPoint_of_norm_eq hB ha X.C₂ π₂ (fun f => hP _)
  have hlev : π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) ∈ X.Lev 1 :=
    pointLevel_subset_of_le X (by norm_num) (X.lev_top centerSubalgebraAdjoin_firstChart_le_secondChart π₂ hπ₂)
  have hmeq := (X.mΘ_eq centerSubalgebraAdjoin_firstChart_le_secondChart (centerRing_firstChart_le_centerSubalgebraAdjoin X) (secondChart_centerRing_le_centerSubalgebraAdjoin X) π₂ hπ₂).1 true z hz
  rw [restrictToCenterSubring_eq_comp_restrictPoint P j hjP] at hmeq
  have hσ : (fun i => ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (restrictPoint K.val (centerSubring X.C₂)) X.ν₂ * z i) =
      ((j : Ω →ₐ[k] Ω) : Ω →+* Ω) ∘ (fun i => ((X.ν₂ : K) : Ω) * normalizedParameter Y i) := by
    funext i
    simp only [RingHom.comp_apply, Function.comp_apply, map_mul]
    rw [← hjz i]; rfl
  rw [hσ, ← comp_evalPoint] at hmeq
  apply algHom_ext_firstChart X
  · intro f hf
    have hfK : f ∈ K := mem_of_mem_centerRing X.C₁ hf
    let b : centerSubring X.C₁ := ⟨⟨f, hfK⟩, hf⟩
    have key := congrArg (fun φ : centerSubring X.C₁ →+* Ω => φ b) hmeq
    rw [secondPointMap_comp_isometry X true _ hj _ (isAdmissible_evalPoint_restrictPoint X _ (norm_secondScale_mul_normalizedParameter_le_one Y)) b] at key
    let f' : adjoinTuple K ![Y.u] := IntermediateField.inclusion le_sup_left ⟨f, hfK⟩
    rw [hT b f' rfl] at key
    have e1 : X.mΘ true z (π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart)) ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩ =
        restrictToCenterSubring X.C₁ (centerRing_firstChart_le_centerSubalgebraAdjoin X) (X.mΘ true z (π₂.comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart))) b := rfl
    rw [e1, key]
    show j (Y.Q f') = j (π ⟨f, h1S (centerRing_firstChart_le_centerSubalgebraAdjoin X hf)⟩)
    rw [hπ.2.1 f' ⟨f, h1S (centerRing_firstChart_le_centerSubalgebraAdjoin X hf)⟩ (centerRing_firstChart_le_secondChart X hf) rfl]
  · intro i
    have h1 := ((X.moves_apply_eq_of_mem_pointLevel_one _ hlev i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ rfl).1 true z hz)
    rw [h1]
    show P ⟨a i, _⟩ = j (π ⟨a i, h1S (apply_mem_centerSubalgebraAdjoin X.C₁ i)⟩)
    rw [hπ.2.2 i _ rfl, hjP ⟨a i, apply_mem_adjoinTuple i⟩, hPa]

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
