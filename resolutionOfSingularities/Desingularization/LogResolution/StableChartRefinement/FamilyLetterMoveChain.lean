import Desingularization.LogResolution.StableChartRefinement.LocalHenselizationOfCharts
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem subalgebra_val_comp_inclusion {A B : Subalgebra k Ω} (h : A ≤ B) : B.val.comp (Subalgebra.inclusion h) = A.val :=
  AlgHom.ext fun _ => rfl

theorem intermediateField_val_comp_inclusion {A : Subalgebra k Ω} {L : IntermediateField k Ω} (h : A ≤ L.toSubalgebra) :
    L.val.comp (Subalgebra.inclusion h) = A.val :=
  AlgHom.ext fun _ => rfl

theorem algHom_eq_comp_inclusion_inclusion {A B : Subalgebra k Ω} {L : IntermediateField k Ω} (hAB : A ≤ B) (hBL : B ≤ L.toSubalgebra)
    (P : L →ₐ[k] Ω) (W : A →ₐ[k] Ω) (h : ∀ f : A, P ⟨f, hBL (hAB f.2)⟩ = W f) :
    W = (P.comp (Subalgebra.inclusion hBL)).comp (Subalgebra.inclusion hAB) :=
  AlgHom.ext fun f => (h f).symm

theorem val_comp_mem_pointLevel_six (hB : IsLargeHahnField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ChartTower p K a FF ℓA) {S : Subalgebra k Ω}
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) :
    S.val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS)) ∈ X.Lev 6 := by
  have h := X.lev_top centerSubalgebraAdjoin_firstChart_le_secondChart (centerSubalgebraSupAdjoin X.C₂ a).val (isCentredPoint_of_norm_eq hB ha X.C₂ _ (fun _ => rfl))
  rw [subalgebra_val_comp_inclusion] at h
  rw [subalgebra_val_comp_inclusion]; exact h

theorem norm_apply_eq_of_norm_sub_lt {L : IntermediateField k Ω} {P Q : L →ₐ[k] Ω} (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖)
    (h : ∀ x : L, x ≠ 0 → ‖Q x - P x‖ < ‖P x‖) : ∀ x, ‖Q x‖ = ‖(x : Ω)‖ := by
  have hsg : Desingularization.AbsorbingWords.SameGraded P Q := h
  intro x; rw [hsg.norm_eq, hP]

theorem familyMove_letterMove_chain_eq (X : ChartTower p K a FF ℓA) (t : Fin n) (P0 : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hP6 : P0 ∈ X.Lev 6)
    (s z : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (hz : ∀ i, ‖z i‖₊ ≤ X.ρ) :
    X.mφ true t (X.mΘ true z (X.mΘ false z (X.mφ false t (X.mΘ true s (X.mφ true t P0))))) =
      X.mΘ true s (X.mφ true t P0) := by
  have hZ1 : X.mφ true t P0 ∈ X.Lev 5 := (X.m_lev 5 (by norm_num) P0 hP6).2.1 true t
  have hZ2 : X.mΘ true s (X.mφ true t P0) ∈ X.Lev 4 := (X.m_lev 4 (by norm_num) _ hZ1).1 true s hs
  have hZ3 : X.mφ false t (X.mΘ true s (X.mφ true t P0)) ∈ X.Lev 3 := (X.m_lev 3 (by norm_num) _ hZ2).2.1 false t
  have e1 := (X.m_inv _ (pointLevel_subset_of_le X (by norm_num) hZ3) false).1 z hz
  have e2 := (X.m_inv _ (pointLevel_subset_of_le X (by norm_num) hZ2) false).2 t
  simp only [Bool.not_false] at e1 e2
  rw [e1]; exact e2

theorem letterMove_normalizedParameter_eq_comp_of_isClose (hB : IsLargeHahnField k Ω) (htr : IsSmall (adjoinTuple K a)) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedValuation X) (hT : ImageEqTransitionAtBasePoint Y) (hE : ExtendsOfClose X)
    (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹))
    (S : Subalgebra k Ω) (h1S : centerSubalgebraSupAdjoin X.C₁ a ≤ S) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (P0 W : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hP0 : P0 = ((adjoinTuple K a).val).comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_adjoinTuple X)))
    (hk : X.Close P0 W) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ w, ‖j w‖ = ‖w‖) ∧
      X.mΘ true (normalizedParameter Y) W = ((j : Ω →ₐ[k] Ω).comp π).comp (Subalgebra.inclusion h1S) := by
  have hr : ∀ _ : Fin X.e, (0 : ℝ≥0) < Y.ru⁻¹ := fun _ => inv_pos.2 Y.ru_pos
  subst hP0
  obtain ⟨P₁, hP₁W, hP₁sg⟩ := hE (adjoinTuple K a).val (fun _ => rfl) W hk
  have hP₁ := norm_apply_eq_of_norm_sub_lt (fun _ => rfl) hP₁sg
  have hcl := (X.close_def _ W).1 hk
  have hP₁a : ∀ i, P₁ ⟨a i, apply_mem_adjoinTuple i⟩ = a i := fun i => by
    rw [hP₁W ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩, hcl.2.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ rfl]; rfl
  obtain ⟨j₁, hj₁, hj₁P, hj₁z⟩ := exists_algEquiv_extend_of_isGaussTuple hB htr P₁ hP₁ (normalizedParameter Y) (normalizedParameter Y) _ hr hsG
    (isGaussTuple_of_sameGraded (P := (adjoinTuple K a).val) hP₁sg hsG)
  have eW := algHom_eq_comp_inclusion_inclusion centerSubalgebraAdjoin_firstChart_le_secondChart (centerSubalgebraAdjoin_le_adjoinTuple X) P₁ W (fun f => hP₁W f)
  refine ⟨j₁, hj₁, ?_⟩
  rw [eW]
  exact letterMove_eq_comp_point hB ha Y hT S h1S π hπ P₁ hP₁ hP₁a j₁ hj₁ hj₁P (normalizedParameter Y) hj₁z (nnnorm_normalizedParameter_le_radius Y)

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
