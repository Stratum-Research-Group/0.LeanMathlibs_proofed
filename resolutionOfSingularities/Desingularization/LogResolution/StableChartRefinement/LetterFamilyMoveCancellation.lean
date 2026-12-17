import Desingularization.LogResolution.StableChartRefinement.LetterFamilyMoveComposition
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

theorem letterMove_familyMove_cancel (X : ChartTower p K a FF ℓA) (t : Fin n) (P0 : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hP6 : P0 ∈ X.Lev 6)
    (z σ : Fin X.e → Ω) (hz : ∀ i, ‖z i‖₊ ≤ X.ρ) (hσ : ∀ i, ‖σ i‖₊ ≤ X.ρ) :
    X.mΘ true σ (X.mΘ false σ (X.mφ false t (X.mΘ true z (X.mφ true t (X.mφ false t P0))))) =
      X.mφ false t (X.mΘ true z P0) := by
  have e0 := (X.m_inv P0 (pointLevel_subset_of_le X (by norm_num) hP6) false).2 t
  simp only [Bool.not_false] at e0
  rw [e0]
  have hZ1 : X.mΘ true z P0 ∈ X.Lev 5 := (X.m_lev 5 (by norm_num) P0 hP6).1 true z hz
  have hZ2 : X.mφ false t (X.mΘ true z P0) ∈ X.Lev 4 := (X.m_lev 4 (by norm_num) _ hZ1).2.1 false t
  have e1 := (X.m_inv _ (pointLevel_subset_of_le X (by norm_num) hZ2) false).1 σ hσ
  simp only [Bool.not_false] at e1
  exact e1

theorem letterMove_eq_comp_of_isClose (hB : IsLargeHahnField k Ω) (htr : IsSmall (adjoinTuple K a)) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedValuation X) (hT : ImageEqTransitionAtBasePoint Y) (hE : ExtendsOfClose X)
    (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹))
    (S : Subalgebra k Ω) (h1S : centerSubalgebraSupAdjoin X.C₁ a ≤ S) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (P : adjoinTuple K a →ₐ[k] Ω) (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖) (hPa : ∀ i, P ⟨a i, apply_mem_adjoinTuple i⟩ = a i)
    (z : Fin X.e → Ω) (hz : ∀ i, ‖z i‖₊ ≤ X.ρ) (hPz : IsGaussTuple (normValuation Ω) P z (fun _ => Y.ru⁻¹))
    (P0 W : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hP0 : P0 = P.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_adjoinTuple X)))
    (hk : X.Close P0 W) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ w, ‖j w‖ = ‖w‖) ∧
      X.mΘ true z W = ((j : Ω →ₐ[k] Ω).comp π).comp (Subalgebra.inclusion h1S) := by
  have hr : ∀ _ : Fin X.e, (0 : ℝ≥0) < Y.ru⁻¹ := fun _ => inv_pos.2 Y.ru_pos
  subst hP0
  obtain ⟨P₁, hP₁W, hP₁sg⟩ := hE P hP W hk
  have hP₁ := norm_apply_eq_of_norm_sub_lt hP hP₁sg
  have hcl := (X.close_def _ W).1 hk
  have hP₁a : ∀ i, P₁ ⟨a i, apply_mem_adjoinTuple i⟩ = a i := fun i => by
    rw [hP₁W ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩, hcl.2.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ rfl]
    exact hPa i
  obtain ⟨j₁, hj₁, hj₁P, hj₁z⟩ := exists_algEquiv_extend_of_isGaussTuple hB htr P₁ hP₁ (normalizedParameter Y) z _ hr hsG
    (isGaussTuple_of_sameGraded (P := P) hP₁sg hPz)
  have eW := algHom_eq_comp_inclusion_inclusion centerSubalgebraAdjoin_firstChart_le_secondChart (centerSubalgebraAdjoin_le_adjoinTuple X) P₁ W (fun f => hP₁W f)
  refine ⟨j₁, hj₁, ?_⟩
  rw [eW]
  exact letterMove_eq_comp_point hB ha Y hT S h1S π hπ P₁ hP₁ hP₁a j₁ hj₁ hj₁P z hj₁z hz

theorem algEquiv_refl_comp {A : Subalgebra k Ω} (π : A →ₐ[k] Ω) : ((AlgEquiv.refl : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp π = π :=
  AlgHom.ext fun _ => rfl

theorem norm_apply_toAlgEquiv_symm_eq (hB : IsLargeHahnField k Ω) (htr : IsSmall (adjoinTuple K a)) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedValuation X) (hT : ImageEqTransitionAtBasePoint Y) (hE : ExtendsOfClose X) (hsol : ExistsGenericInverseSolution Y)
    (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹)) (t : Fin n)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (q : centerSubalgebraSupAdjoin X.C₁ a) (f' : S) (hf' : (f' : Ω) = (FF t).g.symm q) :
    ‖π f'‖ = ‖π (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) q)‖ := by
  obtain ⟨σ, hσ0, hσρ, hσG⟩ := hsol t
  have hP6 := val_comp_mem_pointLevel_six hB ha X hS
  have hR5 : X.mφ false t (S.val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS))) ∈ X.Lev 5 :=
    (X.m_lev 5 (by norm_num) _ hP6).2.1 false t
  have hPsi := (X.psi_def S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) hS S.val (isCentredPoint_val_localHenselization hB ha X hS) t (normalizedParameter Y) σ id (fun _ => rfl)).2 hσ0
  have hk := X.close_k _ hR5 t (normalizedParameter Y) σ (nnnorm_normalizedParameter_le_radius Y) hσρ hPsi
  have hP₃ : ∀ x : adjoinTuple K a, ‖(((FF t).g.symm : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val x‖ = ‖(x : Ω)‖ :=
    fun x => ChartPointTower.IsometricLetterExtension.norm_toAlgEquiv_ite_symm_apply (FF t) false _
  have hP₃a : ∀ i, (((FF t).g.symm : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val ⟨a i, apply_mem_adjoinTuple i⟩ = a i :=
    fun i => ChartPointTower.IsometricLetterExtension.toAlgEquiv_ite_symm_apply_tuple (FF t) false i
  have eR0 := familyMove_val_eq_toAlgEquiv hB ha X hS false t
  obtain ⟨j₁, hj₁, hL⟩ := letterMove_eq_comp_of_isClose hB htr ha Y hT hE hsG S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) π hπ _ hP₃ hP₃a σ hσρ hσG _ _ eR0 hk
  have eP0 : S.val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS)) =
      ((adjoinTuple K a).val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X))).comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) := by
    rw [subalgebra_val_comp_inclusion, intermediateField_val_comp_inclusion, subalgebra_val_comp_inclusion]
  have hC := letterMove_eq_comp_point hB ha Y hT S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) π hπ (adjoinTuple K a).val (fun _ => rfl) (fun _ => rfl)
    AlgEquiv.refl (fun _ => rfl) (fun _ => rfl) (normalizedParameter Y) (fun _ => rfl) (nnnorm_normalizedParameter_le_radius Y)
  rw [← eP0, algEquiv_refl_comp] at hC
  have hch := letterMove_familyMove_cancel X t _ hP6 (normalizedParameter Y) σ (nnnorm_normalizedParameter_le_radius Y) hσρ
  rw [hL, hC] at hch
  have hmeq := X.mφ_eq S (centerSubalgebraAdjoin_firstChart_le_localHenselization X hS) hS π hπ.1 false t q f' hf'
  rw [← hch] at hmeq
  have hn := congrArg (fun z : Ω => ‖z‖) hmeq
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hj₁] at hn
  exact hn.symm

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
