import Desingularization.SemistableReduction.StableCharts.ProductChartRingHenselization
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.EquivariantActions.ShiftAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem val_comp_inclusion {A B : Subalgebra k Ω} (h : A ≤ B) : B.val.comp (Subalgebra.inclusion h) = A.val :=
  AlgHom.ext fun _ => rfl

theorem intermediateField_val_comp_inclusion {A : Subalgebra k Ω} {L : IntermediateField k Ω} (h : A ≤ L.toSubalgebra) :
    L.val.comp (Subalgebra.inclusion h) = A.val :=
  AlgHom.ext fun _ => rfl

theorem eq_comp_inclusion_comp_inclusion {A B : Subalgebra k Ω} {L : IntermediateField k Ω} (hAB : A ≤ B) (hBL : B ≤ L.toSubalgebra)
    (P : L →ₐ[k] Ω) (W : A →ₐ[k] Ω) (h : ∀ f : A, P ⟨f, hBL (hAB f.2)⟩ = W f) :
    W = (P.comp (Subalgebra.inclusion hBL)).comp (Subalgebra.inclusion hAB) :=
  AlgHom.ext fun f => (h f).symm

theorem val_mem_pointLevel_six (hB : LargeField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ChartTowerData p K a FF ℓA) {S : Subalgebra k Ω}
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a)) :
    S.val.comp (Subalgebra.inclusion (productChartRing_firstChart_le_localHenselization X hS)) ∈ X.Lev 6 := by
  have h := X.lev_top productChartRing_firstChart_le_secondChart (productChartRing X.C₂ a).val (isCentredPoint_of_norm_apply_eq hB ha X.C₂ _ (fun _ => rfl))
  rw [val_comp_inclusion] at h
  rw [val_comp_inclusion]; exact h

theorem norm_apply_eq_of_norm_sub_lt {L : IntermediateField k Ω} {P Q : L →ₐ[k] Ω} (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖)
    (h : ∀ x : L, x ≠ 0 → ‖Q x - P x‖ < ‖P x‖) : ∀ x, ‖Q x‖ = ‖(x : Ω)‖ := by
  have hsg : Desingularization.AbsorbingWords.SameGraded P Q := h
  intro x; rw [hsg.norm_eq, hP]

theorem familyMove_letterMove_cancel (X : ChartTowerData p K a FF ℓA) (t : Fin n) (P0 : productChartRing X.C₁ a →ₐ[k] Ω) (hP6 : P0 ∈ X.Lev 6)
    (s z : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (hz : ∀ i, ‖z i‖₊ ≤ X.ρ) :
    X.mφ true t (X.mΘ true z (X.mΘ false z (X.mφ false t (X.mΘ true s (X.mφ true t P0))))) =
      X.mΘ true s (X.mφ true t P0) := by
  have hZ1 : X.mφ true t P0 ∈ X.Lev 5 := (X.m_lev 5 (by norm_num) P0 hP6).2.1 true t
  have hZ2 : X.mΘ true s (X.mφ true t P0) ∈ X.Lev 4 := (X.m_lev 4 (by norm_num) _ hZ1).1 true s hs
  have hZ3 : X.mφ false t (X.mΘ true s (X.mφ true t P0)) ∈ X.Lev 3 :=
    (X.m_lev 3 (by norm_num) _ hZ2).2.1 false t
  have e1 := (X.m_inv _ (pointLevel_subset_of_le X (by norm_num) hZ3) false).1 z hz
  have e2 := (X.m_inv _ (pointLevel_subset_of_le X (by norm_num) hZ2) false).2 t
  simp only [Bool.not_false] at e1 e2
  rw [e1]; exact e2

theorem exists_isometry_letterMove_eq_of_isClose_base (hB : LargeField k Ω) (htr : Algebra.trdeg k (adjoinTuple K a) < Cardinal.aleph0) (ha : ∀ i, ‖a i‖ ≤ 1)
    (Y : PushedEmbedding X) (hT : TransportAgreesAtBase Y) (hE : CloseExtensionProperty X)
    (hsG : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹))
    (S : Subalgebra k Ω) (h1S : productChartRing X.C₁ a ≤ S) (π : S →ₐ[k] Ω) (hπ : IsPointOfHenselization Y S π)
    (P0 W : productChartRing X.C₁ a →ₐ[k] Ω) (hP0 : P0 = ((adjoinTuple K a).val).comp (Subalgebra.inclusion (productChartRing_firstChart_le_adjoinTuple X)))
    (hk : X.Close P0 W) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ w, ‖j w‖ = ‖w‖) ∧
      X.mΘ true (normalizedParameter Y) W = ((j : Ω →ₐ[k] Ω).comp π).comp (Subalgebra.inclusion h1S) := by
  have hr : ∀ _ : Fin X.e, (0 : ℝ≥0) < Y.ru⁻¹ := fun _ => inv_pos.2 Y.ru_pos
  subst hP0
  obtain ⟨P₁, hP₁W, hP₁sg⟩ := hE (adjoinTuple K a).val (fun _ => rfl) W hk
  have hP₁ := norm_apply_eq_of_norm_sub_lt (fun _ => rfl) hP₁sg
  have hcl := (X.close_def _ W).1 hk
  have hP₁a : ∀ i, P₁ ⟨a i, mem_adjoinTuple i⟩ = a i := fun i => by
    rw [hP₁W ⟨a i, tuple_mem_productChartRing X.C₁ i⟩, hcl.2.2 i ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ rfl]; rfl
  obtain ⟨j₁, hj₁, hj₁P, hj₁z⟩ := exists_isometric_algEquiv_extend_of_isGaussTuple hB htr P₁ hP₁ (normalizedParameter Y) (normalizedParameter Y) _ hr hsG
    (isGaussTuple_of_sameGraded (P := (adjoinTuple K a).val) hP₁sg hsG)
  have eW := eq_comp_inclusion_comp_inclusion productChartRing_firstChart_le_secondChart (productChartRing_le_adjoinTuple X) P₁ W (fun f => hP₁W f)
  refine ⟨j₁, hj₁, ?_⟩
  rw [eW]
  exact letterMove_eq_comp_point_of_isometric hB ha Y hT S h1S π hπ P₁ hP₁ hP₁a j₁ hj₁ hj₁P (normalizedParameter Y) hj₁z (nnnorm_normalizedParameter_le_radius Y)

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
