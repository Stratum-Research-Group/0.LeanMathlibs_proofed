import Desingularization.SemistableReduction.Patching.BoxBoundaryRadii
import Desingularization.SemistableReduction.Patching.SliceModels
import Desingularization.CubePatching.SeenByAllFunctions
namespace Desingularization.Patching.PointwiseModelSystem
open Set
namespace BoxBoundary
variable {G : Desingularization.Patching.PointwiseModelSystem}

theorem exists_linearIndependent_comp_of_mem_span {ι : Type*} (v : ι → ℝ) {m} {u : Fin m → ℝ} (hu : LinearIndependent ℚ u)
    (h : ∀ j, u j ∈ Submodule.span ℚ (range v)) : ∃ e : Fin m → ι, LinearIndependent ℚ fun j => v (e j) := by
  classical
  obtain ⟨κ, a, -, hs, hli⟩ := exists_linearIndependent' ℚ v
  obtain ⟨e⟩ : Nonempty (Fin m ↪ κ) := by
    rcases finite_or_infinite κ with hκ | hκ
    · let := Fintype.ofFinite κ
      apply Function.Embedding.nonempty_of_card_le
      refine (linearIndependent_le_span_aux' u hu (range (v ∘ a)) ?_).trans (Fintype.card_range_le _)
      rintro _ ⟨j, rfl⟩
      rw [hs]
      exact h j
    · exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding κ)⟩
  exact ⟨fun j => a (e j), hli.comp e e.injective⟩

theorem exists_linearIndependent_logAbs_of_hasWalls {K : Set (G.toGerm.L 0)} {k} (h : Desingularization.Patching.UniformizationData.HasWalls K k) {w} (hw : w ∈ K) {n} (hn : n ≤ k) :
    ∃ ψ : Fin (n+1) → G.LogFunctionIndex ∅, LinearIndependent ℚ fun l => G.lg (ψ l) w := by
  obtain ⟨φ, c, h1, h2⟩ := h
  obtain ⟨e, he⟩ := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.exists_linearIndependent_comp_of_mem_span (fun J : G.LogFunctionIndex ∅ => G.lg J w) h2 fun j => by
    refine Fin.cases ?_ (fun l => ?_) j
    · have : G.lg (G.pi ∅) w ∈ Submodule.span ℚ (range fun J : G.LogFunctionIndex ∅ => G.lg J w) :=
        Submodule.subset_span ⟨_, rfl⟩
      rw [G.lg_pi ∅ w] at this
      simpa using this
    · rw [Fin.cons_succ, ← h1 l w hw]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨(φ l).num, rfl⟩)
        (Submodule.subset_span ⟨(φ l).den, rfl⟩)
  exact ⟨_, he.comp (Fin.castLE (Nat.succ_le_succ hn)) (Fin.castLE_injective _)⟩

theorem projToBase_eq_base : ∀ n (z : G.L (Desingularization.Patching.cubeVariables n)), Desingularization.Patching.UniformizationData.SeenByAllFunctions.projToBase (G := G.toGerm) n z = Desingularization.Patching.PointwiseModelSystem.base z
  | 0, z => (G.pr_refl _ z).symm
  | n+1, z => (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.projToBase_eq_base n (G.pr (Desingularization.Patching.cubeVariables_subset_succ n) z)).trans (G.pr_pr _ _ _)

theorem logAbs_pullbackFromZero (n) (J : G.LogFunctionIndex ∅) (z : G.L (Desingularization.Patching.cubeVariables n)) :
    G.lg (S := Desingularization.Patching.cubeVariables n) (Desingularization.Patching.UniformizationData.pullbackFromZero (G := G.toGerm) n J) z = G.lg (G.pull (Finset.empty_subset _) J) z := by
  have := Desingularization.Patching.UniformizationData.SeenByAllFunctions.logAbs_pullbackFromZero (G := G.toGerm) J n z
  rw [Desingularization.Patching.PointwiseModelSystem.BoxBoundary.projToBase_eq_base] at this
  rw [G.lg_pull]
  exact this

theorem cube_levelClass_eq (w : G.L ∅) (B n) : Desingularization.Patching.UniformizationData.cube (G := G.toGerm) (Desingularization.Patching.UniformizationData.levelClass (G := G.toGerm) (i := 0) w) B n = Desingularization.Patching.PointwiseModelSystem.BoxBoundary.boxCubePoints w B n := by
  refine Set.ext fun z => ?_
  rw [Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cube_iff, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.projToBase_eq_base n z]
  refine and_congr Iff.rfl ⟨fun h v => ?_, fun h l => ?_⟩
  · obtain ⟨l, hl, e⟩ := Desingularization.Patching.mem_cubeVariables.1 v.2
    obtain ⟨v, hv⟩ := v
    subst e
    have := h ⟨l, hl⟩
    rw [G.toGerm_logAbs] at this
    erw [G.logAbs_coord] at this
    exact this
  · rw [G.toGerm_logAbs]
    erw [G.logAbs_coord]
    exact h ⟨_, Desingularization.Patching.inl_mem_cubeVariables_iff.2 l.2⟩

theorem cubeBoundary_levelClass_eq (w : G.L ∅) (B n) : Desingularization.Patching.UniformizationData.cubeBoundary (G := G.toGerm) (Desingularization.Patching.UniformizationData.levelClass (G := G.toGerm) (i := 0) w) B n = Desingularization.Patching.PointwiseModelSystem.BoxBoundary.boxBoundaryCubePoints w B n := by
  refine Set.ext fun z => ?_
  rw [Desingularization.Patching.UniformizationData.SeenByAllFunctions.mem_cubeBoundary_iff, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.cube_levelClass_eq w B n]
  refine and_congr Iff.rfl ⟨fun ⟨l, h⟩ => ⟨⟨_, Desingularization.Patching.inl_mem_cubeVariables_iff.2 l.2⟩, ?_⟩, fun ⟨v, h⟩ => ?_⟩
  · rw [G.toGerm_logAbs] at h
    erw [G.logAbs_coord] at h
    exact h
  · obtain ⟨l, hl, e⟩ := Desingularization.Patching.mem_cubeVariables.1 v.2
    obtain ⟨v, hv⟩ := v
    subst e
    refine ⟨⟨l, hl⟩, ?_⟩
    rw [G.toGerm_logAbs]
    erw [G.logAbs_coord]
    exact h

theorem card_cubeVariables_le : ∀ n, (Desingularization.Patching.cubeVariables n).card ≤ n
  | 0 => le_rfl
  | n+1 => (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.card_cubeVariables_le n))
end BoxBoundary
open Desingularization.Patching.PointwiseModelSystem.BoxBoundary

theorem fillsCube_of_succ_le (G : Desingularization.Patching.PointwiseModelSystem) (hG : G.GluingProperty) (hS : G.SliceGluingProperty) (hL : G.LocalCubeCondition) (h2 : G.ExtensionByVariable) (hSt : G.IndependentValuesInterior)
    (i k : ℕ) (hik : i + 1 ≤ k) : G.toGerm.FillsCube i k := by
  intro K _ hW w hw
  obtain ⟨ψ, hψ⟩ := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.exists_linearIndependent_logAbs_of_hasWalls hW hw hik
  obtain ⟨Ψ, hΨ⟩ := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.exists_qIdealDominates_finset ψ Finset.univ
  refine ⟨Ψ, fun B Ξ J hb => ?_⟩
  rw [Desingularization.Patching.PointwiseModelSystem.BoxBoundary.cubeBoundary_levelClass_eq (G := G) w B (i+1)] at hb ⊢
  rw [Desingularization.Patching.PointwiseModelSystem.BoxBoundary.cube_levelClass_eq (G := G) w B (i+1)]
  have h0 : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.boxBoundaryCubePoints w B (i+1) ⊆ interior (G.PS (S := Desingularization.Patching.cubeVariables (i+1)) Ξ
      (G.pull (Finset.empty_subset _) (G.mul (S := ∅) J Ψ))) := by
    refine (hb.trans interior_inter.ge).trans
      (interior_mono fun z hz => Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun y => ?_) (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_mul_iff.2 hz))
    exact (G.lg_mul _ _ _).trans ((congrArg₂ (· + ·) ((Desingularization.Patching.PointwiseModelSystem.BoxBoundary.logAbs_pullbackFromZero _ J y).trans (G.lg_pull _ _ _))
      ((Desingularization.Patching.PointwiseModelSystem.BoxBoundary.logAbs_pullbackFromZero _ Ψ y).trans (G.lg_pull _ _ _))).trans ((G.lg_mul _ _ _).symm.trans (G.lg_pull _ _ _).symm))
  obtain ⟨U, c, Z₀, O, a1, a2, a3, a4, a5, a6, a7⟩ := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.exists_extendedModel_of_boxBoundary_subset_interior hG hS hL h2 w B i Ξ _ h0
  obtain ⟨Z, z1, z2⟩ := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.exists_model_of_slice_of_linearIndependent_logAbs hS hSt a1 c a2 _ w (i+1) (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.card_cubeVariables_le _) ψ
    (fun l => Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_mul_right.trans (hΨ l (Finset.mem_univ _))) hψ Ξ Z₀ (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.isClosed_boxCubePoints w B _) (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.isClosed_boxBoundaryCubePoints w B _)
    a3 a4 (fun _ hz => hz.1) (fun _ hz => hz.1) a5 a6 a7
  refine ⟨Z, ?_, ?_⟩
  · exact z1.trans (interior_mono fun z hz => Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun y => (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.logAbs_pullbackFromZero _ _ y).symm)
      (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_mul_left _ _ _ hz))
  · exact z2.trans (G.toGerm_equivLocus (i := i+1) Z Ξ).ge

theorem fillsCube_of_rationalRankLE (G : Desingularization.Patching.PointwiseModelSystem) (D : ℕ) : G.GluingProperty → G.SliceGluingProperty → G.RationalRankLE D → G.LocalCubeCondition → G.ExtensionByVariable → G.IndependentValuesInterior →
    ∀ i k, i + 1 ≤ k → G.toGerm.FillsCube i k :=
  fun hG hS _ hL h2 hSt => Desingularization.Patching.PointwiseModelSystem.fillsCube_of_succ_le G hG hS hL h2 hSt
end Desingularization.Patching.PointwiseModelSystem
