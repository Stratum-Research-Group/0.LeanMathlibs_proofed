import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.BoxBoundary
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LinearlyIndependentLogNorms
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.UniversallySeenFunctions
namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.PointwiseTower
open Set
namespace BoxBoundaryPoints
variable {G : PointwiseTower}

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
      rw [hs]; exact h j
    · exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding κ)⟩
  exact ⟨fun j => a (e j), hli.comp e e.injective⟩

theorem exists_linearIndependent_logNorm_of_hasWalls {K : Set (G.toGerm.L 0)} {k} (h : ValuationSpaceTower.HasWalls K k) {w} (hw : w ∈ K) {n} (hn : n ≤ k) :
    ∃ ψ : Fin (n+1) → G.LogFunctionIndex ∅, LinearIndependent ℚ fun l => G.lg (ψ l) w := by
  obtain ⟨φ, c, h1, h2⟩ := h
  obtain ⟨e, he⟩ := exists_linearIndependent_comp_of_mem_span (fun J : G.LogFunctionIndex ∅ => G.lg J w) h2 fun j => by
    refine Fin.cases ?_ (fun l => ?_) j
    · have : G.lg (G.pi ∅) w ∈ Submodule.span ℚ (range fun J : G.LogFunctionIndex ∅ => G.lg J w) :=
        Submodule.subset_span ⟨_, rfl⟩
      rw [G.lg_pi ∅ w] at this
      simpa using this
    · rw [Fin.cons_succ, ← h1 l w hw]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨(φ l).num, rfl⟩) (Submodule.subset_span ⟨(φ l).den, rfl⟩)
  exact ⟨_, he.comp (Fin.castLE (Nat.succ_le_succ hn)) (Fin.castLE_injective _)⟩

theorem baseProjection_eq_base : ∀ n (z : G.L (cubeVariables n)), ValuationSpaceTower.UniversallySeenLoci.baseProjection (G := G.toGerm) n z = base z
  | 0, z => (G.pr_refl _ z).symm
  | n+1, z => (baseProjection_eq_base n (G.pr (cubeVariables_subset_succ n) z)).trans (G.pr_pr _ _ _)

theorem logNorm_pullbackFromBase (n) (J : G.LogFunctionIndex ∅) (z : G.L (cubeVariables n)) :
    G.lg (S := cubeVariables n) (ValuationSpaceTower.pullbackFromBase (G := G.toGerm) n J) z = G.lg (G.pull (Finset.empty_subset _) J) z := by
  have := ValuationSpaceTower.UniversallySeenLoci.log_pullbackFromBase (G := G.toGerm) J n z
  rw [baseProjection_eq_base] at this
  rw [G.lg_pull]; exact this

theorem cube_levelClass_eq_boxPoints (w : G.L ∅) (B n) : ValuationSpaceTower.cube (G := G.toGerm) (ValuationSpaceTower.levelClass (G := G.toGerm) (i := 0) w) B n = boxPoints w B n := by
  refine Set.ext fun z => ?_
  rw [ValuationSpaceTower.UniversallySeenLoci.mem_cube_iff, baseProjection_eq_base n z]
  refine and_congr Iff.rfl ⟨fun h v => ?_, fun h l => ?_⟩
  · obtain ⟨l, hl, e⟩ := mem_cubeVariables.1 v.2
    obtain ⟨v, hv⟩ := v
    subst e
    have := h ⟨l, hl⟩
    rw [G.toGerm_log] at this
    erw [G.logNorm_coordinates] at this
    exact this
  · rw [G.toGerm_log]
    erw [G.logNorm_coordinates]
    exact h ⟨_, inl_mem_cubeVariables.2 l.2⟩

theorem cubeBoundary_levelClass_eq_boxBoundaryPoints (w : G.L ∅) (B n) : ValuationSpaceTower.cubeBoundary (G := G.toGerm) (ValuationSpaceTower.levelClass (G := G.toGerm) (i := 0) w) B n = boxBoundaryPoints w B n := by
  refine Set.ext fun z => ?_
  rw [ValuationSpaceTower.UniversallySeenLoci.mem_cubeBoundary_iff, cube_levelClass_eq_boxPoints w B n]
  refine and_congr Iff.rfl ⟨fun ⟨l, h⟩ => ⟨⟨_, inl_mem_cubeVariables.2 l.2⟩, ?_⟩, fun ⟨v, h⟩ => ?_⟩
  · rw [G.toGerm_log] at h
    erw [G.logNorm_coordinates] at h
    exact h
  · obtain ⟨l, hl, e⟩ := mem_cubeVariables.1 v.2
    obtain ⟨v, hv⟩ := v
    subst e
    refine ⟨⟨l, hl⟩, ?_⟩
    rw [G.toGerm_log]
    erw [G.logNorm_coordinates]
    exact h

theorem card_cubeVariables_le : ∀ n, (cubeVariables n).card ≤ n
  | 0 => le_rfl
  | n+1 => (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_cubeVariables_le n))
end BoxBoundaryPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.PointwiseTower.BoxBoundaryPoints

theorem fillsCubeNearClass (G : PointwiseTower) (hG : G.GluingProperty) (hS : G.SliceGluing) (hL : G.LocalCubeCharts) (h2 : G.InterpolationAlongAdjoinedVariable) (hSt : G.InteriorModelOfIndependentValues)
    (i k : ℕ) (hik : i + 2 ≤ k) : G.toGerm.FillsCubeNearClass i k := by
  intro K _ hW w hw
  obtain ⟨ψ, hψ⟩ := exists_linearIndependent_logNorm_of_hasWalls hW hw hik
  obtain ⟨Ψ, hΨ⟩ := exists_seeingDominates_forall ψ Finset.univ
  refine ⟨Ψ, fun B Ξ J hb => ?_⟩
  rw [cubeBoundary_levelClass_eq_boxBoundaryPoints (G := G) w B (i+1)] at hb ⊢
  rw [cube_levelClass_eq_boxPoints (G := G) w B (i+1)]
  have h0 : boxBoundaryPoints w B (i+1) ⊆ interior (G.PS (S := cubeVariables (i+1)) Ξ
      (G.pull (Finset.empty_subset _) (G.mul (S := ∅) J Ψ))) := by
    refine (hb.trans interior_inter.ge).trans
      (interior_mono fun z hz => BoxBoundaryPoints.mem_seenLocus_of_logNorm_eq (fun y => ?_) (mem_seenLocus_mul_iff.2 hz))
    exact (G.lg_mul _ _ _).trans ((congrArg₂ (· + ·) ((logNorm_pullbackFromBase _ J y).trans (G.lg_pull _ _ _))
      ((logNorm_pullbackFromBase _ Ψ y).trans (G.lg_pull _ _ _))).trans ((G.lg_mul _ _ _).symm.trans (G.lg_pull _ _ _).symm))
  obtain ⟨U, c, Z₀, O, a1, a2, a3, a4, a5, a6, a7⟩ := exists_extended_model_of_boxBoundaryPoints_subset hG hS hL h2 w B i Ξ _ h0
  obtain ⟨Z, z1, z2⟩ := exists_model_of_linearIndependent_logNorm hS hSt a1 c a2 _ w (i+2) (Nat.succ_le_succ (card_cubeVariables_le _)) ψ
    (fun l => seeingDominates_mul_right.trans (hΨ l (Finset.mem_univ _))) hψ Ξ Z₀ (isClosed_boxPoints w B _) (isClosed_boxBoundaryPoints w B _)
    a3 a4 (fun _ hz => hz.1) (fun _ hz => hz.1) a5 a6 a7
  refine ⟨Z, ?_, ?_⟩
  · exact z1.trans (interior_mono fun z hz => BoxBoundaryPoints.mem_seenLocus_of_logNorm_eq (fun y => (logNorm_pullbackFromBase _ _ y).symm)
      (seeingDominates_mul_left _ _ _ hz))
  · exact z2.trans (G.toGerm_equivalenceLocus (i := i+1) Z Ξ).ge

theorem fillsCubeNearClass_of_rationalRankLe (G : PointwiseTower) (D : ℕ) : G.GluingProperty → G.SliceGluing → G.RationalRankLe D → G.LocalCubeCharts → G.InterpolationAlongAdjoinedVariable → G.InteriorModelOfIndependentValues →
    ∀ i k, i + 2 ≤ k → G.toGerm.FillsCubeNearClass i k :=
  fun hG hS _ hL h2 hSt => fillsCubeNearClass G hG hS hL h2 hSt
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.PointwiseTower
