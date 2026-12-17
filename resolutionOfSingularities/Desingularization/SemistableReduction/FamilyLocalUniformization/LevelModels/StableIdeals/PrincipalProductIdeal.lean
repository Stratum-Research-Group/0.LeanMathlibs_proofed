import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocusSpread
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.InvariantOpenLevelFrame
import Desingularization.SemistableReduction.LevelModels.StableIdeals.Strata.SncBoundaryOffZeroLocus
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StableSncModel
import Desingularization.SemistableReduction.SncBlowups.PartialPrincipalization
import Desingularization.SemistableReduction.Patching.MonomialSubmodule
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.SingularLocusIdeals Desingularization.NormalCrossings Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {kk K : Type u} [Field kk] [Field K] [Algebra kk K]

def prodIdeal : (n : ℕ) → (Fin n → Desingularization.LogRegularModels.IdealSheaf kk K) → Desingularization.LogRegularModels.IdealSheaf kk K
  | 0, _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal
  | n + 1, E => Desingularization.SemistableReduction.BallPresentations.mulIdeal (E 0) (prodIdeal n fun i => E i.succ)

theorem principal_mul {I J : Desingularization.LogRegularModels.IdealSheaf kk K} {R : Subalgebra kk K} (hI : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt I R) (hJ : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R) : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.SemistableReduction.BallPresentations.mulIdeal I J) R := by
  obtain ⟨a, ha⟩ := hI
  obtain ⟨b, hb⟩ := hJ
  refine ⟨a * b, Set.Subset.antisymm ?_ ?_⟩
  · refine Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_subset_of_subset_of_spanIn_eq ?_ (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_spanIn _)
    rintro f ⟨x, hx, y, hy, rfl⟩
    rw [ha] at hx
    rw [hb] at hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine Submodule.mem_span_singleton.2 ⟨r * s, ?_⟩
    simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul]
    ring
  · refine Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_mono ?_
    rintro f rfl
    exact ⟨a, by rw [ha]; exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_spanIn _ rfl, b, by rw [hb]; exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_spanIn _ rfl, rfl⟩

theorem principal_prod {R : Subalgebra kk K} : ∀ (n : ℕ) (E : Fin n → Desingularization.LogRegularModels.IdealSheaf kk K), (∀ l, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (E l) R) → Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prodIdeal n E) R
  | 0, _, _ => Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isPrincipalAt_oneIdeal R
  | n + 1, E, h => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.principal_mul (h 0) (principal_prod n _ fun i => h i.succ)

theorem isPrincipal_of_mul_eq_span_singleton (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) {I J : Desingularization.LogRegularModels.IdealSheaf kk K} {R : Subalgebra kk K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hI : Desingularization.LogRegularModels.spanIn R (I R) = I R)
    (hJ : Desingularization.LogRegularModels.spanIn R (J R) = J R) {g : K} (hg : g ≠ 0) (h : Desingularization.SemistableReduction.BallPresentations.mulIdeal I J R = Desingularization.LogRegularModels.spanIn R {g}) :
    (∃ a, a ≠ 0 ∧ I R = Desingularization.LogRegularModels.spanIn R {a}) ∧ ∃ b, b ≠ 0 ∧ J R = Desingularization.LogRegularModels.spanIn R {b} := by
  have e : Submodule.span R (I R) * Submodule.span R (J R) = Submodule.span R {g} := by
    rw [← Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.span_mulIdeal le_rfl, h]
    exact Submodule.span_eq _
  obtain ⟨a, ha, ea⟩ := hB.princ_factor hR hg e
  obtain ⟨b, hb, eb⟩ := hB.princ_factor hR hg ((mul_comm _ _).trans e)
  exact ⟨⟨a, ha, by rw [← hI]; exact congrArg (fun M : Submodule R K => (M : Set K)) ea⟩,
    ⟨b, hb, by rw [← hJ]; exact congrArg (fun M : Submodule R K => (M : Set K)) eb⟩⟩

end

theorem existsPrincipalBlowupSetting_of_isAlgClosed_of_charP (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsPrincipalBlowupSetting kk := by
  intro B φ hφ hss
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hN := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk
  have hSO := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.stableUnderAddMulPow kk p 0 hE
  have hLF := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.localizedFrameCompatibility kk p 0 hE
  have hX : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hsnc : ∀ R ∈ B.space, (1 : B.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.F.π R := by
    intro R hR h1
    obtain ⟨C, hC, -⟩ := hss R hR h1
    unfold Desingularization.LogRegularModels.IsRegularWithNormalCrossings
    rw [B.hπ]
    exact ⟨C, hC⟩
  obtain ⟨N, E, hPS⟩ := Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint.exists_sncBoundaryOffZeroLocus hB hV hI (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.sncLogCoordProperties kk p 0 hE) (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.krullProperty kk p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.strictStabilityProperties kk p 0 hE) B φ hφ hsnc
  have hPst : ∀ (n : ℕ) (E' : Fin n → Desingularization.LogRegularModels.IdealSheaf kk B.K), (∀ l, B.IsStableIdeal (E' l)) → B.IsStableIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prodIdeal n E') := by
    intro n
    induction n with
    | zero => exact fun _ _ => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.oneIdealStableModelEq p kk B).1
    | succ n ih => exact fun E' h => ((hSO B.K B.j B.F B.c).2 _ _ (h 0) (ih _ fun i => h i.succ)).2.1
  have hP : B.IsStableIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prodIdeal N E) := hPst N E hPS.st
  have h𝔢 : B.IsStableIdeal (Desingularization.SemistableReduction.BallPresentations.mulIdeal φ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prodIdeal N E)) := ((hSO B.K B.j B.F B.c).2 _ _ hφ hP).2.1
  have hunit : ∀ (J : Desingularization.LogRegularModels.IdealSheaf kk B.K), Desingularization.LogRegularModels.IsCoherentIdeal B.space J → ∀ S ∈ B.space, (1 : B.K) ∈ J S → Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J S := fun J hJ S hS h1 =>
    ⟨1, Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.eq_spanIn_one_of_one_mem (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_of_isCoherentIdeal hI hV hX hJ hS) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_eq_of_isCoherentIdeal hI hV hX hJ hS) h1⟩
  have hprG : ∀ S ∈ B.space, (1 : B.K) ∈ φ S → Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.SemistableReduction.BallPresentations.mulIdeal φ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prodIdeal N E)) S := by
    intro S hS h1
    obtain ⟨C, α, -, hα, ho⟩ := hPS.loc S hS h1
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.principal_mul (hunit φ hφ.1.1 S hS h1) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.principal_prod N E fun l => ?_)
    by_cases hl : l ∈ Set.range α
    · obtain ⟨i, rfl⟩ := hl
      exact ⟨_, hα i⟩
    · exact hunit _ (hPS.st l).1.1 S hS (ho l hl)
  refine ⟨N, E, Desingularization.SemistableReduction.BallPresentations.mulIdeal φ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prodIdeal N E), h𝔢, hprG, ?_⟩
  intro F' c' pp hπ fx uv hX' hloc
  have hv := hN.var hX h𝔢.1.1
  have hW : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup B.space (Desingularization.SemistableReduction.BallPresentations.mulIdeal φ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prodIdeal N E))) := hv.1
  have e : F'.π = B.F.π := hπ.trans B.hπ.symm
  have hmem : ∀ R, R ∈ F'.X ↔ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (Desingularization.SemistableReduction.BallPresentations.mulIdeal φ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prodIdeal N E)) := fun R => by rw [hX']
  have hlocR : ∀ R ∈ F'.X, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := fun R hR => Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isLocalSubalgebra_of_mem hB hV F'.var hR
  have hone : ∀ R ∈ F'.X, (1 : B.K) ∈ Desingularization.LogRegularModels.pullback B.space φ R → R ∈ B.space ∧ (1 : B.K) ∈ φ R := by
    intro R hR h1
    obtain ⟨R₀, hR₀, hd⟩ := hv.2.1.1 R ((hmem R).1 hR)
    rw [hI.pull_at (J := φ) hX hR₀ (hlocR R hR) hd] at h1
    have hat := hI.at_pt (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isOpenSubspace_self hV hX) hφ.1.1 hR₀
    have h2 : (1 : B.K) ∈ φ R₀ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.one_mem_of_one_mem_spanIn_of_dominates hB (hlocR R hR) hd hat.1 hat.2.1 h1
    have hR₀N : R₀ ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (Desingularization.SemistableReduction.BallPresentations.mulIdeal φ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prodIdeal N E)) := (hN.of_princ hX h𝔢.1.1 hR₀).2 (hprG R₀ hR₀ h2)
    obtain rfl : R = R₀ := hV.dom_eq hW ((hmem R).1 hR) hR₀N (hlocR R hR) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.dominates_refl R) hd
    exact ⟨hR₀, h2⟩
  have hSt : ∀ J, B.IsStableIdeal J → c'.IsStable F'.X (Desingularization.LogRegularModels.pullback B.space J) := fun J hJ => ((hLF B _ F' c' hloc).2.2.2.2.1 J hJ.1).2.1 hJ
  have hfac : ∀ R ∈ F'.X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space φ) R ∧ ∀ l, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (E l)) R := by
    intro R hR
    have hRl := hlocR R hR
    obtain ⟨R₀, hR₀, hd⟩ := hv.2.1.1 R ((hmem R).1 hR)
    obtain ⟨g, hg⟩ := hv.2.2.1 R ((hmem R).1 hR)
    have hg0 : g ≠ 0 := by
      rintro rfl
      obtain ⟨f, hf, hf0⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.exists_ne_zero_mem_of_isCoherentIdeal hI hV hX h𝔢.1.1 hR₀
      have hfR : f ∈ Desingularization.LogRegularModels.pullback B.space (Desingularization.SemistableReduction.BallPresentations.mulIdeal φ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prodIdeal N E)) R := by
        rw [hI.pull_at hX hR₀ hRl hd]; exact Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.subset_spanIn _ hf
      rw [hg] at hfR
      unfold Desingularization.LogRegularModels.spanIn at hfR
      rw [Submodule.span_singleton_eq_bot.2 rfl] at hfR
      exact hf0 hfR
    have hops := fun (I J : Desingularization.LogRegularModels.IdealSheaf kk B.K) => (hI.pull_ops (I := I) (J := J) hX hRl ⟨R₀, hR₀, hd⟩).1
    rw [hops] at hg
    obtain ⟨⟨a, -, ha⟩, ⟨b, hb0, hb⟩⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isPrincipal_of_mul_eq_span_singleton hB hRl (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_pullback _ _ _) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_pullback _ _ _) hg0 hg
    refine ⟨⟨a, ha⟩, ?_⟩
    have key : ∀ (n : ℕ) (E' : Fin n → Desingularization.LogRegularModels.IdealSheaf kk B.K) (b : B.K), b ≠ 0 → Desingularization.LogRegularModels.pullback B.space (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prodIdeal n E') R = Desingularization.LogRegularModels.spanIn R {b} →
        ∀ l, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (E' l)) R := by
      intro n
      induction n with
      | zero => exact fun _ _ _ _ l => l.elim0
      | succ n ih =>
        intro E' b hb0 hb l
        have hb' : Desingularization.LogRegularModels.pullback B.space (Desingularization.SemistableReduction.BallPresentations.mulIdeal (E' 0) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prodIdeal n fun i => E' i.succ)) R = Desingularization.LogRegularModels.spanIn R {b} := hb
        rw [hops] at hb'
        obtain ⟨⟨a₁, -, ha₁⟩, ⟨b₁, hb₁0, hb₁⟩⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isPrincipal_of_mul_eq_span_singleton hB hRl (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_pullback _ _ _) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.spanIn_pullback _ _ _) hb0 hb'
        refine Fin.cases ⟨a₁, ha₁⟩ (fun i => ih _ b₁ hb₁0 hb₁ i) l
    exact key N E b hb0 hb
  refine ⟨⟨⟨hSt φ hφ, fun l => hSt _ (hPS.st l), ?_⟩, hfac⟩, fun R hR h1 => hss R (hone R hR h1).1 (hone R hR h1).2⟩
  intro R hR h1
  obtain ⟨hRX, h1'⟩ := hone R hR h1
  obtain ⟨C, α, hC, hα, ho⟩ := hPS.loc R hRX h1'
  show ∃ (C : Desingularization.LogRegularModels.LogCoordinates R (F'.π R)) (α : Fin C.r ↪ Fin N), Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C ∧
    (∀ i, Desingularization.LogRegularModels.pullback B.space (E (α i)) R = Desingularization.LogRegularModels.spanIn R {(C.e i : B.K)}) ∧ ∀ l, l ∉ Set.range α → (1 : B.K) ∈ Desingularization.LogRegularModels.pullback B.space (E l) R
  rw [e]
  exact ⟨C, α, hC, fun i => by rw [hI.pull_self hX (hPS.st _).1.1 hRX]; exact hα i,
    fun l hl => by rw [hI.pull_self hX (hPS.st l).1.1 hRX]; exact ho l hl⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
