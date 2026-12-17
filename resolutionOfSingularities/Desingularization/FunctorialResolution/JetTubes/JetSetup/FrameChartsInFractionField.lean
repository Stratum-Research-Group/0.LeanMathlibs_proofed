import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeAndFrameChartAlgebras
import Desingularization.FunctorialResolution.JetTubes.AwayCovers.UniformNumerators
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

abbrev frameChartToField : S.FrameChartAlgebra TA g Jm →ₐ[k] S.FrameChartField TA g Jm := IsScalarTower.toAlgHom k (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)

private theorem range_eq_away_of_comp {R F : Type u} [CommRing R] [Algebra k R] [Field F] [Algebra k F]
    {s : R} (φ : R →ₐ[k] F) (f : Localization.Away s →ₐ[k] F)
    (hfa : ∀ x, f (algebraMap R (Localization.Away s) x) = φ x) (hs' : φ s ≠ 0) :
    f.range = Desingularization.SemistableReduction.BirationalAlgebra.away φ.range (φ s) := by
  classical
  have key : ∀ (x : R) (n : ℕ),
      f (IsLocalization.mk' (Localization.Away s) x (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)) = φ x * (φ s)⁻¹ ^ n := by
    intro x n
    have h2 := congrArg f (IsLocalization.mk'_spec (Localization.Away s) x (⟨s ^ n, n, rfl⟩ : Submonoid.powers s))
    rw [map_mul, hfa, hfa] at h2
    change _ * φ (s ^ n) = _ at h2
    rw [map_pow] at h2
    rw [inv_pow, ← h2, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hs'), mul_one]
  unfold Desingularization.SemistableReduction.BirationalAlgebra.away
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) y
    show f (IsLocalization.mk' (Localization.Away s) x ⟨s ^ n, _⟩) ∈ _
    rw [key x n]
    refine mul_mem ?_ (pow_mem ?_ n)
    · exact Algebra.subset_adjoin (Set.mem_union_left _ ((AlgHom.mem_range _).mpr ⟨x, rfl⟩))
    · exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _))
  · refine Algebra.adjoin_le ?_
    rintro z (hz | hz)
    · obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).mp hz
      exact (AlgHom.mem_range _).mpr ⟨algebraMap _ _ x, hfa x⟩
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      refine (AlgHom.mem_range _).mpr ⟨IsLocalization.mk' (Localization.Away s) (1 : R) (⟨s ^ 1, 1, rfl⟩ : Submonoid.powers s), ?_⟩
      rw [key, map_one, one_mul, pow_one]

theorem awayToFractionField_range_eq [IsDomain (S.FrameChartAlgebra TA g Jm)] {s : S.FrameChartAlgebra TA g Jm} (hs : s ≠ 0) :
    (S.awayToFractionField TA g Jm hs).range = Desingularization.SemistableReduction.BirationalAlgebra.away (S.frameChartToField TA g Jm).range (S.frameChartToField TA g Jm s) := by
  have hs' : S.frameChartToField TA g Jm s ≠ 0 := by
    show algebraMap (S.FrameChartAlgebra TA g Jm) (FractionRing (S.FrameChartAlgebra TA g Jm)) s ≠ 0
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hs)
  exact range_eq_away_of_comp (S.frameChartToField TA g Jm) (S.awayToFractionField TA g Jm hs)
    (fun x => IsLocalization.lift_eq _ _) hs'

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
