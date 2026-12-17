import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.LocallyPrincipalComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.StabilityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositionOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.OpenImmersionComaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.EffectiveCartierProducts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.isBlowup_mul_effectiveCartier {S W : Scheme.{u}} (b : W ⟶ S) (J L : S.IdealSheafData) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b J)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b (J * L) := by
  refine ⟨?_, fun T g hg => hb.2 T g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.isLocallyPrincipal_comap_left_of_mul g J L hg)⟩
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_mul hb.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.locally_principal_comap_of_blowup S W b J L hb hL)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.isNormalizedBlowup_mul_effectiveCartier {S W : Scheme.{u}} (m : W ⟶ S) (J L : S.IdealSheafData) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup m J)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup m (J * L) := by
  obtain ⟨B, b, ν, hb, rest⟩ := h
  exact ⟨B, b, ν, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.isBlowup_mul_effectiveCartier b J L hb hL, rest⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.support_pow_subset {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ) :
    ((I ^ n).support : Set X) ⊆ I.support := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Scheme.IdealSheafData.support_mul]
    intro x hx
    rcases hx with hx | hx
    · exact ih hx
    · exact hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.support_ker_subset {W B : Scheme.{u}} (m : W ⟶ B) [QuasiCompact m] (A : W.IdealSheafData) (Z : Set B)
    (hZ : IsClosed Z) (hA : (A.support : Set W) ⊆ m ⁻¹' Z) :
    ((A.subschemeι ≫ m).ker.support : Set B) ⊆ Z := by
  rw [Scheme.Hom.support_ker]
  refine closure_minimal ?_ hZ
  rintro _ ⟨x, rfl⟩
  have hx : A.subschemeι x ∈ (A.support : Set W) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x, rfl⟩
  have h2 := hA hx
  simpa [Scheme.Hom.comp_apply] using h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.EffectiveCartierProducts
