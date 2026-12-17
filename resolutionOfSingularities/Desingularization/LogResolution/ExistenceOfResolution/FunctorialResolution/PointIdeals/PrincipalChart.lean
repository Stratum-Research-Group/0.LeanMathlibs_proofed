import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.PrincipalChartCover
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesOnBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCover
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.PrincipalChart
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

variable {B W : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.basicOpen_le_support_compl (J : B.IdealSheafData) (U : B.affineOpens) (a : Γ(B, U.1)) (ha : a ∈ J.ideal U) :
    B.basicOpen a ≤ J.support.compl := by
  intro x hx hxs
  have hxU : x ∈ U.1 := B.basicOpen_le a hx
  have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := J) hxU).1 hxs
  rw [Scheme.mem_zeroLocus_iff] at h1
  exact h1 a ha hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.exists_principal_chart [IsNoetherian B] (m : W ⟶ B) (J : B.IdealSheafData) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup m J)
    (hIso : IsIso (m ∣_ J.support.compl)) (U : B.affineOpens) (w : W) (hw : w ∈ m ⁻¹ᵁ U.1) :
    ∃ (a : Γ(B, U.1)) (O : W.Opens) (hO : O ≤ m ⁻¹ᵁ U.1), a ∈ J.ideal U ∧ IsAffineOpen O ∧ w ∈ O ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hO ((m.app U.1).hom a) ∈ nonZeroDivisors Γ(W, O) ∧
      (∀ c ∈ J.ideal U, ∃ g, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hO ((m.app U.1).hom c) = g * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hO ((m.app U.1).hom a)) ∧
      ∀ n : Γ(W, O), ∃ (k : ℕ) (h₀ : Γ(B, U.1)), n * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hO ((m.app U.1).hom a) ^ k = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hO ((m.app U.1).hom h₀) := by
  obtain ⟨G, O, C⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.exists_principal_chart_cover m J hN U
  obtain ⟨a, haG, hwa⟩ := C.hcov w hw
  set ψ := (m.app U.1).hom with hψ
  have hOa := C.hle a haG
  refine ⟨a, O a, hOa, C.hG a haG, C.hO a haG, hwa, C.hnzd a haG, C.hdiv a haG, fun n => ?_⟩
  have hDa : m ⁻¹ᵁ B.basicOpen a ≤ O a := by
    intro t ht
    have htU : t ∈ m ⁻¹ᵁ U.1 := (Scheme.Hom.preimage_mono m (B.basicOpen_le a)) ht
    obtain ⟨b, hbG, htb⟩ := C.hcov t htU
    obtain ⟨g, hg⟩ := C.hdiv b hbG a (C.hG a haG)
    apply C.hbo a haG b hbG g hg
    rw [Scheme.preimage_basicOpen] at ht
    have hu : IsUnit (W.presheaf.germ (m ⁻¹ᵁ U.1) t htU (ψ a)) := (W.mem_basicOpen _ t htU).1 ht
    have e1 := congrArg (W.presheaf.germ (O b) t htb) hg
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.germ_restrict, map_mul] at e1
    rw [e1] at hu
    exact (W.mem_basicOpen _ t htb).2 (isUnit_of_mul_isUnit_left hu)
  set Da := B.basicOpen a with hDa_def
  have hDaJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.basicOpen_le_support_compl J U a (C.hG a haG)
  haveI : IsIso (m ∣_ Da) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isIso_restrict_of_le m J.support.compl hDaJ
  have hbij := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.app_bijective_of_isIso_restrict m Da
  obtain ⟨β, hβ⟩ := hbij.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hDa n)
  haveI := U.2.isLocalization_basicOpen a
  obtain ⟨⟨h₀, ⟨_, k, rfl⟩⟩, hk⟩ := IsLocalization.surj (Submonoid.powers a) β
  refine ⟨k, h₀, ?_⟩
  set f := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hOa (ψ a) with hf
  have hnat : ∀ x : Γ(B, U.1), (m.app Da).hom (algebraMap Γ(B, U.1) Γ(B, Da) x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hDa (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hOa (ψ x)) := by
    intro x
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict_restrict]
    have e2 : (B.presheaf.map (homOfLE (B.basicOpen_le a)).op ≫ m.app Da).hom x =
        (m.app U.1 ≫ W.presheaf.map ((TopologicalSpace.Opens.map m.base).map (homOfLE (B.basicOpen_le a))).op).hom x := by
      rw [m.naturality]; rfl
    exact e2
  have hle : W.basicOpen f ≤ m ⁻¹ᵁ Da := by
    rw [hf, Scheme.basicOpen_res, Scheme.preimage_basicOpen]
    exact inf_le_right
  have := (C.hO a haG).isLocalization_basicOpen f
  have hz : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hDa (n * f ^ k - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hOa (ψ h₀)) = 0 := by
    have ha' := hnat a
    have hh' := hnat h₀
    simp only [map_pow] at hk
    rw [map_sub, map_mul, map_pow, ← hβ, hf, ← ha', ← hh', ← map_pow, ← map_mul, ← map_sub, hk, sub_self, map_zero]
  have hz' : algebraMap Γ(W, O a) Γ(W, W.basicOpen f) (n * f ^ k - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hOa (ψ h₀)) = 0 := by
    have e : algebraMap Γ(W, O a) Γ(W, W.basicOpen f) (n * f ^ k - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hOa (ψ h₀)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hle (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hDa (n * f ^ k - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict hOa (ψ h₀))) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.restrict_restrict]; rfl
    rw [e, hz, map_zero]
  obtain ⟨⟨_, j, rfl⟩, hj⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).1 hz'
  have hnzd := C.hnzd a haG
  have hfj : f ^ j ∈ nonZeroDivisors Γ(W, O a) := pow_mem hnzd j
  exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 hfj).1 _ hj)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.PrincipalChart
