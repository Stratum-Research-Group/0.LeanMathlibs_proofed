import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitsOffNatCastZeroLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) [FaithfulSMul k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j)
  {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J)
include hB hV hI hN hJ

theorem mem_space_and_pullback_eq_of_one_mem_pullback : ∀ R ∈ normalizedBlowup F.X J, (1 : K) ∈ pullback F.X F.π R →
    R ∈ F.X ∧ (1 : K) ∈ F.π R ∧ pullback F.X F.π R = F.π R := by
  intro R hR h1
  obtain ⟨hJi, _, hJc⟩ := hJ
  have hvar := hN.var F.var hJi
  obtain ⟨R₀, hR₀, hd⟩ := hvar.2.1.1 R hR
  have hloc : IsLocalSubalgebra R := (hB.pt (by
    obtain ⟨A, hA, hRA, _⟩ := hV.pt hvar.1 hR
    exact ⟨A, hA, hRA⟩)).1
  have hXo : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hV.pt F.var hR⟩
  rw [hI.pull_at F.var hR₀ hloc hd] at h1
  have hπ0 := hI.at_pt hXo F.idl hR₀
  have h1π : (1 : K) ∈ F.π R₀ := by
    by_contra hn
    have hsub : F.π R₀ ⊆ nonUnitsIn R := by
      intro f hf
      refine hd.2 ⟨hπ0.1 hf, fun hu => hn ?_⟩
      rw [← hπ0.2.1]
      have : (1 : K) = (⟨f⁻¹, hu.2.2⟩ : R₀) • f := by
        rw [Subalgebra.smul_def, smul_eq_mul]; exact (inv_mul_cancel₀ hu.2.1).symm
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hf)
    have h1' : (1 : K) ∈ nonUnitsIn R := by
      rw [← hB.nonU_add hloc]
      exact (Submodule.span_mono hsub) h1
    exact h1'.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  have hJ0 := hI.at_pt hXo hJi hR₀
  have h1J : (1 : K) ∈ J R₀ := by
    have hc := hJc R₀ hR₀
    rw [hI.pull_self F.var F.idl hR₀] at hc
    obtain ⟨_, n, hn⟩ := hc h1π
    rw [one_pow, hJ0.2.1] at hn; exact hn
  have hprin : IsPrincipalAt J R₀ := by
    refine ⟨1, ?_⟩
    ext x
    constructor
    · intro hx
      have hxR := hJ0.1 hx
      show x ∈ Submodule.span R₀ {1}
      rw [Submodule.mem_span_singleton]
      exact ⟨⟨x, hxR⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
    · intro hx
      rw [← hJ0.2.1]
      have hx' : x ∈ Submodule.span R₀ {(1 : K)} := hx
      exact (Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span h1J))) hx'
  have hR₀n : R₀ ∈ normalizedBlowup F.X J := (hN.of_princ F.var hJi hR₀).2 hprin
  have heq : R = R₀ := hV.dom_eq hvar.1 hR hR₀n hloc ⟨le_rfl, subset_rfl⟩ hd
  subst heq
  exact ⟨hR₀, h1π, hI.pull_self F.var F.idl hR₀⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer
