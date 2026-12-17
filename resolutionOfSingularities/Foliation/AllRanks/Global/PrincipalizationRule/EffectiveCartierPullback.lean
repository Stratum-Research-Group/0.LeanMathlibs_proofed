import Mathlib
import Foliation.Compat.Blowups.BlowupUniversalProperty
import Foliation.Compat.Blowups.IdealSheafData

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.AllRanks.Global.PrincipalizationRule

theorem isEffectiveCartier_comap_of_dense {X Y : Scheme.{u}} [AlgebraicGeometry.IsReduced Y] (f : Y ⟶ X)
    (D : X.IdealSheafData) (hD : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D)
    (hdense : Dense (f.base ⁻¹' ((D.support : Set X)ᶜ))) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (D.comap f) := by
  intro y
  obtain ⟨U, s, hxU, -, hUs⟩ := hD (f.base y)
  obtain ⟨V, hyV, hVle⟩ : ∃ V : Y.affineOpens, y ∈ (V : Y.Opens) ∧
      (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens) := by
    obtain ⟨V, hVmem, hyV, hVle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show y ∈ f ⁻¹ᵁ (U : X.Opens) from hxU)
    exact ⟨⟨V, hVmem⟩, hyV, hVle⟩
  have hideal : (D.comap f).ideal V
      = Ideal.span {(f.appLE (U : X.Opens) (V : Y.Opens) hVle).hom s} := by
    rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE D f U V hVle, hUs, Ideal.map_span,
      Set.image_singleton]
  set t := (f.appLE (U : X.Opens) (V : Y.Opens) hVle).hom s with ht
  have key : ∀ a : Γ(Y, (V : Y.Opens)), t * a = 0 → a = 0 := by
    intro a ha
    by_contra hne
    have hne' : Y.basicOpen a ≠ ⊥ := by
      rwa [ne_eq, AlgebraicGeometry.basicOpen_eq_bot_iff]
    obtain ⟨z, hz⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hne'
    have hsub : ((Y.basicOpen a : Y.Opens) : Set Y) ⊆ f.base ⁻¹' (D.support : Set X) := by
      intro w hw
      have hwV : w ∈ (V : Y.Opens) := Y.basicOpen_le a hw
      have hw' : w ∈ (D.comap f).support := by
        rw [Scheme.IdealSheafData.mem_support_iff_of_mem hwV, Scheme.mem_zeroLocus_iff]
        intro g hg hwg
        rw [hideal] at hg
        have hg' : g ∈ Ideal.span {t} := hg
        rw [Ideal.mem_span_singleton'] at hg'
        obtain ⟨c, rfl⟩ := hg'
        rw [Scheme.basicOpen_mul] at hwg
        have h2 : w ∈ Y.basicOpen (t * a) := by
          rw [Scheme.basicOpen_mul]
          exact ⟨hwg.2, hw⟩
        rw [ha, Scheme.basicOpen_zero] at h2
        exact h2
      rw [Scheme.IdealSheafData.support_comap] at hw'
      exact hw'
    obtain ⟨w, hw1, hw2⟩ := hdense.inter_open_nonempty _ (Y.basicOpen a).isOpen ⟨z, hz⟩
    exact hw2 (hsub hw1)
  refine ⟨V, t, hyV, ?_, hideal⟩
  exact mem_nonZeroDivisors_iff.mpr ⟨key, fun a ha => key a (by rw [mul_comm]; exact ha)⟩

end Foliation.AllRanks.Global.PrincipalizationRule
