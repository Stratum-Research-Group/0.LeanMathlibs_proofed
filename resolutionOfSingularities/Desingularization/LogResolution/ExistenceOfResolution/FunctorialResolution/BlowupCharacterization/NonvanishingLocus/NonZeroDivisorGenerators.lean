import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.LocalPrincipality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.AffineBlowupChartCoverData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.NonZeroDivisorGenerators
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_mem_nonZeroDivisors_of_eq_basicOpen {W : Scheme.{u}} {U : W.Opens} (hU : IsAffineOpen U) (g0 : Γ(W, U)) {f : Γ(W, U)}
    (hf : f ∈ nonZeroDivisors Γ(W, U)) (D : W.Opens) (hD : D = W.basicOpen g0) (hle : D ≤ U) :
    W.presheaf.map (homOfLE hle).op f ∈ nonZeroDivisors Γ(W, D) := by
  subst hD
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.restrict_basicOpen_mem_nonZeroDivisors hU g0 hf hle

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.exists_basicOpen_nonZeroDivisor_generator {W : Scheme.{u}} {I : W.IdealSheafData} (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I) (O : W.affineOpens) (y : W)
    (hy : y ∈ O.1) : ∃ r : Γ(W, O.1), y ∈ W.basicOpen r ∧ ∃ h : Γ(W, W.basicOpen r),
      h ∈ nonZeroDivisors Γ(W, W.basicOpen r) ∧ I.ideal (W.affineBasicOpen r) = Ideal.span {h} := by
  obtain ⟨U, f, hyU, hf, hIU⟩ := hI y
  obtain ⟨f0, g0, hfg, hyf⟩ := exists_basicOpen_le_affine_inter O.2 U.2 y ⟨hy, hyU⟩
  have hle : W.basicOpen f0 ≤ U.1 := hfg ▸ W.basicOpen_le g0
  have hle' : W.affineBasicOpen f0 ≤ U := hle
  refine ⟨f0, hyf, W.presheaf.map (homOfLE hle).op f, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_mem_nonZeroDivisors_of_eq_basicOpen U.2 g0 hf _ hfg hle, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_eq_span_map_of_ideal_eq_span I hle' hIU]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.exists_affineOpen_nonZeroDivisor_generator {W : Scheme.{u}} {I : W.IdealSheafData} (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I) (O : W.affineOpens) (y : W)
    (hy : y ∈ O.1) : ∃ B : W.affineOpens, B ≤ O ∧ y ∈ B.1 ∧ ∃ h : Γ(W, B.1),
      h ∈ nonZeroDivisors Γ(W, B.1) ∧ I.ideal B = Ideal.span {h} := by
  obtain ⟨r, hyr, h, hh, hIr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.exists_basicOpen_nonZeroDivisor_generator hI O y hy
  exact ⟨W.affineBasicOpen r, W.basicOpen_le r, hyr, h, hh, hIr⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.mem_nonZeroDivisors_of_span_eq {R : Type u} [CommRing R] {a b : R} (h : Ideal.span {a} = Ideal.span {b})
    (hb : b ∈ nonZeroDivisors R) : a ∈ nonZeroDivisors R := by
  have hba : b ∈ Ideal.span {a} := h ▸ Ideal.mem_span_singleton_self b
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hba
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx => (mem_nonZeroDivisors_iff.mp hb).1 x ?_, fun x hx => (mem_nonZeroDivisors_iff.mp hb).2 x ?_⟩
  · rw [← hv]; linear_combination v * hx
  · rw [← hv]; linear_combination v * hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.eq_zero_of_local {Y : Scheme.{u}} (O : Y.affineOpens) (x : Γ(Y, O.1))
    (H : ∀ y ∈ O.1, ∃ r : Γ(Y, O.1), y ∈ Y.basicOpen r ∧ Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op x = 0) :
    x = 0 := by
  have hle : Ideal.span {x} ≤ ⊥ := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_le_of_local O
    intro y hy
    obtain ⟨r, hyr, hr⟩ := H y hy
    refine ⟨r, hyr, ?_⟩
    rw [Ideal.map_span, Set.image_singleton]
    erw [hr]
    simp
  have := hle (Ideal.mem_span_singleton_self x)
  simpa using this

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.NonZeroDivisorGenerators
