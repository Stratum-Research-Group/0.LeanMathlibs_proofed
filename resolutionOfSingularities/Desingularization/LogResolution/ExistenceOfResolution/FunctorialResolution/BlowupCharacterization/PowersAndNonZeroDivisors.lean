import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.LocalPrincipality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.NonZeroDivisorGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowersAndNonZeroDivisors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.map_mem_nonZeroDivisors_on_nonvanishingLocus : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionIsNonZeroDivisorOnNonvanishingLocus.{u} := by
  intro W I hI V s hs O hV hO
  have hP : I.ideal O = Ideal.span {(W.presheaf.map (homOfLE hV).op s)} :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ideal_eq_span_on_nonvanishingLocus W I V s hs O hV hO
  have key : ∀ x : Γ(W, O.1), x * W.presheaf.map (homOfLE hV).op s = 0 → x = 0 := by
    intro x hx
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.eq_zero_of_local O x
    intro y hy
    obtain ⟨r, hyr, h, hh, hIr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.exists_basicOpen_nonZeroDivisor_generator hI O y hy
    refine ⟨r, hyr, ?_⟩
    have e : Ideal.span {(W.presheaf.map (homOfLE (W.basicOpen_le r)).op
        (W.presheaf.map (homOfLE hV).op s))} = Ideal.span {h} := by
      rw [← hIr, ← I.map_ideal_basicOpen O r, hP, Ideal.map_span, Set.image_singleton]
    have hn := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.mem_nonZeroDivisors_of_span_eq e hh
    apply (mem_nonZeroDivisors_iff.mp hn).2
    rw [← map_mul, hx, map_zero]
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.pow_mem_idealSections_pow_and_nonvanishingLocus_eq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocusOfPow.{u} := by
  intro W L hL V n k s hn hk hs
  refine ⟨fun D hD => ?_, le_antisymm ?_ ?_⟩
  · rw [map_pow, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.pow_pow_eq_pow_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_pow_apply]
    exact Ideal.pow_mem_pow (hs D hD) k
  · refine iSup_le fun D => iSup_le fun hDV => iSup_le fun hD => ?_
    intro y hy
    obtain ⟨B, hBD, hyB, h, hh, hIr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.exists_affineOpen_nonZeroDivisor_generator hL D y hy
    have hBV : B.1 ≤ V := (show B.1 ≤ D.1 from hBD).trans hDV
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.le_nonvanishingLocus (L ^ n) V s B hBV ?_ hyB
    have h1 : (L ^ n).ideal B = Ideal.span {h ^ n} := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_pow_apply, hIr]; exact Ideal.span_singleton_pow h n
    have h2 : (L ^ (n * k)).ideal B = Ideal.span {h ^ (n * k)} := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_pow_apply, hIr]; exact Ideal.span_singleton_pow h _
    have h3 : (L ^ (n * k)).ideal B =
        Ideal.span {(W.presheaf.map (homOfLE hBV).op s) ^ k} := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_eq_span_map_of_ideal_eq_span _ hBD hD, map_pow, map_pow]
      erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE (Y := W) hBD hDV s]
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (h1 ▸ hs B hBV)
    have hmem : h ^ (n * k) ∈ Ideal.span {(W.presheaf.map (homOfLE hBV).op s) ^ k} := by
      rw [← h3, h2]; exact Ideal.mem_span_singleton_self _
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hmem
    have hnz : h ^ (n * k) ∈ nonZeroDivisors Γ(W, B.1) := pow_mem hh _
    have e1 : (w * u ^ k - 1) * h ^ (n * k) = 0 := by
      rw [← hu, mul_pow, ← pow_mul] at hw
      linear_combination hw
    have e2 : w * u ^ k = 1 := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hnz).2 _ e1)
    have hunit : IsUnit u := by
      have : IsUnit (u ^ k) := ⟨⟨u ^ k, w, by rw [mul_comm]; exact e2, e2⟩, rfl⟩
      exact (isUnit_pow_iff (by omega)).mp this
    rw [h1, ← hu, Ideal.span_singleton_mul_left_unit hunit]
  · refine iSup_le fun D => iSup_le fun hDV => iSup_le fun hD => ?_
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.le_nonvanishingLocus (L ^ (n * k)) V (s ^ k) D hDV
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.pow_pow_eq_pow_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_pow_apply, hD, Ideal.span_singleton_pow, map_pow]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowersAndNonZeroDivisors
