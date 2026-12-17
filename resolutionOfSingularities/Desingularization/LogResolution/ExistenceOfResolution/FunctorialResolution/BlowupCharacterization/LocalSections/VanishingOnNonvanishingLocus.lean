import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.LocalGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.VanishingOnNonvanishingLocus
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

variable {W : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.section_ext_of_germ_eq {V : W.Opens} (a b : Γ(W, V)) (h : ∀ y (hy : y ∈ V), W.presheaf.germ V y hy a = W.presheaf.germ V y hy b) :
    a = b :=
  TopCat.Presheaf.section_ext W.sheaf V a b h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_local_pow_mul_eq_zero (L : W.IdealSheafData) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) (n : ℕ) {V : W.Opens} {s r : Γ(W, V)}
    (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) V) (hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) V s ≤ V) (hr : W.presheaf.map (homOfLE hle).op r = 0)
    (z : W) (hz : z ∈ V) :
    ∃ (U : W.affineOpens) (hUV : U.1 ≤ V) (e : ℕ), z ∈ U.1 ∧
      W.presheaf.map (homOfLE hUV).op (s ^ e * r) = 0 := by
  obtain ⟨U, hUV, h, u, hzU, -, -, hsu, hD, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_local_generator_of_mem_idealSections_pow L hL n hs z hz
  have hDU : W.basicOpen u ≤ U.1 := W.basicOpen_le u
  have H : W.presheaf.map (homOfLE hDU).op (W.presheaf.map (homOfLE hUV).op r) = 0 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_homOfLE_map_homOfLE, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_homOfLE_map_homOfLE hD hle, hr, map_zero]
  obtain ⟨e, he⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact W U.2.isCompact
    (W.presheaf.map (homOfLE hUV).op r) u H
  refine ⟨U, hUV, e, hzU, ?_⟩
  rw [map_mul, map_pow, hsu, mul_pow, mul_comm (u ^ e), mul_assoc, he, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.pow_mul_eq_zero_of_vanishing : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowerKillsSectionZeroOnNonvanishingLocus.{u} := by
  intro W L hL n V hn hV s r hs hle hr
  have key : ∀ z : V, ∃ (U : W.affineOpens) (hUV : U.1 ≤ V) (e : ℕ), (z : W) ∈ U.1 ∧
      W.presheaf.map (homOfLE hUV).op (s ^ e * r) = 0 := fun z =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_local_pow_mul_eq_zero L hL n hs hle hr z z.2
  choose U hUV e hzU hzero using key
  obtain ⟨t, ht⟩ := hV.elim_finite_subcover (fun z : V => ((U z).1 : Set W)) (fun z => (U z).1.2)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hzU ⟨y, hy⟩⟩)
  refine ⟨t.sup e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.section_ext_of_germ_eq _ _ fun y hy => ?_⟩
  obtain ⟨z, hzt, hyz⟩ := Set.mem_iUnion₂.mp (ht hy)
  have hez : e z ≤ t.sup e := Finset.le_sup hzt
  have h1 : s ^ t.sup e * r = s ^ (t.sup e - e z) * (s ^ e z * r) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hez]
  have h2 : W.presheaf.germ V y hy (s ^ e z * r) = 0 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE (hUV z) y hyz, hzero z, map_zero]
  rw [h1, map_mul, h2, mul_zero, map_zero]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.pow_mul_eq_zero_of_zero_on_nonvanishingLocus : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowerKillsSectionZeroOnNonvanishingLocus.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.pow_mul_eq_zero_of_vanishing

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.VanishingOnNonvanishingLocus
