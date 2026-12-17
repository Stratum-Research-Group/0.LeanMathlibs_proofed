import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.LocalGenerators
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

variable {W : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.isUnit_map_basicOpen {U : W.Opens} (f : Γ(W, U)) (h : W.basicOpen f ≤ U) :
    IsUnit (W.presheaf.map (homOfLE h).op f) :=
  W.toRingedSpace.isUnit_res_basicOpen f

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.ideal_eq_span_map_of_le (I : W.IdealSheafData) {U V : W.affineOpens} (hUV : U.1 ≤ V.1) {f : Γ(W, V.1)}
    (hf : I.ideal V = Ideal.span {f}) :
    I.ideal U = Ideal.span {W.presheaf.map (homOfLE hUV).op f} := by
  rw [← I.map_ideal (U := U) (V := V) hUV, hf, Ideal.map_span, Set.image_singleton]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_local_generator_of_mem_idealSections_pow (L : W.IdealSheafData) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) (n : ℕ) {V : W.Opens} {s : Γ(W, V)}
    (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) V) (z : W) (hz : z ∈ V) :
    ∃ (U : W.affineOpens) (hUV : U.1 ≤ V) (h u : Γ(W, U.1)), z ∈ U.1 ∧
      (L ^ n).ideal U = Ideal.span {h} ∧ h ∈ nonZeroDivisors Γ(W, U.1) ∧
      W.presheaf.map (homOfLE hUV).op s = u * h ∧
      W.basicOpen u ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) V s ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) V s ⊓ U.1 ≤ W.basicOpen u := by
  obtain ⟨U0, f, hzU0, hf, hLf⟩ := hL z
  obtain ⟨g, hgV, hzg⟩ := U0.2.exists_basicOpen_le (V := V) ⟨z, hz⟩ hzU0
  let U : W.affineOpens := ⟨W.basicOpen g, U0.2.basicOpen g⟩
  have hUU0 : U.1 ≤ U0.1 := W.basicOpen_le g
  have hLU : L.ideal U = Ideal.span {W.presheaf.map (homOfLE hUU0).op f} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.ideal_eq_span_map_of_le L hUU0 hLf
  set f' := W.presheaf.map (homOfLE hUU0).op f with hf'
  have hf'nzd : f' ∈ nonZeroDivisors Γ(W, U.1) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_mem_nonZeroDivisors_basicOpen U0.2 g hf (W.basicOpen_le g)
  have hLnU : ∀ D : W.affineOpens, (L ^ n).ideal D = L.ideal D ^ n := fun D => by
    rw [Scheme.IdealSheafData.ideal_pow]; rfl
  have hLn : (L ^ n).ideal U = Ideal.span {f' ^ n} := by
    rw [hLnU, hLU, Ideal.span_singleton_pow]
  have hsU : W.presheaf.map (homOfLE hgV).op s ∈ (L ^ n).ideal U := hs U hgV
  rw [hLn] at hsU
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hsU
  have hhnzd : f' ^ n ∈ nonZeroDivisors Γ(W, U.1) := pow_mem hf'nzd n
  refine ⟨U, hgV, f' ^ n, u, hzg, hLn, hhnzd, hu.symm, ?_, ?_⟩
  · have hDU : W.basicOpen u ≤ U.1 := W.basicOpen_le u
    let D : W.affineOpens := ⟨W.basicOpen u, U.2.basicOpen u⟩
    have hDU' : D.1 ≤ U.1 := hDU
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.le_nonvanishingLocus_of_ideal_eq_span _ V s D (hDU.trans hgV) ?_
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.ideal_eq_span_map_of_le (L ^ n) hDU' hLn, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_homOfLE_map_homOfLE hDU hgV, ← hu, map_mul,
      Ideal.span_singleton_mul_left_unit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.isUnit_map_basicOpen u hDU)]
  · rintro z' ⟨hz'nv, hz'U⟩
    obtain ⟨O, hOV, hOe, hz'O⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff _ V s z').mp hz'nv
    obtain ⟨g', hg'O, hz'g'⟩ := U.2.exists_basicOpen_le (V := O.1) ⟨z', hz'O⟩ hz'U
    let D : W.affineOpens := ⟨W.basicOpen g', U.2.basicOpen g'⟩
    have hDU : D.1 ≤ U.1 := W.basicOpen_le g'
    have hDO : D.1 ≤ O.1 := hg'O
    have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.ideal_eq_span_map_of_le (L ^ n) hDO hOe
    have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.ideal_eq_span_map_of_le (L ^ n) hDU hLn
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_homOfLE_map_homOfLE] at e1
    have e3 : W.presheaf.map (homOfLE (hDO.trans hOV)).op s =
        W.presheaf.map (homOfLE hDU).op u * W.presheaf.map (homOfLE hDU).op (f' ^ n) := by
      rw [← map_mul, hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_homOfLE_map_homOfLE]
    rw [e1, e3] at e2
    set r := W.presheaf.map (homOfLE hDU).op u
    set hD := W.presheaf.map (homOfLE hDU).op (f' ^ n)
    have hmem : hD ∈ Ideal.span {r * hD} := by rw [e2]; exact Ideal.mem_span_singleton_self _
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
    have hDnzd : hD ∈ nonZeroDivisors Γ(W, D.1) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_mem_nonZeroDivisors_basicOpen U.2 g' hhnzd hDU
    have h1 : (a * r - 1) * hD = 0 := by linear_combination ha
    have h2 : a * r - 1 = 0 := (mem_nonZeroDivisors_iff.mp hDnzd).2 _ h1
    have hunit : IsUnit r := IsUnit.of_mul_eq_one_right a (by linear_combination h2)
    have hz'r : z' ∈ W.basicOpen r := by rw [W.basicOpen_of_isUnit hunit]; exact hz'g'
    rw [Scheme.basicOpen_res] at hz'r
    exact hz'r.2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.LocalGenerators
