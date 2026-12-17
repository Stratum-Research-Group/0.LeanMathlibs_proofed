import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.LocalGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowersAndNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusProducts
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.presheaf_map_refl {W : Scheme.{u}} (D : W.Opens) (g : Γ(W, D)) :
    W.presheaf.map (homOfLE (le_refl D)).op g = g := by
  have e : (homOfLE (le_refl D)).op = 𝟙 (Opposite.op D) := Subsingleton.elim _ _
  rw [e, W.presheaf.map_id]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_mem_nonZeroDivisors {W : Scheme.{u}} {I : W.IdealSheafData} (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I) (D : W.affineOpens)
    (g : Γ(W, D.1)) (hg : I.ideal D = Ideal.span {g}) : g ∈ nonZeroDivisors Γ(W, D.1) := by
  have hs : g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I D.1 := fun O hO => by
    rw [← I.map_ideal (U := O) (V := D) hO, hg]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self g)
  have hle : D.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I D.1 g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.le_nonvanishingLocus I D.1 g D le_rfl (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.presheaf_map_refl, hg])
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.map_mem_nonZeroDivisors_on_nonvanishingLocus W I hI D.1 g hs D le_rfl hle
  rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.presheaf_map_refl] at this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.inf_generator_locus_le_mul {W : Scheme.{u}} (I J : W.IdealSheafData) (V : W.Opens) (a b : Γ(W, V)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V a ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus J V b ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (I * J) V (a * b) := by
  rintro z ⟨ha, hb⟩
  obtain ⟨O1, hO1, he1, hz1⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff I V a z).mp ha
  obtain ⟨O2, hO2, he2, hz2⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff J V b z).mp hb
  obtain ⟨D, hzD, hD1, hD2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_affineOpen_le_inf z hz1 hz2
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff _ V _ z).mpr ⟨D, hD1.trans hO1, ?_, hzD⟩
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.ideal_eq_span_map_of_le I hD1 he1
  have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.ideal_eq_span_map_of_le J hD2 he2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_homOfLE_map_homOfLE] at e1 e2
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, e1, e2, Ideal.span_singleton_mul_span_singleton, map_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_mul_le_left {W : Scheme.{u}} (I J : W.IdealSheafData) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor J) (V : W.Opens) (a b : Γ(W, V)) (ha : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V) (hb : b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections J V) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (I * J) V (a * b) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V a := by
  intro z hz
  obtain ⟨O, hOV, hOe, hzO⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff _ V _ z).mp hz
  have ha1 : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (I ^ 1) V := by rwa [pow_one]
  have hb1 : b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (J ^ 1) V := by rwa [pow_one]
  obtain ⟨U, hUV, h, u, hzU, hLn, -, hsu, hD, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_local_generator_of_mem_idealSections_pow I hI 1 ha1 z (hOV hzO)
  obtain ⟨U', hUV', h', u', hzU', hLn', -, hsu', -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_local_generator_of_mem_idealSections_pow J hJ 1 hb1 z (hOV hzO)
  rw [pow_one] at hLn hLn' hD
  obtain ⟨D, hzD, hDO, hDU'⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_affineOpen_le_inf (V := U'.1) z (show z ∈ O.1 ⊓ U.1 from ⟨hzO, hzU⟩) hzU'
  have hDU : D.1 ≤ U.1 := hDO.trans inf_le_right
  have hDO' : D.1 ≤ O.1 := hDO.trans inf_le_left
  have eI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.ideal_eq_span_map_of_le I hDU hLn
  have eJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.ideal_eq_span_map_of_le J hDU' hLn'
  have eO := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.ideal_eq_span_map_of_le _ hDO' hOe
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_homOfLE_map_homOfLE] at eO
  have hnI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_mem_nonZeroDivisors hI D _ eI
  have hnJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_mem_nonZeroDivisors hJ D _ eJ
  have ea : W.presheaf.map (homOfLE (hDU.trans hUV)).op a =
      W.presheaf.map (homOfLE hDU).op u * W.presheaf.map (homOfLE hDU).op h := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_homOfLE_map_homOfLE hDU hUV, hsu, map_mul]
  have eb : W.presheaf.map (homOfLE (hDU'.trans hUV')).op b =
      W.presheaf.map (homOfLE hDU').op u' * W.presheaf.map (homOfLE hDU').op h' := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_homOfLE_map_homOfLE hDU' hUV', hsu', map_mul]
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, eI, eJ, Ideal.span_singleton_mul_span_singleton,
    map_mul, ea, eb] at eO
  set x := W.presheaf.map (homOfLE hDU).op h * W.presheaf.map (homOfLE hDU').op h'
  have hx : x ∈ nonZeroDivisors Γ(W, D.1) := mul_mem hnI hnJ
  have hmem : x ∈ Ideal.span {W.presheaf.map (homOfLE hDU).op u * W.presheaf.map (homOfLE hDU).op h *
      (W.presheaf.map (homOfLE hDU').op u' * W.presheaf.map (homOfLE hDU').op h')} := by
    rw [← eO]; exact Ideal.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  have h1 : (c * W.presheaf.map (homOfLE hDU).op u * W.presheaf.map (homOfLE hDU').op u' - 1) * x = 0 := by
    simp only [x]; linear_combination hc
  have h2 := (mem_nonZeroDivisors_iff.mp hx).2 _ h1
  have hunit : IsUnit (W.presheaf.map (homOfLE hDU).op u) :=
    IsUnit.of_mul_eq_one (c * W.presheaf.map (homOfLE hDU').op u') (by linear_combination h2)
  have hzb : z ∈ W.basicOpen (W.presheaf.map (homOfLE hDU).op u) := by
    rw [W.basicOpen_of_isUnit hunit]; exact hzD
  rw [Scheme.basicOpen_res] at hzb
  exact hD hzb.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_mul : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusMul.{u} := by
  intro W I J hI hJ V a b ha hb
  refine le_antisymm (le_inf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_mul_le_left I J hI hJ V a b ha hb) ?_) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.inf_generator_locus_le_mul I J V a b)
  rw [mul_comm I J, mul_comm a b]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_mul_le_left J I hJ hI V b a hb ha

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusProducts
