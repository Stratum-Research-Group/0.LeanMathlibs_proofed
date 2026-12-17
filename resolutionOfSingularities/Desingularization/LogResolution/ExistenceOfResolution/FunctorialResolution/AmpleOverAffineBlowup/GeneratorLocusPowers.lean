import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.ChartPreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.NonZeroDivisorGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.GeneratorLocusPowers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.generator_locus_pow_succ_mul_eq_basicOpen {P : Scheme.{u}} (L : P.IdealSheafData) (hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L)
    (N : P.Opens) (hN : IsAffineOpen N) (g : Γ(P, ⊤)) (hg : g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections L ⊤) (hnv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus L ⊤ g = N)
    (hLN : L.ideal ⟨N, hN⟩ = Ideal.span {P.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op g})
    (k : ℕ) (t : Γ(P, ⊤)) (ht : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ k) ⊤) (f : Γ(P, N))
    (hteq : P.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op t =
      P.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op g ^ k * f) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ (k + 1)) ⊤ (g * t) = P.basicOpen f := by
  apply le_antisymm
  · intro z hz
    obtain ⟨O1, hO1, he1, hzO1⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff _ _ _ z).mp hz
    obtain ⟨B, hBO1, hzB, lam, hlam, hLB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.exists_affineOpen_nonZeroDivisor_generator hEC O1 z hzO1
    have hB : B.1 ≤ (⊤ : P.Opens) := le_top
    have e1 : (L ^ (k + 1)).ideal B = Ideal.span {P.presheaf.map (homOfLE hB).op (g * t)} := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_eq_span_map_of_ideal_eq_span (L ^ (k + 1)) hBO1 he1]
      congr 2
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    have e2 : (L ^ (k + 1)).ideal B = Ideal.span {lam ^ (k + 1)} := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_pow_apply, hLB, Ideal.span_singleton_pow]
    have hgB : P.presheaf.map (homOfLE hB).op g ∈ L.ideal B := hg B hB
    have htB : P.presheaf.map (homOfLE hB).op t ∈ (L ^ k).ideal B := ht B hB
    rw [hLB] at hgB
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_pow_apply, hLB, Ideal.span_singleton_pow] at htB
    obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.mp hgB
    obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp htB
    have hlm : lam ^ (k + 1) ∈ Ideal.span {P.presheaf.map (homOfLE hB).op (g * t)} := by
      rw [← e1, e2]; exact Ideal.mem_span_singleton_self _
    obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.mp hlm
    rw [map_mul, ← hα, ← hβ] at hγ
    have hnz : lam ^ (k + 1) ∈ nonZeroDivisors Γ(P, B.1) := pow_mem hlam _
    have h1 : γ * α * β = 1 := by
      have : (γ * α * β - 1) * lam ^ (k + 1) = 0 := by linear_combination hγ
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hnz).2 _ this)
    have hαu : IsUnit α := isUnit_iff_exists_inv.mpr ⟨γ * β, by rw [← h1]; ring⟩
    have hβu : IsUnit β := isUnit_iff_exists_inv.mpr ⟨γ * α, by rw [← h1]; ring⟩
    have hLBg : L.ideal B = Ideal.span {P.presheaf.map (homOfLE hB).op g} := by
      rw [hLB, ← hα, Ideal.span_singleton_mul_left_unit hαu]
    have hBN : B.1 ≤ N := hnv ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.le_nonvanishingLocus L ⊤ g B hB hLBg
    have htB' : P.presheaf.map (homOfLE hB).op t =
        (P.presheaf.map (homOfLE hB).op g) ^ k * P.presheaf.map (homOfLE hBN).op f := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE hBN (le_top : N ≤ ⊤) t, hteq, map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE]
    rw [← hβ, ← hα, mul_pow] at htB'
    have hc : β = α ^ k * P.presheaf.map (homOfLE hBN).op f := by
      have hnzk : lam ^ k ∈ nonZeroDivisors Γ(P, B.1) := pow_mem hlam _
      have : (β - α ^ k * P.presheaf.map (homOfLE hBN).op f) * lam ^ k = 0 := by
        linear_combination htB'
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hnzk).2 _ this)
    have hfu : IsUnit (P.presheaf.map (homOfLE hBN).op f) :=
      isUnit_of_mul_isUnit_right (hc ▸ hβu)
    have hbo := P.basicOpen_res (homOfLE hBN).op (f := f)
    rw [P.basicOpen_of_isUnit hfu] at hbo
    have : z ∈ (B.1 ⊓ P.basicOpen f : P.Opens) := by rw [← hbo]; exact hzB
    exact this.2
  · have hDN : P.basicOpen f ≤ N := P.basicOpen_le f
    let D : P.affineOpens := ⟨P.basicOpen f, hN.basicOpen f⟩
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.le_nonvanishingLocus (L ^ (k + 1)) ⊤ (g * t) D le_top ?_
    have hD : D.1 ≤ (⊤ : P.Opens) := le_top
    have hLD : L.ideal D = Ideal.span {P.presheaf.map (homOfLE hD).op g} := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_eq_span_map_of_ideal_eq_span L (W := ⟨N, hN⟩) hDN hLN]
      congr 2
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    have htD : P.presheaf.map (homOfLE hD).op t =
        (P.presheaf.map (homOfLE hD).op g) ^ k * P.presheaf.map (homOfLE hDN).op f := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE hDN (le_top : N ≤ ⊤) t, hteq, map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE]
    have hfu : IsUnit (P.presheaf.map (homOfLE hDN).op f) := P.toRingedSpace.isUnit_res_basicOpen f
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_pow_apply, hLD, Ideal.span_singleton_pow, map_mul, htD, ← mul_assoc, ← pow_succ',
      Ideal.span_singleton_mul_right_unit hfu]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverAffineBlowup.GeneratorLocusPowers
