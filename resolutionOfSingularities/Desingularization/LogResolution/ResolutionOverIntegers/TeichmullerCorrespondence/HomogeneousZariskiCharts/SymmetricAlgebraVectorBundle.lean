import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RestrictedPolynomialBundle
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraIsVectorBundle
open MvPolynomial
universe u
variable {Λ : Type u} [CommRing Λ] {r N₀ m' : ℕ}
variable (II : Ideal (PresentationRing Λ r N₀)) (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀))

theorem isRegularRing_quotient_symmetricAlgebraIdeal [IsNoetherianRing Λ] [hII : II.IsPrime] (hidem : ∀ i j, (E * E - E) i j ∈ II)
    [IsRegularRing (PresentationRing Λ r N₀ ⧸ II)] : IsRegularRing (PresentationRing Λ r (N₀ + m') ⧸ symmetricAlgebraIdeal II E) := by
  have := isPrime_symmetricAlgebraIdeal II E hidem
  rw [isRegularRing_iff]
  intro P hP
  set P' := P.comap (Ideal.Quotient.mk (symmetricAlgebraIdeal II E)) with hP'
  have hP'p : P'.IsPrime := Ideal.comap_isPrime _ _
  set Q := P'.comap (symInclusion (m' := m')).toRingHom with hQdef
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQ : II ≤ Q := by
    rw [← comap_symmetricAlgebraIdeal II E hidem]
    apply Ideal.comap_mono
    intro x hx
    rw [hP', Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact P.zero_mem
  obtain ⟨J, hJ, hc, hinj⟩ := exists_localFrame_of_le II E hidem Q hQ
  set H := Ideal.Quotient.mk (symmetricAlgebraIdeal II E) (symInclusion (m' := m') (topLeftBlock E J).det) with hHdef
  have hHP : H ∉ P := hJ
  have homega := restrictedPolynomialToBundle_injective II E hidem J hinj
  set ω := restrictedPolynomialToBundle II E J with hωdef
  set P'' := P.comap ω with hP''
  have hP''p : P''.IsPrime := Ideal.comap_isPrime _ _
  let _ : Algebra (MvPolynomial J (PresentationRing Λ r N₀ ⧸ II)) (Localization.AtPrime P) :=
    ((algebraMap _ (Localization.AtPrime P)).comp ω).toAlgebra
  have halg : ∀ y, algebraMap (MvPolynomial J (PresentationRing Λ r N₀ ⧸ II)) (Localization.AtPrime P) y =
      algebraMap (PresentationRing Λ r (N₀ + m') ⧸ symmetricAlgebraIdeal II E) (Localization.AtPrime P) (ω y) := fun _ => rfl
  have hdom : IsDomain (PresentationRing Λ r (N₀ + m') ⧸ symmetricAlgebraIdeal II E) := Ideal.Quotient.isDomain _
  have hloc : IsLocalization P''.primeCompl (Localization.AtPrime P) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
    · rw [halg]
      exact IsLocalization.map_units (Localization.AtPrime P) (⟨ω y, y.2⟩ : P.primeCompl)
    · obtain ⟨⟨x, t⟩, hz⟩ := IsLocalization.surj P.primeCompl z
      obtain ⟨kx, hx⟩ := exists_pow_mul_mem_range II E J (topLeftBlock E J).det hc x
      obtain ⟨kt, ht⟩ := exists_pow_mul_mem_range II E J (topLeftBlock E J).det hc t
      obtain ⟨u, hu⟩ := RingHom.mem_range.1 hx
      obtain ⟨w, hw⟩ := RingHom.mem_range.1 ht
      set Hh : MvPolynomial J (PresentationRing Λ r N₀ ⧸ II) := C (Ideal.Quotient.mk II (topLeftBlock E J).det)
      have hωH : ω Hh = H := restrictedPolynomialToBundle_C II E J _
      have hmem : w * Hh ^ kx ∈ P''.primeCompl := by
        show ω (w * Hh ^ kx) ∉ P
        rw [map_mul, map_pow, hw, hωH]
        intro hm
        rcases hP.mem_or_mem hm with h1 | h1
        · rcases hP.mem_or_mem h1 with h2 | h2
          · exact hHP (hP.mem_of_pow_mem _ h2)
          · exact t.2 h2
        · exact hHP (hP.mem_of_pow_mem _ h1)
      have hu' : ω u = H ^ kx * x := hu
      have hw' : ω w = H ^ kt * t := hw
      refine ⟨⟨u * Hh ^ kt, ⟨_, hmem⟩⟩, ?_⟩
      simp only at hz
      simp only [halg, map_mul, map_pow, hu', hw', hωH]
      rw [← hz]
      ring
    · rw [halg, halg] at hxy
      obtain ⟨c, hc'⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) hxy
      have hc0 : (c : PresentationRing Λ r (N₀ + m') ⧸ symmetricAlgebraIdeal II E) ≠ 0 := fun h0 => c.2 (h0 ▸ P.zero_mem)
      have : ω x = ω y := mul_left_cancel₀ hc0 hc'
      exact ⟨1, by rw [homega this]⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv P''.primeCompl (Localization.AtPrime P'') (Localization.AtPrime P)).toRingEquiv

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraIsVectorBundle

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SymmetricAlgebraIsVectorBundle
universe u

theorem symmetricAlgebraIsVectorBundle : SymmetricAlgebraIsVectorBundle.{u} := by
  intro Λ _ _ r N₀ m' M _ w d II E hII hidem hE _
  refine ⟨isPrime_symmetricAlgebraIdeal II E hidem, comap_symmetricAlgebraIdeal II E hidem, fun Q hQ hle => exists_prime_comap_symInclusion_eq II E Q hQ hle, ?_, ?_⟩
  · intro Q hQ hle
    obtain ⟨J, hJ, hc, hinj⟩ := exists_localFrame_of_le II E hidem Q hle
    refine ⟨(SymmetricAlgebraIsVectorBundle.topLeftBlock E J).det, J, hJ, isWeightedHomogeneous_det_topLeftBlock E w d hE J, fun i hi => ?_, fun g hg => ⟨0, ?_⟩⟩
    · obtain ⟨c, hc'⟩ := hc i hi
      exact ⟨1, c, by rw [pow_one]; exact hc'⟩
    · rw [pow_zero, one_mul]
      exact mem_map_symBaseInclusion_of_injective II E hidem J hinj g hg
  · intro hreg
    exact isRegularRing_quotient_symmetricAlgebraIdeal II E hidem

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
