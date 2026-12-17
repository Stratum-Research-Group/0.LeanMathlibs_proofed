import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.DifferentialCriterion
section

open IsLocalRing KaehlerDifferential TensorProduct

universe u

section
variable {L K : Type u} [CommRing L] [Field K] [Algebra L K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.kerCotangent_injective_of_section (R₀ : Type*) [CommRing R₀] [Algebra R₀ L] [Algebra R₀ K] [IsScalarTower R₀ L K]
    (hs : Function.Surjective (algebraMap L K))
    (sec : K →ₐ[R₀] L ⧸ RingHom.ker (algebraMap L K) ^ 2)
    (hsec : (IsScalarTower.toAlgHom R₀ L K).kerSquareLift.comp sec = AlgHom.id R₀ K) :
    Function.Injective (kerCotangentToTensor R₀ L K) := by
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := R₀) (P := L) (S := K) hs).symm ⟨sec, hsec⟩
  exact Function.LeftInverse.injective (g := l) fun x => LinearMap.congr_fun hl x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.exists_section_of_formallySmooth (R₀ : Type*) [CommRing R₀] [Algebra R₀ L] [Algebra R₀ K] [IsScalarTower R₀ L K]
    [Algebra.FormallySmooth R₀ K] (hs : Function.Surjective (algebraMap L K)) :
    ∃ sec : K →ₐ[R₀] L ⧸ RingHom.ker (algebraMap L K) ^ 2,
      (IsScalarTower.toAlgHom R₀ L K).kerSquareLift.comp sec = AlgHom.id R₀ K := by
  refine ⟨Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R₀ K)
    (IsScalarTower.toAlgHom R₀ L K).kerSquareLift ?_ ?_, Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _⟩
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  · refine ⟨2, ?_⟩
    have h1 := Ideal.cotangentIdeal_square (RingHom.ker (algebraMap L K))
    have h2 := AlgHom.ker_kerSquareLift (IsScalarTower.toAlgHom R₀ L K)
    rw [Ideal.zero_eq_bot]
    erw [h2]
    exact h1

end

section
variable {S : Type u} [CommRing S] (P : Ideal S) [P.IsPrime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.map_le_maximalIdeal (J₀ : Ideal S) (h : J₀ ≤ P) :
    J₀.map (algebraMap S (Localization.AtPrime P)) ≤ maximalIdeal (Localization.AtPrime P) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono h

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.residueAlgebra (J₀ : Ideal S) (h : J₀ ≤ P) :
    Algebra (Localization.AtPrime P ⧸ J₀.map (algebraMap S (Localization.AtPrime P)))
      (ResidueField (Localization.AtPrime P)) :=
  (Ideal.Quotient.lift _ (algebraMap (Localization.AtPrime P) (ResidueField (Localization.AtPrime P)))
    (fun a ha => by
      rw [ResidueField.algebraMap_eq, residue_eq_zero_iff]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.map_le_maximalIdeal P J₀ h ha)).toAlgebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.residueAlgebra_surjective (J₀ : Ideal S) (h : J₀ ≤ P) :
    letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.residueAlgebra P J₀ h; Function.Surjective (algebraMap
      (Localization.AtPrime P ⧸ J₀.map (algebraMap S (Localization.AtPrime P)))
      (ResidueField (Localization.AtPrime P))) := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.residueAlgebra P J₀ h
  intro y
  obtain ⟨x, rfl⟩ := residue_surjective y
  exact ⟨Ideal.Quotient.mk _ x, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differential_criterion_baseChange (J₀ : Ideal S) (hJ : J₀ ≤ P)
    (hinj : letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.residueAlgebra P J₀ hJ; Function.Injective (kerCotangentToTensor ℤ
      (Localization.AtPrime P ⧸ J₀.map (algebraMap S (Localization.AtPrime P)))
      (ResidueField (Localization.AtPrime P))))
    (g : S) (hg : g ∈ P) (hD : KaehlerDifferential.D ℤ S g ∈ P • (⊤ : Submodule S Ω[S⁄ℤ])) :
    ∃ t ∉ P, t * g ∈ P ^ 2 ⊔ J₀ := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.residueAlgebra P J₀ hJ
  set L := Localization.AtPrime P ⧸ J₀.map (algebraMap S (Localization.AtPrime P)) with hL
  have hx : algebraMap S L g ∈ RingHom.ker (algebraMap L (ResidueField (Localization.AtPrime P))) := by
    rw [RingHom.mem_ker]
    change algebraMap (Localization.AtPrime P) (ResidueField (Localization.AtPrime P))
      (algebraMap S (Localization.AtPrime P) g) = 0
    rw [ResidueField.algebraMap_eq, residue_eq_zero_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P]
    exact hg
  have h0 : kerCotangentToTensor ℤ L (ResidueField (Localization.AtPrime P))
      ((RingHom.ker (algebraMap L (ResidueField (Localization.AtPrime P)))).toCotangent ⟨_, hx⟩) = 0 := by
    rw [kerCotangentToTensor_toCotangent]
    change (1 : ResidueField (Localization.AtPrime P)) ⊗ₜ[L]
      KaehlerDifferential.D ℤ L (algebraMap S L g) = 0
    rw [← KaehlerDifferential.map_D ℤ ℤ S L]
    refine Submodule.smul_induction_on hD ?_ ?_
    · intro r hr n _
      rw [LinearMap.map_smul, ← algebraMap_smul L r, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      have : algebraMap L (ResidueField (Localization.AtPrime P)) (algebraMap S L r) = 0 := by
        change algebraMap (Localization.AtPrime P) (ResidueField (Localization.AtPrime P))
          (algebraMap S (Localization.AtPrime P) r) = 0
        rw [ResidueField.algebraMap_eq, residue_eq_zero_iff,
          IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P]
        exact hr
      rw [this, TensorProduct.zero_tmul]
    · intro x y hx hy
      rw [map_add, TensorProduct.tmul_add, hx, hy, add_zero]
  have h1 := hinj (h0.trans (map_zero _).symm)
  rw [Ideal.toCotangent_eq_zero] at h1
  have hker : RingHom.ker (algebraMap L (ResidueField (Localization.AtPrime P))) =
      (maximalIdeal (Localization.AtPrime P)).map
        (Ideal.Quotient.mk (J₀.map (algebraMap S (Localization.AtPrime P)))) := by
    have := Ideal.ker_quotient_lift (I := J₀.map (algebraMap S (Localization.AtPrime P)))
      (algebraMap (Localization.AtPrime P) (ResidueField (Localization.AtPrime P))) (fun a ha => by
      rw [RingHom.mem_ker, ResidueField.algebraMap_eq, residue_eq_zero_iff]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.map_le_maximalIdeal P J₀ hJ ha)
    have hk : RingHom.ker (algebraMap (Localization.AtPrime P) (ResidueField (Localization.AtPrime P))) =
        maximalIdeal (Localization.AtPrime P) := by
      ext y; rw [RingHom.mem_ker, ResidueField.algebraMap_eq, residue_eq_zero_iff]
    exact this.trans (congrArg _ hk)
  have h2 : algebraMap S (Localization.AtPrime P) g ∈
      (P ^ 2 ⊔ J₀).map (algebraMap S (Localization.AtPrime P)) := by
    have h3 : Ideal.Quotient.mk (J₀.map (algebraMap S (Localization.AtPrime P)))
        (algebraMap S (Localization.AtPrime P) g) ∈
        ((maximalIdeal (Localization.AtPrime P)) ^ 2).map
          (Ideal.Quotient.mk (J₀.map (algebraMap S (Localization.AtPrime P)))) := by
      rw [Ideal.map_pow, ← hker]; exact h1
    rw [Ideal.mem_quotient_iff_mem_sup, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
      ← Ideal.map_sup] at h3
    exact h3
  rw [IsLocalization.mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P)] at h2
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, he⟩ := h2
  simp only at he
  rw [← map_mul, IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)] at he
  obtain ⟨⟨c, hc⟩, he⟩ := he
  refine ⟨c * s, fun hcs => ?_, ?_⟩
  · rcases Ideal.IsPrime.mem_or_mem ‹_› hcs with h | h
    · exact hc h
    · exact hs h
  · have : c * s * g = c * a := by simpa [mul_comm, mul_left_comm, mul_assoc] using he
    rw [this]
    exact Ideal.mul_mem_left _ _ ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.exists_mul_mem_sq_of_differential_mem [Algebra.EssFiniteType ℤ S] (hz : ∀ n : ℕ, n ≠ 0 → (n : S) ∉ P) (g : S) (hg : g ∈ P)
    (hD : KaehlerDifferential.D ℤ S g ∈ P • (⊤ : Submodule S Ω[S⁄ℤ])) : ∃ t ∉ P, t * g ∈ P ^ 2 := by
  have hJ : (⊥ : Ideal S) ≤ P := bot_le
  suffices hinj : (letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.residueAlgebra P ⊥ hJ; Function.Injective (kerCotangentToTensor ℤ
      (Localization.AtPrime P ⧸ (⊥ : Ideal S).map (algebraMap S (Localization.AtPrime P)))
      (ResidueField (Localization.AtPrime P)))) by
    obtain ⟨t, ht, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differential_criterion_baseChange P ⊥ hJ hinj g hg hD
    exact ⟨t, ht, by simpa using h⟩
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.residueAlgebra P ⊥ hJ
  have hs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.residueAlgebra_surjective P ⊥ hJ
  have : CharZero (ResidueField (Localization.AtPrime P)) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra hne
    have h1 : (n : ResidueField (Localization.AtPrime P)) =
        residue (Localization.AtPrime P) (algebraMap S (Localization.AtPrime P) (n : S)) := by simp
    rw [h1, residue_eq_zero_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P] at hn
    exact hz n hne hn
  have : Algebra.EssFiniteType ℤ (ResidueField (Localization.AtPrime P)) :=
    inferInstanceAs (Algebra.EssFiniteType ℤ
      (Localization.AtPrime P ⧸ maximalIdeal (Localization.AtPrime P)))
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ℚ)
    (A := ResidueField (Localization.AtPrime P)) (fun x => by simp)
  have : Algebra.EssFiniteType ℚ (ResidueField (Localization.AtPrime P)) :=
    Algebra.EssFiniteType.of_comp ℤ ℚ (ResidueField (Localization.AtPrime P))
  have : Algebra.FormallySmooth ℚ (ResidueField (Localization.AtPrime P)) :=
    Algebra.FormallySmooth.of_perfectField
  have : Algebra.FormallySmooth ℤ ℚ := Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors ℤ)
  have : Algebra.FormallySmooth ℤ (ResidueField (Localization.AtPrime P)) :=
    Algebra.FormallySmooth.comp ℤ ℚ (ResidueField (Localization.AtPrime P))
  have := IsScalarTower.of_algebraMap_eq (R := ℤ)
    (S := Localization.AtPrime P ⧸ (⊥ : Ideal S).map (algebraMap S (Localization.AtPrime P)))
    (A := ResidueField (Localization.AtPrime P)) (fun x => by simp)
  obtain ⟨sec, hsec⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.exists_section_of_formallySmooth ℤ hs
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.kerCotangent_injective_of_section ℤ hs sec hsec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.exists_mul_sub_mul_prime_mem_sq_of_differential_mem [Algebra.EssFiniteType ℤ S] (p : ℕ) [hp : Fact p.Prime] (hpP : (p : S) ∈ P) (g : S)
    (hg : g ∈ P) (hD : KaehlerDifferential.D ℤ S g ∈ P • (⊤ : Submodule S Ω[S⁄ℤ])) :
    ∃ t ∉ P, ∃ e, t * g - e * p ∈ P ^ 2 := by
  have hJ : Ideal.span {(p : S)} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hpP
  suffices hinj : (letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.residueAlgebra P _ hJ; Function.Injective (kerCotangentToTensor ℤ
      (Localization.AtPrime P ⧸ (Ideal.span {(p : S)}).map (algebraMap S (Localization.AtPrime P)))
      (ResidueField (Localization.AtPrime P)))) by
    obtain ⟨t, ht, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.differential_criterion_baseChange P _ hJ hinj g hg hD
    obtain ⟨a, ha, y, hy, hay⟩ := Submodule.mem_sup.mp h
    obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨t, ht, e, by rw [← hay]; simpa using ha⟩
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.residueAlgebra P _ hJ
  set L := Localization.AtPrime P ⧸ (Ideal.span {(p : S)}).map (algebraMap S (Localization.AtPrime P))
    with hL
  have hs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.residueAlgebra_surjective P _ hJ
  have hpL : (p : L) = 0 := by
    have : (p : L) = Ideal.Quotient.mk _ (algebraMap S (Localization.AtPrime P) (p : S)) := by simp
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  have hpK : (p : ResidueField (Localization.AtPrime P)) = 0 := by
    have : (p : ResidueField (Localization.AtPrime P)) =
        algebraMap L (ResidueField (Localization.AtPrime P)) (p : L) := by simp
    rw [this, hpL, map_zero]
  haveI : Nontrivial L := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal (Localization.AtPrime P)).ne_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.map_le_maximalIdeal P _ hJ))
  haveI : CharP L p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpL
  haveI : CharP (ResidueField (Localization.AtPrime P)) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).mpr hpK
  letI : Algebra (ZMod p) L := ZMod.algebra L p
  letI : Algebra (ZMod p) (ResidueField (Localization.AtPrime P)) :=
    ZMod.algebra (ResidueField (Localization.AtPrime P)) p
  haveI : IsScalarTower (ZMod p) L (ResidueField (Localization.AtPrime P)) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  haveI : Algebra.EssFiniteType ℤ (ResidueField (Localization.AtPrime P)) :=
    inferInstanceAs (Algebra.EssFiniteType ℤ
      (Localization.AtPrime P ⧸ maximalIdeal (Localization.AtPrime P)))
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ZMod p)
    (A := ResidueField (Localization.AtPrime P)) (fun x => by simp)
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ZMod p)
    (A := L ⧸ RingHom.ker (algebraMap L (ResidueField (Localization.AtPrime P))) ^ 2)
    (fun x => by simp)
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := L)
    (A := ResidueField (Localization.AtPrime P)) (fun x => by simp)
  haveI : Algebra.EssFiniteType (ZMod p) (ResidueField (Localization.AtPrime P)) :=
    Algebra.EssFiniteType.of_comp ℤ (ZMod p) (ResidueField (Localization.AtPrime P))
  haveI : Algebra.FormallySmooth (ZMod p) (ResidueField (Localization.AtPrime P)) :=
    Algebra.FormallySmooth.of_perfectField
  obtain ⟨sec, hsec⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.exists_section_of_formallySmooth (ZMod p) hs
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.kerCotangent_injective_of_section ℤ hs (sec.restrictScalars ℤ) ?_
  refine AlgHom.ext fun x => ?_
  have := congrArg (fun f => f x) hsec
  exact this

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetLinearIndependence.DifferentialCriterion
