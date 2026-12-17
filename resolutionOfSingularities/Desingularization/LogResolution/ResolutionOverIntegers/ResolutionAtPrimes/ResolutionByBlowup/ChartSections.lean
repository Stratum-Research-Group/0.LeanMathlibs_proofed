import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.AffineBlowupOpenImmersion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

theorem localization_mk_one_pow {A : Type u} [CommRing A] (S : Submonoid A) (x : A) (n : ℕ) :
    Localization.mk x (1 : S) ^ n = Localization.mk (x ^ n) (1 : S) := by
  rw [Localization.mk_one_eq_algebraMap, Localization.mk_one_eq_algebraMap, map_pow]

theorem val_chartRingHom {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I) (r : R) :
    (Desingularization.Blowup.chartRingHom I a r).val =
      Localization.mk ((Desingularization.Blowup.reesDegreeZeroEquiv I r : ↥(Desingularization.Blowup.reesGrading I 0)) : ↥(reesAlgebra I))
        (1 : ↥(Submonoid.powers (Desingularization.Blowup.reesGenerator I a))) := by
  rw [Desingularization.Blowup.chartRingHom_apply]
  rfl

theorem exists_mem_pow_mul_pow_eq_chartRingHom {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I)
    (z : HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I a)) :
    ∃ (n : ℕ) (r : R), r ∈ I ^ n ∧ z * Desingularization.Blowup.chartRingHom I a (a : R) ^ n = Desingularization.Blowup.chartRingHom I a r := by
  obtain ⟨k, hk⟩ := z.den_mem
  obtain ⟨s, hs, hnum⟩ := (Desingularization.Blowup.mem_reesGrading_iff_monomial I z.deg z.num).mp z.num_mem_deg
  have hdencoe : ((z.den : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial k ((a : R) ^ k) := by
    rw [← hk]
    simp [Desingularization.Blowup.reesGenerator_coe, Polynomial.monomial_pow]
  by_cases hik : z.deg = k
  · refine ⟨k, s, hik ▸ hs, ?_⟩
    apply HomogeneousLocalization.val_injective
    have key : z.num * ((Desingularization.Blowup.reesDegreeZeroEquiv I (a : R) : ↥(Desingularization.Blowup.reesGrading I 0)) : ↥(reesAlgebra I)) ^ k
        = z.den * ((Desingularization.Blowup.reesDegreeZeroEquiv I s : ↥(Desingularization.Blowup.reesGrading I 0)) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      push_cast
      rw [hnum, hdencoe, hik, Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe, Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe,
        ← Polynomial.C_pow, ← Polynomial.monomial_zero_left, ← Polynomial.monomial_zero_left,
        Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, mul_comm]
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, val_chartRingHom, localization_mk_one_pow, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simpa using key⟩
  · refine ⟨0, 0, Submodule.zero_mem _, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hak : (a : R) ^ k = 0 := by
      have h0 := (Desingularization.Blowup.mem_reesGrading_iff_coeff I z.deg z.den).mp z.den_mem_deg k (Ne.symm hik)
      rw [hdencoe] at h0
      simpa using h0
    have hden0 : (z.den : ↥(reesAlgebra I)) = 0 := by
      apply Subtype.ext
      rw [hdencoe, hak]
      simp
    have h0S : (0 : ↥(reesAlgebra I)) ∈ Submonoid.powers (Desingularization.Blowup.reesGenerator I a) := ⟨k, hk.trans hden0⟩
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, val_chartRingHom, localization_mk_one_pow, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨0, h0S⟩, by simp [hden0]⟩

variable {S B : Scheme.{u}} {b : B ⟶ S} {U : S.Opens} (hU : IsAffineOpen U) {I : Ideal Γ(S, U)}
  (ιY : Desingularization.Blowup.affineBlowup I ⟶ B) [IsOpenImmersion ιY]

def chartSectionsEquiv (c : ↥I) :
    Γ(B, ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)) ≃+* HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c) :=
  (ιY.appIso _).commRingCatIsoToRingEquiv.trans (Desingularization.Blowup.chartSectionsIso I c).commRingCatIsoToRingEquiv.symm

theorem chartSectionsIso_hom_chartSectionsEquiv (c : ↥I) (t) :
    (Desingularization.Blowup.chartSectionsIso I c).hom (chartSectionsEquiv ιY c t) = (ιY.appIso (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)).hom t := by
  delta chartSectionsEquiv
  rw [RingEquiv.trans_apply]
  exact (Desingularization.Blowup.chartSectionsIso I c).commRingCatIsoToRingEquiv.apply_symm_apply _

variable {ιY}

theorem chartSectionsEquiv_appLE (hcomm : ιY ≫ b = Desingularization.Blowup.AffineBlowup.toSpec I ≫ hU.fromSpec) (c : ↥I)
    (le : ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U) (r : Γ(S, U)) :
    chartSectionsEquiv ιY c (b.appLE U _ le r) = Desingularization.Blowup.chartRingHom I c r := by
  have h0 := congrArg (fun φ => φ.hom (b.appLE U _ le r))
    (Scheme.Hom.appIso_hom' ιY (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤))
  have h1 := congrArg (fun φ => φ.hom r) (Scheme.Hom.appLE_comp_appLE ιY b U
    (ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)) (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) le
    (Scheme.Hom.preimage_image_eq ιY _).ge)
  have h3 := congrArg (fun φ => φ.hom r) (Desingularization.Blowup.chartRingHom_comp_chartSectionsIso_hom I c)
  simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom] at h1 h3
  have h4 := appLE_eq_sectionsRingHom_of_eq_comp hU _ hcomm (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)
    (by intro x hx; exact le ⟨x, hx, rfl⟩) r
  have key : (ιY.appIso (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)).hom (b.appLE U _ le r) =
      (Desingularization.Blowup.chartSectionsIso I c).hom (Desingularization.Blowup.chartRingHom I c r) :=
    h0.trans (h1.trans (h4.trans ((Desingularization.Blowup.sectionsRingHom_apply _ _ r).trans h3.symm)))
  exact (Desingularization.Blowup.chartSectionsIso I c).commRingCatIsoToRingEquiv.injective ((chartSectionsIso_hom_chartSectionsEquiv ιY c _).trans key)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
