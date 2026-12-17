import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.Blowup.ReesGrading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.AffineBlowupSections
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartSectionsEquiv
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.localization_mk_one_pow {A : Type u} [CommRing A] (S : Submonoid A) (x : A) (n : ℕ) :
    Localization.mk x (1 : S) ^ n = Localization.mk (x ^ n) (1 : S) := by
  rw [Localization.mk_one_eq_algebraMap, Localization.mk_one_eq_algebraMap, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.val_chartRingHom {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I) (r : R) :
    (_root_.Desingularization.Blowup.chartRingHom I a r).val =
      Localization.mk ((_root_.Desingularization.Blowup.reesDegreeZeroEquiv I r : ↥(_root_.Desingularization.Blowup.reesGrading I 0)) : ↥(reesAlgebra I))
        (1 : ↥(Submonoid.powers (_root_.Desingularization.Blowup.reesGenerator I a))) := by
  rw [_root_.Desingularization.Blowup.chartRingHom_apply]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.exists_mul_pow_eq_chartRingHom {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I)
    (z : HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I a)) :
    ∃ (n : ℕ) (r : R), r ∈ I ^ n ∧ z * _root_.Desingularization.Blowup.chartRingHom I a (a : R) ^ n = _root_.Desingularization.Blowup.chartRingHom I a r := by
  obtain ⟨k, hk⟩ := z.den_mem
  obtain ⟨s, hs, hnum⟩ := (_root_.Desingularization.Blowup.mem_reesGrading_iff_monomial I z.deg z.num).mp z.num_mem_deg
  have hdencoe : ((z.den : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial k ((a : R) ^ k) := by
    rw [← hk]
    simp [_root_.Desingularization.Blowup.reesGenerator_coe, Polynomial.monomial_pow]
  by_cases hik : z.deg = k
  · refine ⟨k, s, hik ▸ hs, ?_⟩
    apply HomogeneousLocalization.val_injective
    have key : z.num * ((_root_.Desingularization.Blowup.reesDegreeZeroEquiv I (a : R) : ↥(_root_.Desingularization.Blowup.reesGrading I 0)) : ↥(reesAlgebra I)) ^ k
        = z.den * ((_root_.Desingularization.Blowup.reesDegreeZeroEquiv I s : ↥(_root_.Desingularization.Blowup.reesGrading I 0)) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      push_cast
      rw [hnum, hdencoe, hik, _root_.Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe, _root_.Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe,
        ← Polynomial.C_pow, ← Polynomial.monomial_zero_left, ← Polynomial.monomial_zero_left,
        Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, mul_comm]
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.val_chartRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.localization_mk_one_pow, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simpa using key⟩
  · refine ⟨0, 0, Submodule.zero_mem _, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hak : (a : R) ^ k = 0 := by
      have h0 := (_root_.Desingularization.Blowup.mem_reesGrading_iff_coeff I z.deg z.den).mp z.den_mem_deg k (Ne.symm hik)
      rw [hdencoe] at h0
      simpa using h0
    have hden0 : (z.den : ↥(reesAlgebra I)) = 0 := by
      apply Subtype.ext
      rw [hdencoe, hak]
      simp
    have h0S : (0 : ↥(reesAlgebra I)) ∈ Submonoid.powers (_root_.Desingularization.Blowup.reesGenerator I a) := ⟨k, hk.trans hden0⟩
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.val_chartRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.localization_mk_one_pow, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨0, h0S⟩, by simp [hden0]⟩

variable {S B : Scheme.{u}} {b : B ⟶ S} {U : S.Opens} (hU : IsAffineOpen U) {I : Ideal Γ(S, U)}
  (ιY : _root_.Desingularization.Blowup.affineBlowup I ⟶ B) [IsOpenImmersion ιY]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv (c : ↥I) :
    Γ(B, ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)) ≃+* HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading I) (_root_.Desingularization.Blowup.reesGenerator I c) :=
  (ιY.appIso _).commRingCatIsoToRingEquiv.trans (_root_.Desingularization.Blowup.chartSectionsIso I c).commRingCatIsoToRingEquiv.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsIso_chartSectionsEquiv (c : ↥I) (t) :
    (_root_.Desingularization.Blowup.chartSectionsIso I c).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv ιY c t) = (ιY.appIso (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)).hom t := by
  delta _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv
  rw [RingEquiv.trans_apply]
  exact (_root_.Desingularization.Blowup.chartSectionsIso I c).commRingCatIsoToRingEquiv.apply_symm_apply _

variable {ιY}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv_appLE (hcomm : ιY ≫ b = _root_.Desingularization.Blowup.AffineBlowup.toSpec I ≫ hU.fromSpec) (c : ↥I)
    (le : ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U) (r : Γ(S, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsEquiv ιY c (b.appLE U _ le r) = _root_.Desingularization.Blowup.chartRingHom I c r := by
  have h0 := congrArg (fun φ => φ.hom (b.appLE U _ le r))
    (Scheme.Hom.appIso_hom' ιY (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤))
  have h1 := congrArg (fun φ => φ.hom r) (Scheme.Hom.appLE_comp_appLE ιY b U
    (ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)) (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) le
    (Scheme.Hom.preimage_image_eq ιY _).ge)
  have h3 := congrArg (fun φ => φ.hom r) (_root_.Desingularization.Blowup.chartRingHom_comp_chartSectionsIso_hom I c)
  simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom] at h1 h3
  have h4 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.affineBlowup_appLE_eq hU _ hcomm (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)
    (by intro x hx; exact le ⟨x, hx, rfl⟩) r
  have key : (ιY.appIso (_root_.Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)).hom (b.appLE U _ le r) =
      (_root_.Desingularization.Blowup.chartSectionsIso I c).hom (_root_.Desingularization.Blowup.chartRingHom I c r) :=
    h0.trans (h1.trans (h4.trans ((_root_.Desingularization.Blowup.sectionsRingHom_apply _ _ r).trans h3.symm)))
  exact (_root_.Desingularization.Blowup.chartSectionsIso I c).commRingCatIsoToRingEquiv.injective ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSectionsIso_chartSectionsEquiv ιY c _).trans key)

end

end
end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartSectionsEquiv
