import Desingularization.FunctorialResolution.IntegralClosurePowers.AffineBlowupEmbedding
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

theorem localization_mk_one_pow {A : Type u} [CommRing A] (S : Submonoid A) (x : A) (n : ℕ) :
    Localization.mk x (1 : S) ^ n = Localization.mk (x ^ n) (1 : S) := by
  rw [Localization.mk_pow, one_pow]

theorem val_chartRingHom {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I) (r : R) :
    (Desingularization.Blowup.chartRingHom I a r).val =
      Localization.mk ((Desingularization.Blowup.reesDegreeZeroEquiv I r : ↥(Desingularization.Blowup.reesGrading I 0)) : ↥(reesAlgebra I))
        (1 : ↥(Submonoid.powers (Desingularization.Blowup.reesGenerator I a))) := by
  rw [Desingularization.Blowup.chartRingHom_apply]
  rfl

theorem exists_mul_pow_eq_chartRingHom {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I)
    (z : HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I a)) :
    ∃ (n : ℕ) (r : R), r ∈ I ^ n ∧ z * Desingularization.Blowup.chartRingHom I a (a : R) ^ n = Desingularization.Blowup.chartRingHom I a r := by
  obtain ⟨n, x, hx, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator_mem_reesGrading I a) z
  have hx' : x ∈ Desingularization.Blowup.reesGrading I n := by simpa using hx
  obtain ⟨r, hr, hxr⟩ := (Desingularization.Blowup.mem_reesGrading_iff_monomial I n x).1 hx'
  refine ⟨n, r, hr, ?_⟩
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, val_chartRingHom,
    val_chartRingHom, HomogeneousLocalization.Away.val_mk, localization_mk_one_pow,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  have hg : ((Desingularization.Blowup.reesGenerator I a : reesAlgebra I) : Polynomial R) =
      Polynomial.monomial 1 (a : R) :=
    Desingularization.Blowup.reesDegreeOneMonomial_coe I _ _
  apply Subtype.ext
  simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, Submonoid.coe_one,
    Subalgebra.coe_mul, Subalgebra.coe_pow, hxr, Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe,
    hg, Polynomial.monomial_pow]
  rw [← Polynomial.C_pow, Polynomial.monomial_mul_C, Polynomial.monomial_mul_C, mul_comm]

variable {S B : Scheme.{u}} {b : B ⟶ S} {U : S.Opens} (hU : IsAffineOpen U) {I : Ideal Γ(S, U)}
  (ιY : Desingularization.Blowup.affineBlowup I ⟶ B) [IsOpenImmersion ιY]

def chartSectionsEquiv (c : ↥I) :
    Γ(B, ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)) ≃+* HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading I) (Desingularization.Blowup.reesGenerator I c) :=
  (ιY.appIso _).commRingCatIsoToRingEquiv.trans (Desingularization.Blowup.chartSectionsIso I c).commRingCatIsoToRingEquiv.symm

theorem chartSectionsEquiv_spec (c : ↥I) (t) :
    (Desingularization.Blowup.chartSectionsIso I c).hom (chartSectionsEquiv ιY c t) = (ιY.appIso (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)).hom t := by
  exact (Desingularization.Blowup.chartSectionsIso I c).commRingCatIsoToRingEquiv.apply_symm_apply _

variable {ιY}

set_option maxHeartbeats 850000 in
theorem chartSectionsEquiv_appLE (hcomm : ιY ≫ b = Desingularization.Blowup.AffineBlowup.toSpec I ≫ hU.fromSpec) (c : ↥I)
    (le : ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) ≤ b ⁻¹ᵁ U) (r : Γ(S, U)) :
    chartSectionsEquiv ιY c (b.appLE U _ le r) = Desingularization.Blowup.chartRingHom I c r := by
  have e0 := Scheme.Hom.appIso_hom' ιY (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)
  have e1 := Scheme.Hom.appLE_comp_appLE ιY b U _ (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) le
    (Scheme.Hom.preimage_image_eq ιY _).ge
  have e2 : ∀ (g : Desingularization.Blowup.affineBlowup I ⟶ S)
      (_ : g = Desingularization.Blowup.AffineBlowup.toSpec I ≫ hU.fromSpec) e,
      g.appLE U (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤) e =
      (Scheme.ΓSpecIso Γ(S, U)).inv ≫ (Desingularization.Blowup.AffineBlowup.toSpec I).appLE ⊤
        (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)
        (le_top.trans_eq (Scheme.Hom.preimage_top (Desingularization.Blowup.AffineBlowup.toSpec I)).symm) := by
    rintro g rfl e
    rw [Scheme.Hom.comp_appLE]
    simp only [hU.fromSpec_app_self, Category.assoc]
    congr 1
    exact Scheme.Hom.map_appLE _ _ _
  have e3 := Desingularization.Blowup.chartRingHom_comp_chartSectionsIso_hom I c
  have key : b.appLE U _ le ≫ (ιY.appIso (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)).hom =
      (Scheme.ΓSpecIso Γ(S, U)).inv ≫ (Desingularization.Blowup.AffineBlowup.toSpec I).appLE ⊤
        (Desingularization.Blowup.affineBlowupChart I c ''ᵁ ⊤)
        (le_top.trans_eq (Scheme.Hom.preimage_top (Desingularization.Blowup.AffineBlowup.toSpec I)).symm) :=
    (congrArg (b.appLE U _ le ≫ ·) e0).trans (e1.trans (e2 _ hcomm _))
  have h3 := congrArg (fun f => f.hom r) key
  have h2 := congrArg (fun f => f.hom r) e3
  unfold chartSectionsEquiv
  rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
  exact h3.trans h2.symm

end Desingularization.FunctorialResolution.IntegralClosurePowers
