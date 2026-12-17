import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.Blowup.ReesGrading
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.StabilityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocusAffine
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.LocallyPrincipalComap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {R : Type u} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.localization_mk_eq_zero_iff {A : Type u} [CommRing A] {M : Submonoid A} (x : A)
    (s : ↥M) : Localization.mk x s = (0 : Localization M) ↔ ∃ c : ↥M, (c : A) * x = 0 := by
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_eq_zero_iff x s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.chartRingHom_mem_nonZeroDivisors (J : Ideal R) (a : ↥J) {f : R} (hf : f ∈ nonZeroDivisors R) :
    _root_.Desingularization.Blowup.chartRingHom J a f ∈
      nonZeroDivisors (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading J) (_root_.Desingularization.Blowup.reesGenerator J a)) := by
  have key : ∀ z : HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading J) (_root_.Desingularization.Blowup.reesGenerator J a),
      _root_.Desingularization.Blowup.chartRingHom J a f * z = 0 → z = 0 := by
    intro z hz
    have hz' : HomogeneousLocalization.val (_root_.Desingularization.Blowup.chartRingHom J a f * z) = 0 := by
      rw [hz, HomogeneousLocalization.val_zero]
    rw [HomogeneousLocalization.val_mul,
      show HomogeneousLocalization.val (_root_.Desingularization.Blowup.chartRingHom J a f) =
        Localization.mk ((_root_.Desingularization.Blowup.reesDegreeZeroEquiv J f : ↥(reesAlgebra J)))
          (1 : ↥(Submonoid.powers (_root_.Desingularization.Blowup.reesGenerator J a))) from rfl,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.localization_mk_eq_zero_iff] at hz'
    obtain ⟨c, hc⟩ := hz'
    have hP : (c : ↥(reesAlgebra J)) * HomogeneousLocalization.num z = 0 := by
      apply Subtype.ext
      have h1 := congrArg (fun p : ↥(reesAlgebra J) => (p : Polynomial R)) hc
      push_cast [_root_.Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe] at h1
      push_cast
      have h2 : Polynomial.C f * (((c : ↥(reesAlgebra J)) : Polynomial R) *
          ((HomogeneousLocalization.num z : ↥(reesAlgebra J)) : Polynomial R)) = 0 := by
        linear_combination h1
      ext n
      have h3 := congrArg (fun p : Polynomial R => p.coeff n) h2
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h3
      simp only [Polynomial.coeff_zero]
      exact mem_nonZeroDivisors_iff_right.1 hf _ (by rw [mul_comm]; exact h3)
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero,
      HomogeneousLocalization.eq_num_div_den z, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.localization_mk_eq_zero_iff]
    exact ⟨c, hP⟩
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun z hz => key z ((mul_comm (_root_.Desingularization.Blowup.chartRingHom J a f) z).trans hz)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.comap_toSpec_ideal_affineBlowupChart (J K : Ideal R) (a : ↥J)
    (hW : IsAffineOpen (_root_.Desingularization.Blowup.affineBlowupChart J a ''ᵁ ⊤)) :
    ((_root_.Desingularization.Blowup.specIdealSheaf K).comap (_root_.Desingularization.Blowup.AffineBlowup.toSpec J)).ideal ⟨_, hW⟩ =
      Ideal.map ((_root_.Desingularization.Blowup.chartSectionsIso J a).hom.hom.comp (_root_.Desingularization.Blowup.chartRingHom J a)) K := by
  have hcomp := congrArg CommRingCat.Hom.hom (_root_.Desingularization.Blowup.chartRingHom_comp_chartSectionsIso_hom J a)
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hcomp
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE (_root_.Desingularization.Blowup.specIdealSheaf K) (_root_.Desingularization.Blowup.AffineBlowup.toSpec J)
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ ⟨_, hW⟩
      (le_top.trans_eq (Scheme.Hom.preimage_top (_root_.Desingularization.Blowup.AffineBlowup.toSpec J)).symm),
    _root_.Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_map, hcomp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.isLocallyPrincipal_comap_toSpec_span (J : Ideal R) {f : R} (hf : f ∈ nonZeroDivisors R) :
    _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((_root_.Desingularization.Blowup.specIdealSheaf (Ideal.span {f})).comap (_root_.Desingularization.Blowup.AffineBlowup.toSpec J)) := by
  intro x
  obtain ⟨a, hx⟩ : ∃ a : ↥J, x ∈ Set.range (_root_.Desingularization.Blowup.affineBlowupChart J a).base :=
    ⟨(_root_.Desingularization.Blowup.affineBlowupAffineOpenCover J).idx x, (_root_.Desingularization.Blowup.affineBlowupAffineOpenCover J).covers x⟩
  have hW := (isAffineOpen_top (Spec (CommRingCat.of
      (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading J) (_root_.Desingularization.Blowup.reesGenerator J a))))).image_of_isOpenImmersion
      (_root_.Desingularization.Blowup.affineBlowupChart J a)
  refine ⟨⟨_, hW⟩, (_root_.Desingularization.Blowup.chartSectionsIso J a).hom.hom (_root_.Desingularization.Blowup.chartRingHom J a f), ?_, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hx
    exact ⟨y, trivial, hy⟩
  · exact _root_.Desingularization.Blowup.map_mem_nonZeroDivisors_of_iso (_root_.Desingularization.Blowup.chartSectionsIso J a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.chartRingHom_mem_nonZeroDivisors J a hf)
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.comap_toSpec_ideal_affineBlowupChart, Ideal.map_span, Set.image_singleton]
    rfl

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.locally_principal_comap_of_blowup : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.LocallyPrincipalComapOfBlowup.{u} := by
  intro S W π J L hπ hL
  have hloc : ∀ w : W, ∃ (U : S.affineOpens) (f : Γ(S, U.1)), π.base w ∈ U.1 ∧
      f ∈ nonZeroDivisors Γ(S, U.1) ∧ L.ideal U = Ideal.span {f} := fun w => hL (π.base w)
  choose U f hwU hf hLU using hloc
  have hoi : ∀ w, IsOpenImmersion (U w).2.fromSpec := fun w => IsAffineOpen.isOpenImmersion_fromSpec _
  have : ∀ w, IsOpenImmersion (pullback.fst π (U w).2.fromSpec) := fun w => inferInstance
  refine _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.of_isOpenImmersion_cover (L.comap π)
    (fun w => pullback π (U w).2.fromSpec) (fun w => pullback.fst π (U w).2.fromSpec) ?_ ?_
  · intro w
    refine ⟨w, ?_⟩
    rw [Scheme.Pullback.range_fst, (U w).2.range_fromSpec]
    exact hwU w
  · intro w
    have hb : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd π (U w).2.fromSpec) (J.comap (U w).2.fromSpec) :=
      _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.pullback_snd_of_isOpenImmersion (X := S) hπ _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.comap_fromSpec_eq_specIdealSheaf] at hb
    obtain ⟨e, he⟩ := hb.exists_iso (_root_.Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec (J.ideal (U w)))
    have h1 : (L.comap π).comap (pullback.fst π (U w).2.fromSpec) =
        ((_root_.Desingularization.Blowup.specIdealSheaf (Ideal.span {f w})).comap (_root_.Desingularization.Blowup.AffineBlowup.toSpec (J.ideal (U w)))).comap e.hom := by
      rw [← Scheme.IdealSheafData.comap_comp, pullback.condition, Scheme.IdealSheafData.comap_comp,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.comap_fromSpec_eq_specIdealSheaf, hLU w, ← Scheme.IdealSheafData.comap_comp, he]
    rw [h1]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.isLocallyPrincipal_comap_toSpec_span _ (hf w)).comap_iso e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.blowup_comp_of_comap_of_stable (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.ComapKernelOfPowMulEq.{u}) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.KernelOfPowMulStable.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeOfBlowupsIsBlowup.{u} :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.blowup_comp_of_comap_of_locally_principal_of_stable hP _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.locally_principal_comap_of_blowup hM

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.LocallyPrincipalComap
