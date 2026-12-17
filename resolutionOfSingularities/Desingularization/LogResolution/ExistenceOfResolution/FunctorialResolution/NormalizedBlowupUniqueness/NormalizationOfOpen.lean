import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IrreducibleAffineOpens
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationUniquenessSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.NormalizationOfOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

section

section

variable {P B : Scheme.{u}} (ν : P ⟶ B) [IsIntegralHom ν] (D : P.Opens)
  [QuasiCompact (D.ι ≫ ν)] [QuasiSeparated (D.ι ≫ ν)]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.normalizationOfOpenToSource : (D.ι ≫ ν).normalization ⟶ P := (D.ι ≫ ν).normalizationDesc D.ι ν rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.affine_sections_domain_fractionRing_integrallyClosed [IsReduced P] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme P) (U : P.Opens) (hU : IsAffineOpen U)
    (x : U) (hgen : ∀ z ∈ U, (x : P) ⤳ z) :
    IsDomain Γ(P, U) ∧ IsFractionRing Γ(P, U) (P.presheaf.stalk x) ∧ IsIntegrallyClosed Γ(P, U) := by
  have hloc := hU.isLocalization_stalk x
  have hPb : (hU.primeIdealOf x).asIdeal = ⊥ := by
    refine eq_bot_iff.2 fun s hs => ?_
    have hnu : ¬ IsUnit ((P.presheaf.germ U x x.2).hom s) := fun hu =>
      ((IsLocalization.AtPrime.isUnit_to_map_iff (P.presheaf.stalk x) (hU.primeIdealOf x).asIdeal s).1 hu) hs
    have hx' : (x : P) ∉ P.basicOpen s := by rw [Scheme.mem_basicOpen P s x x.2]; exact hnu
    exact (eq_zero_of_basicOpen_eq_bot s (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.basicOpen_eq_bot_of_generic_not_mem s hx' hgen)).symm ▸ Submodule.zero_mem _
  have hprime : (⊥ : Ideal Γ(P, U)).IsPrime := hPb ▸ (hU.primeIdealOf x).isPrime
  have hdom : IsDomain Γ(P, U) := IsDomain.of_bot_isPrime _
  have hsub : (hU.primeIdealOf x).asIdeal.primeCompl = nonZeroDivisors Γ(P, U) := by
    ext s; simp [Ideal.primeCompl, hPb, mem_nonZeroDivisors_iff_ne_zero]
  have hfr : IsFractionRing Γ(P, U) (P.presheaf.stalk x) := by
    unfold IsFractionRing; rw [← hsub]; exact hloc
  refine ⟨hdom, hfr, ?_⟩
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hpm => ?_
  let y : PrimeSpectrum Γ(P, U) := ⟨p, hpm.isPrime⟩
  have hy : hU.fromSpec y ∈ U := by
    have : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
    rwa [hU.range_fromSpec] at this
  let : Algebra Γ(P, U) (P.presheaf.stalk (hU.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk P.presheaf ⟨_, hy⟩
  have hloc' := hU.isLocalization_stalk' y hy
  have : IsIntegrallyClosed (P.presheaf.stalk (hU.fromSpec y)) := (hN _).2
  have hloc2 : IsLocalization p.primeCompl (P.presheaf.stalk (hU.fromSpec y)) := hloc'
  exact IsIntegrallyClosed.of_equiv (IsLocalization.algEquiv p.primeCompl
    (P.presheaf.stalk (hU.fromSpec y)) (Localization.AtPrime p)).toRingEquiv

set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.normalizationOfOpenToSource_app_bijective [IsReduced P] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme P) (hD : Dense (D : Set P)) (U : P.Opens)
    (hU : IsAffineOpen U) (hirr : IsIrreducible (U : Set P)) : Function.Bijective ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.normalizationOfOpenToSource ν D).app U) := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hirr.closure isClosed_closure
  have hgen : ∀ z ∈ U, η ⤳ z := fun z hz => hη.specializes (subset_closure hz)
  obtain ⟨z0, hz0⟩ := hirr.nonempty
  have hηU : η ∈ U := (hgen z0 hz0).mem_open U.isOpen hz0
  obtain ⟨z1, hz1U, hz1D⟩ := hD.inter_open_nonempty U U.isOpen hirr.nonempty
  have hηD : η ∈ D := (hgen z1 hz1U).mem_open D.isOpen hz1D
  set f := D.ι ≫ ν with hf
  set d := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.normalizationOfOpenToSource ν D with hd
  set t := f.toNormalization with htdef
  have ht : t ≫ d = D.ι := f.toNormalization_normalizationDesc _ _ rfl
  let η' : (D : Scheme.{u}) := ⟨η, hηD⟩
  have hx0 : (t ≫ d) η' = η := by rw [ht]; rfl
  set W := d ⁻¹ᵁ U with hWdef
  have hW : IsAffineOpen W := hU.preimage d
  have hmem : η' ∈ t ⁻¹ᵁ W := by
    show (t ≫ d) η' ∈ U
    rw [hx0]; exact hηU
  have hx0U : (t ≫ d) η' ∈ U := hx0 ▸ hηU
  have hsm : IsIso ((t ≫ d).stalkMap η') := by rw [ht]; infer_instance
  let φ := t.app W ≫ (D : Scheme.{u}).presheaf.germ (t ⁻¹ᵁ W) η' hmem ≫ inv ((t ≫ d).stalkMap η')
  have hcomp : d.app U ≫ φ = P.presheaf.germ U ((t ≫ d) η') hx0U := by
    rw [← cancel_mono ((t ≫ d).stalkMap η')]
    simp only [φ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.comp_app, Category.assoc]
    rfl
  have hcomp' : ∀ a, φ (d.app U a) = P.presheaf.germ U ((t ≫ d) η') hx0U a := fun a => by
    rw [← ConcreteCategory.comp_apply, hcomp]
  let x0 : U := ⟨(t ≫ d) η', hx0U⟩
  have hgen0 : ∀ z ∈ U, (x0 : P) ⤳ z := by
    intro z hz; show (t ≫ d) η' ⤳ z; rw [hx0]; exact hgen z hz
  let : Algebra Γ(P, U) (P.presheaf.stalk (x0 : P)) := TopCat.Presheaf.algebra_section_stalk P.presheaf x0
  obtain ⟨hdom, hfr, hic⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.affine_sections_domain_fractionRing_integrallyClosed hN U hU x0 hgen0
  have htinj : Function.Injective (t.app W) := by
    have := congr(($(f.ker_toNormalization)).ideal ⟨W, hW⟩)
    rw [Scheme.Hom.ker_apply] at this
    exact (RingHom.injective_iff_ker_eq_bot _).2 this
  have hginj : Function.Injective ((D : Scheme.{u}).presheaf.germ (t ⁻¹ᵁ W) η' hmem) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.germ_injective_of_generic hmem fun z hz => ?_
    have h1 : (t ≫ d) η' ⤳ (t ≫ d) z := hgen0 _ hz
    rw [ht] at h1
    exact (D.ι.isOpenEmbedding.isInducing.specializes_iff).1 h1
  have hiinj : Function.Injective (inv ((t ≫ d).stalkMap η')) :=
    (ConcreteCategory.bijective_of_isIso _).1
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ, ConcreteCategory.comp_apply] at hab
    exact htinj (hginj (hiinj hab))
  have hgerm : Function.Injective (P.presheaf.germ U ((t ≫ d) η') hx0U) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.germ_injective_of_generic hx0U hgen0
  constructor
  · intro a b hab
    apply hgerm
    rw [← hcomp', ← hcomp', hab]
  · intro c
    have hc := (d.isIntegral_app U hU) c
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationUniqueness.isIntegralElem_comp _ φ.hom hc
    have hk : IsIntegral Γ(P, U) (φ c) := by
      have hal : φ.hom.comp (d.app U).hom = algebraMap Γ(P, U) (P.presheaf.stalk (x0 : P)) := by
        rw [← CommRingCat.hom_comp, hcomp]; rfl
      show (algebraMap Γ(P, U) (P.presheaf.stalk (x0 : P))).IsIntegralElem _
      rw [← hal]
      exact h2
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hk
    refine ⟨b, hφ ?_⟩
    rw [hcomp']
    exact hb

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.NormalizationOfOpen
