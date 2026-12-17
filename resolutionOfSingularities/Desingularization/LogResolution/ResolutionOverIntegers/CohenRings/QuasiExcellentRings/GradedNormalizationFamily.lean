import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.FiniteBirationalNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.BirationalOfFiniteGenericIso
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ProjectiveOverBaseProperties
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.QuasiProjectiveModification
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.DvrValuationOfNotIntegralOverIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LaurentPolynomialRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.SigmaScheme
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.IrreducibleComponentSubscheme
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.MorphismRestrictIso
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.GradedIntegralClosureProperty
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.GradedNormalization

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure DirectSum HomogeneousLocalization Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteNormalization

attribute [local instance] MvPolynomial.gradedAlgebra

theorem ker_isHomogeneous {R P B : Type u} [CommRing R] [CommRing P] [Algebra R P] [CommRing B] [Algebra R B]
    {𝒮 : ℕ → Submodule R P} [GradedAlgebra 𝒮] {𝒜 : ℕ → Submodule R B} [GradedAlgebra 𝒜]
    (φ : P →ₐ[R] B) (hφ : ∀ (n : ℕ) (x : P), x ∈ 𝒮 n → φ x ∈ 𝒜 n) :
    (RingHom.ker φ.toRingHom).IsHomogeneous 𝒮 := by
  let g : 𝒮 →+*ᵍ 𝒜 := { toRingHom := φ.toRingHom, map_mem := fun {n} {x} hx => hφ n x hx }
  intro n a ha
  rw [RingHom.mem_ker] at ha ⊢
  have h := g.map_directSumDecompose (x := a) (i := n)
  have hg : ∀ y, g y = φ y := fun _ => rfl
  rw [hg, hg] at h
  change φ (decompose 𝒮 a n : P) = 0
  rw [h]
  change φ a = 0 at ha
  rw [ha, decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]

section

variable (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [CharP (ResidueField A) p]

theorem moduleFinite_of_isIntegral_of_isHomogeneous_ker (hG : GradedQuotientFiniteIntegralClosure.{u}) (hA : IsAdicComplete (maximalIdeal A) A)
    (hF : IsFrobeniusFinite p (ResidueField A)) {S T : Type u} [CommRing S] [IsDomain S] [Algebra A S]
    {N : ℕ} (φ : MvPolynomial (Fin N) A →ₐ[A] S) (hφ : Function.Surjective φ)
    (hhom : (RingHom.ker φ.toRingHom).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin N) A))
    [CommRing T] [IsDomain T] [Algebra S T] [Algebra.IsIntegral S T]
    (hST : Function.Injective (algebraMap S T))
    (hfr : ∀ b : T, ∃ a a' : S, algebraMap S T a' ≠ 0 ∧ algebraMap S T a' * b = algebraMap S T a) :
    Module.Finite S T := by
  classical
  have hfin := hG p A hA hF N S φ hφ hhom
  haveI : IsNoetherianRing S := isNoetherianRing_of_surjective _ S φ.toRingHom hφ
  let L := FractionRing T
  have hTL : Function.Injective (algebraMap T L) := IsFractionRing.injective T L
  have hSL : Function.Injective (algebraMap S L) := by
    rw [IsScalarTower.algebraMap_eq S T L]; exact hTL.comp hST
  haveI : FaithfulSMul S L := (faithfulSMul_iff_algebraMap_injective S L).mpr hSL
  haveI : IsFractionRing S L := by
    refine IsFractionRing.of_field S L fun z => ?_
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := T) z
    obtain ⟨a, a', ha', ha⟩ := hfr x
    obtain ⟨c, c', hc', hc⟩ := hfr y
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact hy0 ((mul_eq_zero.mp hc).resolve_left hc')
    refine ⟨a * c', a' * c, ?_⟩
    have e1 : algebraMap S L (a * c') = algebraMap T L (algebraMap S T a) * algebraMap T L (algebraMap S T c') := by
      rw [map_mul, IsScalarTower.algebraMap_apply S T L, IsScalarTower.algebraMap_apply S T L]
    have e2 : algebraMap S L (a' * c) = algebraMap T L (algebraMap S T a') * algebraMap T L (algebraMap S T c) := by
      rw [map_mul, IsScalarTower.algebraMap_apply S T L, IsScalarTower.algebraMap_apply S T L]
    rw [e1, e2, ← ha, ← hc]
    have h1 : algebraMap T L (algebraMap S T a') ≠ 0 :=
      fun h => ha' (hTL (by rw [h, map_zero]))
    have h2 : algebraMap T L (algebraMap S T c') ≠ 0 :=
      fun h => hc' (hTL (by rw [h, map_zero]))
    have h3 : algebraMap T L y ≠ 0 := fun h => hy0 (hTL (by rw [h, map_zero]))
    simp only [map_mul]
    rw [div_eq_div_iff h3 (mul_ne_zero h1 (mul_ne_zero h2 h3))]
    ring
  let e := (IsLocalization.algEquiv (nonZeroDivisors S) (FractionRing S) L).symm
  let g : T →ₐ[S] FractionRing S := (e : L →ₐ[S] FractionRing S).comp (IsScalarTower.toAlgHom S T L)
  have hg : Function.Injective g := e.injective.comp hTL
  let g' : T →ₗ[S] integralClosure S (FractionRing S) :=
    LinearMap.codRestrict (integralClosure S (FractionRing S)).toSubmodule g.toLinearMap
      fun b => (Algebra.IsIntegral.isIntegral (R := S) b).map g
  have hg' : Function.Injective g' := fun x y h => hg (congrArg Subtype.val h)
  exact Module.Finite.of_injective g' hg'

end

section

variable (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [CharP (ResidueField A) p] {N : ℕ} {i : Fin (N + 1)} {K : Type u} [Field K] [Algebra A K]
  {ρ : Away (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading A N) (MvPolynomial.X i) →+* K}

theorem finite_range_homogeneousIntegralClosure (hG : GradedQuotientFiniteIntegralClosure.{u}) (hA : IsAdicComplete (maximalIdeal A) A)
    (hF : IsFrobeniusFinite p (ResidueField A))
    (hK : ∀ r, algebraMap A K r = dehomogenizeComp i ρ (MvPolynomial.C r))
    (hGen : ∀ β : K, ∃ a b, ρ b ≠ 0 ∧ β * ρ b = ρ a) :
    letI : Algebra (toUnivariatePolynomial i ρ).range (homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range) :=
      (Subalgebra.inclusion range_le_homogeneousIntegralClosure).toRingHom.toAlgebra
    Module.Finite (toUnivariatePolynomial i ρ).range (homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range) := by
  letI : Algebra (toUnivariatePolynomial i ρ).range (homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range) :=
    (Subalgebra.inclusion range_le_homogeneousIntegralClosure).toRingHom.toAlgebra
  haveI : Algebra.FiniteType A (toUnivariatePolynomial i ρ).range :=
    Algebra.FiniteType.of_surjective (toUnivariatePolynomial i ρ).rangeRestrict (AlgHom.rangeRestrict_surjective _)
  haveI : Algebra.IsIntegral (toUnivariatePolynomial i ρ).range (homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range) := ⟨fun b => by
    obtain ⟨q, hq, he⟩ := isIntegral_of_mem_homogeneousIntegralClosure b.2
    refine ⟨q, hq, Subtype.val_injective ?_⟩
    have := Polynomial.hom_eval₂ q (algebraMap (toUnivariatePolynomial i ρ).range (homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range))
      (homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range).val.toRingHom b
    rw [ZeroMemClass.coe_zero]
    exact this.trans he⟩
  have hAB : Function.Injective
      (algebraMap (toUnivariatePolynomial i ρ).range (homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range)) :=
    Subalgebra.inclusion_injective range_le_homogeneousIntegralClosure
  have hker : RingHom.ker (toUnivariatePolynomial i ρ).rangeRestrict.toRingHom = RingHom.ker (toUnivariatePolynomial i ρ).toRingHom := by
    ext x
    rw [RingHom.mem_ker, RingHom.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hhom := ker_isHomogeneous (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ)
  rw [← hker] at hhom
  refine moduleFinite_of_isIntegral_of_isHomogeneous_ker p A hG hA hF (toUnivariatePolynomial i ρ).rangeRestrict (AlgHom.rangeRestrict_surjective _) hhom
    hAB fun b => ?_
  obtain ⟨a, ha, a', ha', ha'0, e⟩ := exists_mul_eq_mem_range_toUnivariatePolynomial hK hGen (b : MvPolynomial Unit K)
  refine ⟨⟨a, ha⟩, ⟨a', ha'⟩, fun h => ha'0 ?_, Subtype.val_injective ?_⟩
  · exact congrArg Subtype.val h
  · exact e

theorem finiteType_homogeneousIntegralClosure_and_finite_zero (hG : GradedQuotientFiniteIntegralClosure.{u}) (hA : IsAdicComplete (maximalIdeal A) A)
    (hF : IsFrobeniusFinite p (ResidueField A))
    (hK : ∀ r, algebraMap A K r = dehomogenizeComp i ρ (MvPolynomial.C r))
    (hGen : ∀ β : K, ∃ a b, ρ b ≠ 0 ∧ β * ρ b = ρ a) :
    Algebra.FiniteType A (homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range) ∧
      Module.Finite A (homogeneousIntegralClosureGrading (univariateGrading A K) (toUnivariatePolynomial i ρ).range 0) := by
  classical
  letI : Algebra (toUnivariatePolynomial i ρ).range (homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range) :=
    (Subalgebra.inclusion range_le_homogeneousIntegralClosure).toRingHom.toAlgebra
  have hfin := finite_range_homogeneousIntegralClosure p hG hA hF hK hGen
  haveI : Algebra.FiniteType A (toUnivariatePolynomial i ρ).range :=
    Algebra.FiniteType.of_surjective (toUnivariatePolynomial i ρ).rangeRestrict (AlgHom.rangeRestrict_surjective _)
  haveI : IsScalarTower A (toUnivariatePolynomial i ρ).range (homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range) :=
    IsScalarTower.of_algebraMap_eq fun r => rfl
  constructor
  · exact Algebra.FiniteType.trans (S := (toUnivariatePolynomial i ρ).range) inferInstance inferInstance
  · set 𝒯' := homogeneousIntegralClosureGrading (univariateGrading A K) (toUnivariatePolynomial i ρ).range
    obtain ⟨G, hG⟩ := hfin.fg_top
    let Gh : Finset (homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range) := G.biUnion fun g =>
      (DFinsupp.support (decompose 𝒯' g)).image fun n => ((decompose 𝒯' g n : 𝒯' n) : _)
    have hGh : ∀ x ∈ Gh, ∃ n, x ∈ 𝒯' n := by
      intro x hx
      simp only [Gh, Finset.mem_biUnion, Finset.mem_image] at hx
      obtain ⟨g, -, n, -, rfl⟩ := hx
      exact ⟨n, SetLike.coe_mem _⟩
    have hspan : Submodule.span (toUnivariatePolynomial i ρ).range (↑Gh : Set (homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range)) = ⊤ := by
      rw [eq_top_iff, ← hG, Submodule.span_le]
      intro g hg
      rw [← DirectSum.sum_support_decompose 𝒯' g]
      exact Submodule.sum_mem _ fun n hn => Submodule.subset_span
        (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image.2 ⟨n, hn, rfl⟩⟩)
    let G0 := Gh.filter (· ∈ 𝒯' 0)
    have key : 𝒯' 0 = Submodule.span A (↑G0 : Set (homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range)) := by
      apply le_antisymm
      · intro b hb
        have hbt : b ∈ Submodule.span (toUnivariatePolynomial i ρ).range (↑Gh : Set (homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range)) :=
          hspan ▸ Submodule.mem_top
        obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hbt
        have hb0 : (decompose 𝒯' b 0 : homogeneousIntegralClosure (univariateGrading A K) (toUnivariatePolynomial i ρ).range) = b :=
          decompose_of_mem_same 𝒯' hb
        rw [← hb0, ← hc, ← GradedRing.proj_apply, map_sum]
        refine Submodule.sum_mem _ fun x hx => ?_
        obtain ⟨n, hxn⟩ := hGh x hx
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, GradedRing.proj_apply,
          coe_decompose_mul_of_right_mem 𝒯' 0 hxn]
        by_cases hn : n ≤ 0
        · have hn0 : n = 0 := Nat.le_zero.1 hn
          subst hn0
          rw [if_pos le_rfl, Nat.sub_zero]
          obtain ⟨r, hr⟩ := exists_decompose_zero_inclusion_eq_algebraMap (c x)
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hr, ← Algebra.smul_def]
          exact Submodule.smul_mem _ r (Submodule.subset_span (Finset.mem_filter.2 ⟨hx, hxn⟩))
        · rw [if_neg hn]; exact zero_mem _
      · rw [Submodule.span_le]
        intro x hx
        exact (Finset.mem_filter.1 hx).2
    rw [Module.Finite.iff_fg, key]
    exact Submodule.fg_span (Finset.finite_toSet _)

end

theorem exists_isNormalScheme_isIntegralHom_isProjectiveOver (hG : GradedQuotientFiniteIntegralClosure.{u}) (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (hA : IsAdicComplete (maximalIdeal A) A) [CharP (ResidueField A) p]
    (hF : IsFrobeniusFinite p (ResidueField A)) {Y : Scheme.{u}} [IsIntegral Y] (N : ℕ) (j : Y ⟶ projectiveSpaceOfDim A N)
    (hj : IsClosedImmersion j) :
    ∃ (W : Scheme.{u}) (_ : IsIntegral W) (Φ : W ⟶ projectiveSpaceOfDim A N), IsNormalScheme W ∧ IsIntegralHom Φ ∧
      IsProjectiveOver (Φ ≫ projectiveSpaceOfDim.toSpec A N) ∧
      ∃ E : Spec W.functionField ≅ Spec Y.functionField,
        E.hom ≫ Y.fromSpecStalk (genericPoint Y) ≫ j = W.fromSpecStalk (genericPoint W) ≫ Φ := by
  haveI := hj
  obtain ⟨i, hi⟩ := exists_mem_basicOpen_X (j (genericPoint Y))
  have hi' : genericPoint Y ∈ j ⁻¹ᵁ Proj.basicOpen (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.totalDegreeGrading A N) (MvPolynomial.X i) := hi
  have hYe := fromSpecStalk_genericPoint_comp_eq_awayToFunctionField j i hi'
  have hGen := exists_mul_awayToFunctionField_eq j i hi'
  generalize awayToFunctionField j i hi' = ρ at hYe hGen
  letI : Algebra A Y.functionField := ((dehomogenizeComp i ρ).comp MvPolynomial.C).toAlgebra
  have hK : ∀ r, algebraMap A Y.functionField r = dehomogenizeComp i ρ (MvPolynomial.C r) := fun _ => rfl
  obtain ⟨hft, hfin⟩ := finiteType_homogeneousIntegralClosure_and_finite_zero p hG hA hF hK hGen
  haveI := isIntegral_proj_range_toUnivariatePolynomial (i := i) (ρ := ρ)
  obtain ⟨E, hE⟩ := genericPoint_comp_projMapToProjectiveSpace_eq hK hGen
  refine ⟨_, isIntegral_proj_range_toUnivariatePolynomial, projMapToProjectiveSpace (i := i) (ρ := ρ), isNormalScheme_proj _, isIntegralHom_map_toHomogeneousIntegralClosure _ _, ?_, E, ?_⟩
  · rw [projMapToProjectiveSpace_comp_toSpec]
    exact Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.projOfFiniteTypeIsProjective _ hft hfin
  · rw [hYe]
    exact hE

theorem exists_finite_isBirational_isNormalScheme_of_isClosedImmersion (hG : GradedQuotientFiniteIntegralClosure.{u}) (hFB : IsBirationalOfFiniteOfGenericIso.{u}) (p : ℕ) [Fact p.Prime] (A : Type u)
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (hA : IsAdicComplete (maximalIdeal A) A)
    [CharP (ResidueField A) p] (hF : IsFrobeniusFinite p (ResidueField A)) {Y : Scheme.{u}} [IsIntegral Y] (N : ℕ)
    (k : Y ⟶ projectiveSpaceOfDim A N) (hk : IsClosedImmersion k) :
    ∃ (W : Scheme.{u}) (π : W ⟶ Y), IsIntegral W ∧ IsNormalScheme W ∧ IsFinite π ∧ IsBirational π ∧
      IsProjectiveOver (π ≫ k ≫ projectiveSpaceOfDim.toSpec A N) := by
  obtain ⟨W, hW, Φ, hWn, hΦ, hP, E, hE⟩ := exists_isNormalScheme_isIntegralHom_isProjectiveOver hG p A hA hF N k hk
  haveI := hk
  haveI := hΦ
  have hle := ker_le_ker_of_lift_genericPoint k Φ (E.hom ≫ Y.fromSpecStalk (genericPoint Y))
    (by rw [Category.assoc]; exact hE)
  set π := IsClosedImmersion.lift k Φ hle with hπdef
  have hπ : π ≫ k = Φ := IsClosedImmersion.lift_fac k Φ hle
  haveI : IsIntegralHom (π ≫ k) := by rw [hπ]; exact hΦ
  haveI : IsIntegralHom π := IsIntegralHom.of_comp π k
  have hPπ : IsProjectiveOver (π ≫ k ≫ projectiveSpaceOfDim.toSpec A N) := by
    rw [← Category.assoc, hπ]; exact hP
  haveI : IsProper (π ≫ k ≫ projectiveSpaceOfDim.toSpec A N) := Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.projOverIsProper _ hPπ
  haveI : LocallyOfFiniteType π := locallyOfFiniteType_of_comp π (k ≫ projectiveSpaceOfDim.toSpec A N)
  have hfin : IsFinite π :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType π).mpr ⟨inferInstance, inferInstance⟩
  refine ⟨W, π, hW, hWn, hfin, hFB π hfin ⟨E, ?_⟩, hPπ⟩
  refine (cancel_mono k).mp ?_
  rw [Category.assoc, Category.assoc, hπ]
  exact hE

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.GradedNormalization
