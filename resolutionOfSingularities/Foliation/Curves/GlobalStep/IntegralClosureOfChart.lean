import Mathlib
import Foliation.Compat.Algebra.LogChartProperties
import Foliation.Compat.Algebra.HeightOneLocalization
import Foliation.Curves.GlobalStep.ZariskiModelSpaces
import Foliation.Curves.GlobalStep.SeidenbergIntegralClosure

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification

universe u

theorem isIntegral_of_ringHom_compatible {R T L : Type*} [CommRing R] [CommRing T] [CommRing L] [Algebra R L] [Algebra T L]
    (φ : R →+* T) (h : ∀ r, algebraMap T L (φ r) = algebraMap R L r) {x : L} (hx : IsIntegral R x) :
    IsIntegral T x :=
  IsIntegral.map_of_comp_eq φ (RingHom.id L) (RingHom.ext h) hx

theorem isDVR_localizationAt_of_isChart_height_le_one {k K : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K} (hA : IsAffineChart A)
    (P : Ideal A) [hP : P.IsPrime] (hh : P.height ≤ 1) (h0 : P ≠ ⊥) :
    IsDiscreteValuationRing (localizationAt A P) ∧ ringKrullDim (localizationAt A P) = P.height := by
  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (localizationAt A P) := ⟨A, hA, P, hP, rfl⟩
  obtain ⟨hL, -, -, hN, -, hIC, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocal_isNormal_essFiniteType_of_isPoint hpt
  have : IsLocalRing (localizationAt A P) := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_iff_isLocalRing.1 hL
  letI : Algebra A (localizationAt A P) := (Subalgebra.inclusion (le_localizationAt A P)).toRingHom.toAlgebra
  have : IsLocalization.AtPrime (localizationAt A P) P := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationAtPrime_localizationAt hP (le_localizationAt A P)
  have hdim := IsLocalization.AtPrime.ringKrullDim_eq_height P (localizationAt A P)
  refine ⟨?_, hdim⟩
  have : Ring.KrullDimLE 1 (localizationAt A P) := by
    rw [Ring.krullDimLE_iff, hdim]; exact_mod_cast hh
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hm0 : IsLocalRing.maximalIdeal (localizationAt A P) ≠ ⊥ := by
    intro e
    have hm : Desingularization.SemistableReduction.BirationalAlgebra.ValuativeCriterion.toLocalization A P a ∈ IsLocalRing.maximalIdeal (localizationAt A P) :=
      (IsLocalRing.mem_maximalIdeal _).2 (Desingularization.SemistableReduction.BirationalAlgebra.ValuativeCriterion.toLocalization_not_isUnit_of_mem hP ha)
    rw [e, Ideal.mem_bot] at hm
    exact ha0 (Subtype.ext (congrArg Subtype.val hm :))
  have hnf : ¬ IsField (localizationAt A P) := fun h => hm0 (IsLocalRing.isField_iff_maximalIdeal_eq.1 h)
  have key : IsIntegrallyClosed (localizationAt A P) ∧ ∃! Q : Ideal (localizationAt A P), Q ≠ ⊥ ∧ Q.IsPrime := by
    refine ⟨hIC, IsLocalRing.maximalIdeal _, ⟨hm0, inferInstance⟩, fun Q hQ => ?_⟩
    exact IsLocalRing.eq_maximalIdeal (Ring.krullDimLE_one_iff_of_isPrime_bot.1 inferInstance Q hQ.1 hQ.2)
  exact ((IsDiscreteValuationRing.TFAE (localizationAt A P) hnf).out 1 4).2 key

section Closure
variable {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem isChart_integralClosure_of_finite (A : Subalgebra k K) (hA : IsAffineChart A) (gens : Set L) (hgfin : gens.Finite)
    (hgalg : ∀ z ∈ gens, IsAlgebraic K z) (htop : IntermediateField.adjoin K gens = ⊤)
    (A' : Subalgebra k L) (hA' : (A' : Set L) = {x | IsIntegral A x}) : IsAffineChart A' := by
  have := perfectBaseField_of_charZero' k
  obtain ⟨hAn, hAfr, hAic, hAft⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isNoetherian_isNormal_finiteType_of_isChart hA
  have hmem : ∀ x, x ∈ A' ↔ IsIntegral A x := fun x => by rw [← SetLike.mem_coe, hA']; rfl

  have hc : ∀ z ∈ gens, ∃ c : A, c ≠ 0 ∧ IsIntegral A (c • z) := by
    intro z hz
    have : IsAlgebraic A z := (IsFractionRing.isAlgebraic_iff A K L).2 (hgalg z hz)
    exact this.exists_integral_multiple
  choose! c hc0 hcint using hc
  obtain ⟨S₀, hS₀⟩ := hA.1
  let ι : K →ₐ[k] L := IsScalarTower.toAlgHom k K L
  let T : Set L := (ι '' (S₀ : Set K)) ∪ ((fun z => c z • z) '' gens)
  let B₀ : Subalgebra k L := Algebra.adjoin k T
  have hTfin : T.Finite := (S₀.finite_toSet.image _).union (hgfin.image _)
  have hB₀fg : B₀.FG := ⟨hTfin.toFinset, by simp [B₀]⟩
  have hAB₀ : ∀ a : A, algebraMap K L (a : K) ∈ B₀ := by
    intro a
    have h1 : (a : K) ∈ Algebra.adjoin k (S₀ : Set K) := by rw [hS₀]; exact a.2
    have h2 : Algebra.adjoin k (S₀ : Set K) ≤ (B₀.comap ι) := by
      rw [Algebra.adjoin_le_iff]; intro s hs; exact Algebra.subset_adjoin (Or.inl ⟨s, hs, rfl⟩)
    exact h2 h1
  have hcB₀ : ∀ z ∈ gens, c z • z ∈ B₀ := fun z hz => Algebra.subset_adjoin (Or.inr ⟨z, hz, rfl⟩)
  have hB₀A' : B₀ ≤ A' := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (⟨s, hs, rfl⟩ | ⟨z, hz, rfl⟩)
    · rw [SetLike.mem_coe, hmem]
      have hsA : s ∈ A := by rw [← hS₀]; exact Algebra.subset_adjoin hs
      exact isIntegral_algebraMap (R := A) (x := (⟨s, hsA⟩ : A))
    · rw [SetLike.mem_coe, hmem]; exact hcint z hz

  have hfrac : ∀ x : L, ∃ a ∈ B₀, ∃ b ∈ B₀, b ≠ 0 ∧ x = a / b := by
    refine fractionField_eq_top_of_base_and_generators B₀ gens (fun x => ?_) (fun z hz => ?_) htop
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
      exact ⟨_, hAB₀ ⟨a, ha⟩, _, hAB₀ ⟨b, hb⟩, (map_ne_zero _).2 hb0, by simp⟩
    · refine ⟨_, hcB₀ z hz, algebraMap K L (c z : K), hAB₀ (c z), ?_, ?_⟩
      · rw [map_ne_zero]; exact fun h => hc0 z hz (Subtype.ext h)
      · rw [Algebra.smul_def, show algebraMap A L (c z) = algebraMap K L (c z : K) from rfl]
        field_simp [(map_ne_zero (algebraMap K L)).2 (fun h : ((c z : A) : K) = 0 => hc0 z hz (Subtype.ext h))]
  obtain ⟨hch, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k hB₀fg hfrac

  have hset : {x : L | IsIntegral B₀ x} = (A' : Set L) := by
    ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, hmem]
    constructor
    · intro hx
      have h1 : IsIntegral (integralClosure A L) x := by
        refine isIntegral_of_ringHom_compatible (⟨⟨⟨fun b => ⟨(b : L), (hmem _).1 (hB₀A' b.2)⟩, rfl⟩, fun _ _ => rfl⟩,
          rfl, fun _ _ => rfl⟩ : B₀ →+* integralClosure A L) (fun _ => rfl) hx
      let C := integralClosure A L
      letI aAC : Algebra A C := C.algebra
      letI aCL : Algebra C L := C.toAlgebra
      let aAL : Algebra A L := inferInstance
      letI : @IsScalarTower A C L aAC.toSMul aCL.toSMul aAL.toSMul :=
        @IsScalarTower.of_algebraMap_eq A C L A.toCommSemiring C.toCommSemiring inferInstance
          aAC aCL aAL (fun _ => rfl)
      letI : Algebra.IsIntegral A C := integralClosure.algebraIsIntegral
      exact isIntegral_trans (R := A) (A := C) x h1
    · intro hx
      exact isIntegral_of_ringHom_compatible (RingHom.codRestrict ((algebraMap K L).comp (algebraMap A K)) B₀
        (fun a => hAB₀ a)) (fun _ => rfl) hx
  have : normalization B₀ = A' := by
    rw [normalization, hset, Algebra.adjoin_eq]
  rw [← this]; exact hch

end Closure

end Foliation.Curves.GlobalStep
