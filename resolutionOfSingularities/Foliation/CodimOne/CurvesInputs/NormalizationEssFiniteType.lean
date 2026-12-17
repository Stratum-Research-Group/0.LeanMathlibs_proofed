import Foliation.CodimOne.CurvesInputs.LocalMapIntoNormalization
import Foliation.CodimOne.CurvesInputs.ExpansionChoicesExist
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.ParametersAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.ChartRingIsHenselization
import Foliation.CodimOne.CurvesInputs.AMIsHenselization
import Foliation.CodimOne.CurvesInputs.PolynomialsOverValuationRingNormal
import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
import Foliation.CodimOne.CurvesInputs.LocalizationAtKernelOfEv
import Foliation.CodimOne.CurvesInputs.HenselizationLocalIndEtale
import Foliation.CodimOne.CurvesInputs.ParamPolyLocalizationRegular
import Foliation.CodimOne.CurvesInputs.StrictHenselizationOfEssEtale
import Foliation.CodimOne.CurvesInputs.StrictHenselizationAsNormalHenselization
import Foliation.CodimOne.CurvesInputs.NormalityAndDominatingValuation
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

open IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations StrictHenselianSetting CodimOne.CurvesInputs LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.O_isLocalization_A_centrePrime (hS : S.IsStandardRings) :
    @IsLocalization S.affineRing _ (@Ideal.primeCompl _ _ S.centrePrime hS.centrePrime_isPrime) S.localRing _
      (Subalgebra.inclusion (A_le_O_of_isStandardRings hS)).toRingHom.toAlgebra := by
  haveI := hS.centrePrime_isPrime
  letI : Algebra S.affineRing S.localRing := (Subalgebra.inclusion (A_le_O_of_isStandardRings hS)).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    have hinv : ((y : E))⁻¹ ∈ S.localRing := by
      have := div_mem_O_of_not_mem_centrePrime hS 1 y hy
      rwa [OneMemClass.coe_one, one_div] at this
    refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : S.localRing) (Subtype.ext ?_)
    show (y : E) * (y : E)⁻¹ = 1
    exact mul_inv_cancel₀ (coe_ne_zero_of_not_mem_centrePrime hS y hy)
  · intro z
    have hz : (z : E) ∈ (S.localRing : Set E) := z.2
    rw [hS.localRing_eq] at hz
    obtain ⟨a, b', hb, he⟩ := hz
    refine ⟨⟨a, ⟨b', hb⟩⟩, Subtype.ext ?_⟩
    show (z : E) * b' = a
    rw [he, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem_centrePrime hS b' hb)]
  · intro x y hxy
    refine ⟨1, ?_⟩
    have : x = y := Subtype.ext (congrArg Subtype.val hxy : _)
    rw [this]

theorem _root_.Foliation.CodimOne.CurvesInputs.O_isNoetherianRing (hS : S.IsStandardRings) : IsNoetherianRing S.localRing := by
  haveI := hS.centrePrime_isPrime
  letI : Algebra S.affineRing S.localRing := (Subalgebra.inclusion (A_le_O_of_isStandardRings hS)).toRingHom.toAlgebra
  haveI := O_isLocalization_A_centrePrime hS
  haveI : Algebra.FiniteType k S.affineRing := (Subalgebra.fg_iff_finiteType _).1 hS.affineRing_fg
  haveI : IsNoetherianRing S.affineRing := Algebra.FiniteType.isNoetherianRing k S.affineRing
  exact IsLocalization.isNoetherianRing S.centrePrime.primeCompl S.localRing inferInstance

theorem _root_.Foliation.CodimOne.CurvesInputs.O_essFiniteType (hS : S.IsStandardRings) : Algebra.EssFiniteType k S.localRing := by
  haveI := hS.centrePrime_isPrime
  letI : Algebra S.affineRing S.localRing := (Subalgebra.inclusion (A_le_O_of_isStandardRings hS)).toRingHom.toAlgebra
  haveI := O_isLocalization_A_centrePrime hS
  haveI : IsScalarTower k S.affineRing S.localRing := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType k S.affineRing := (Subalgebra.fg_iff_finiteType _).1 hS.affineRing_fg
  haveI : Algebra.EssFiniteType S.affineRing S.localRing := Algebra.EssFiniteType.of_isLocalization S.localRing S.centrePrime.primeCompl
  exact Algebra.EssFiniteType.comp k S.affineRing S.localRing

theorem _root_.Foliation.CodimOne.CurvesInputs.Osharp_finite_over_O (hS : S.IsStandardRings) :
    @Module.Finite S.localRing S.kummerNormalization _ _ (Subalgebra.inclusion (o_le_oSharp_of_isStdRg hS)).toRingHom.toAlgebra.toModule := by
  classical
  haveI := hS.charZero
  haveI : IsIntegrallyClosed S.localRing := hS.localRing_normal
  haveI := CodimOne.CurvesInputs.O_isNoetherianRing hS
  have hOK : S.localRing ≤ S.functionField.toSubalgebra := fun x hx => O_subset_K_of_isStandardRings hS hx
  let K := S.functionField
  letI algOK : Algebra S.localRing K := (Subalgebra.inclusion hOK).toRingHom.toAlgebra
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : FaithfulSMul S.localRing K :=
    (faithfulSMul_iff_algebraMap_injective S.localRing K).2 (Subalgebra.inclusion_injective hOK)
  haveI : IsFractionRing S.localRing K := by
    refine IsFractionRing.of_field S.localRing K fun z => ?_
    obtain ⟨a, ha, b, hb, hb0, he⟩ := hS.affineRing_fraction z z.2
    refine ⟨⟨a, A_le_O_of_isStandardRings hS ha⟩, ⟨b, A_le_O_of_isStandardRings hS hb⟩, Subtype.ext ?_⟩
    rw [he, IntermediateField.coe_div]; rfl
  set s : Set E := {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.regularParams i} with hs
  let L := IntermediateField.adjoin K s
  have hsfin : s.Finite := (Set.finite_range S.regularParams).subset (by rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩)
  have hsint : ∀ x ∈ s, IsIntegral K x := by
    rintro _ ⟨i, hi, rfl⟩
    have hG : S.regularParams i ^ S.rootDegree ∈ S.localRing := hS.regularParams_pow_mem i hi
    refine ⟨Polynomial.X ^ S.rootDegree - Polynomial.C (⟨S.regularParams i ^ S.rootDegree, hOK hG⟩ : K),
      Polynomial.monic_X_pow_sub_C _ (Nat.pos_iff_ne_zero.1 hS.rootDegree_pos), ?_⟩
    simp [Polynomial.eval₂_sub]
  haveI : Finite s := hsfin.to_subtype
  haveI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin hsint
  letI algOL : Algebra S.localRing L := ((algebraMap K L).comp (algebraMap S.localRing K)).toAlgebra
  haveI : IsScalarTower S.localRing K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI algOs : Algebra S.localRing S.kummerNormalization := (Subalgebra.inclusion (o_le_oSharp_of_isStdRg hS)).toRingHom.toAlgebra
  have hOsL : ∀ x ∈ S.kummerNormalization, x ∈ L := by
    intro x hx
    have : x ∈ (S.kummerNormalization : Set E) := hx
    rw [hS.kummerNormalization_eq] at this
    exact this.1
  letI algsL : Algebra S.kummerNormalization L :=
    { smul := fun a b => ⟨(a : E), hOsL _ a.2⟩ * b
      algebraMap := { toFun := fun a => ⟨(a : E), hOsL _ a.2⟩
                      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
      commutes' := fun _ _ => mul_comm _ _
      smul_def' := fun _ _ => rfl }
  haveI : IsScalarTower S.localRing S.kummerNormalization L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let jL : L →ₐ[S.localRing] E :=
    { (IntermediateField.val L).toRingHom with commutes' := fun _ => rfl }
  haveI : IsIntegralClosure S.kummerNormalization S.localRing L := by
    refine ⟨by intro a b h; exact Subtype.ext (congrArg (fun z : L => (z : E)) h), fun {x} => ?_⟩
    constructor
    · intro hx
      have hxE : IsIntegral S.localRing (x : E) := by
        have := hx.map jL; exact this
      have hmem : (x : E) ∈ (S.kummerNormalization : Set E) := by
        rw [hS.kummerNormalization_eq]; exact ⟨x.2, hxE⟩
      exact ⟨⟨x, hmem⟩, Subtype.ext rfl⟩
    · rintro ⟨y, rfl⟩
      have : (y : E) ∈ (S.kummerNormalization : Set E) := y.2
      rw [hS.kummerNormalization_eq] at this
      exact (isIntegral_algHom_iff jL (fun a b h => Subtype.ext h)).1 this.2
  exact IsIntegralClosure.finite S.localRing K L S.kummerNormalization

theorem _root_.Foliation.CodimOne.CurvesInputs.Osharp_essFiniteType (hS : S.IsStandardRings) : Algebra.EssFiniteType k S.kummerNormalization := by
  letI : Algebra S.localRing S.kummerNormalization := (Subalgebra.inclusion (o_le_oSharp_of_isStdRg hS)).toRingHom.toAlgebra
  haveI := Osharp_finite_over_O hS
  haveI := CodimOne.CurvesInputs.O_essFiniteType hS
  haveI : IsScalarTower k S.localRing S.kummerNormalization := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.EssFiniteType.comp k S.localRing S.kummerNormalization

theorem _root_.Foliation.CodimOne.CurvesInputs.Osharp_essFiniteType_over_paramPolyLocalization (hS : S.IsStandardRings) :
    @Algebra.EssFiniteType (paramPolyLocalization S) S.kummerNormalization _ _ (Subalgebra.inclusion (paramPolyLocalization_le_Osharp hS)).toRingHom.toAlgebra := by
  letI : Algebra (paramPolyLocalization S) S.kummerNormalization := (Subalgebra.inclusion (paramPolyLocalization_le_Osharp hS)).toRingHom.toAlgebra
  haveI := CodimOne.CurvesInputs.Osharp_essFiniteType hS
  haveI : IsScalarTower k (paramPolyLocalization S) S.kummerNormalization := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.EssFiniteType.of_comp k (paramPolyLocalization S) S.kummerNormalization

end Foliation.Curves.LocalToGlobal
