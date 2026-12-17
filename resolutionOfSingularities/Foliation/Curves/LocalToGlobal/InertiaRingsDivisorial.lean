import Foliation.Curves.LocalToGlobal.InertiaRings
import Foliation.Curves.GlobalStep.KrullDomainOfNormal
import ResolutionCharZero.ForMathlib.RegularLocalRing

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal Algebra

universe u

variable {L : Type u} [Field L] {K : Subfield L} {O : Subring L}

def divisorialSetOfRings (K : Subfield L) (O Ot : Subring L) {r : ℕ} (n : Fin r → Ot) (hOOt : O ≤ Ot)
    (a : Fin r → ℤ) : Set L :=
  {f | f ∈ K ∧ (∀ i, f * (n i : L) ^ (-a i) ∈ localizationSet Ot (Ideal.span {n i})) ∧
    ∀ Q : Ideal O, Q.IsPrime → Q.height = 1 → (∀ i, Q ≠ contractedGeneratorIdeal Ot n hOOt i) → f ∈ localizationSet O Q}

variable [FiniteDimensional K L] [IsGalois K L] [IsNoetherianRing O] [IsIntegrallyClosed O]
  [IsLocalRing O] [Module.Finite O (integralClosure O L)]
  (hOK : ∀ x ∈ O, x ∈ K) (hfrac : ∀ x, x ∈ K ↔ x ∈ fractionSet O)
  (mt : Ideal (integralClosure O L)) [mt.IsMaximal]
  {r : ℕ} (n : Fin r → localizedNormalization O mt) (m : ℕ) (hm : 0 < m)
  (hprime : ∀ i, (Ideal.span {n i}).IsPrime) (hne : ∀ i, n i ≠ 0)
  (hindep : ∀ i j, i ≠ j → n j ∉ Ideal.span {n i}) (hG : ∀ i, (n i : L) ^ m ∈ O)

include hOK in
theorem le_localizedNormalization : O ≤ localizedNormalization O mt := (le_localizedInertiaInvariants hOK mt).trans (localizedInertiaInvariants_le_localizedNormalization hOK mt)

include hfrac hprime hne hindep hm in

theorem radical_generatorPow_eq_contractedGeneratorIdeal (hRad : EssEtaleOverReducedIsReduced.{u}) (hE29 : UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : UnramifiedIffLeInertiaField.{u})
    (i : Fin r) :
    (Ideal.span {(⟨(n i : L) ^ m, hG i⟩ : O)}).radical = contractedGeneratorIdeal (localizedNormalization O mt) n (le_localizedNormalization hOK mt) i ∧
    (contractedGeneratorIdeal (localizedNormalization O mt) n (le_localizedNormalization hOK mt) i).IsPrime ∧
    (contractedGeneratorIdeal (localizedNormalization O mt) n (le_localizedNormalization hOK mt) i).height = 1 ∧
    (∀ Q : Ideal O, Q.IsPrime → Q.height = 1 → (⟨(n i : L) ^ m, hG i⟩ : O) ∈ Q →
      Q = contractedGeneratorIdeal (localizedNormalization O mt) n (le_localizedNormalization hOK mt) i) ∧
    (∀ j, j ≠ i → contractedGeneratorIdeal (localizedNormalization O mt) n (le_localizedNormalization hOK mt) j ≠ contractedGeneratorIdeal (localizedNormalization O mt) n (le_localizedNormalization hOK mt) i) ∧
    (letI := algebraLocalizedInertiaInvariants hOK mt;
      (Ideal.span {algebraMap O (localizedInertiaInvariants K O hOK mt) ⟨(n i : L) ^ m, hG i⟩}).radical =
        contractedGeneratorIdeal (localizedNormalization O mt) n (localizedInertiaInvariants_le_localizedNormalization hOK mt) i ∧
      (contractedGeneratorIdeal (localizedNormalization O mt) n (le_localizedNormalization hOK mt) i).map (algebraMap O (localizedInertiaInvariants K O hOK mt)) =
        contractedGeneratorIdeal (localizedNormalization O mt) n (localizedInertiaInvariants_le_localizedNormalization hOK mt) i ∧
      (contractedGeneratorIdeal (localizedNormalization O mt) n (localizedInertiaInvariants_le_localizedNormalization hOK mt) i).IsPrime) := by
  have hEt := essentiallyEtale_localizedInertiaInvariants hOK mt hfrac hE29 hE30
  have hC := isKummerInertiaTower_of_essentiallyEtale hOK mt hfrac hEt n m hm hprime hne hindep hG
  letI := algebraLocalizedInertiaInvariants hOK mt
  refine ⟨hC.radical_span_generatorPow i, hC.instIsPrimeBasePrime i, hC.height_basePrime i, fun Q hQ hQh hGQ => ?_,
    fun j hji => hC.basePrime_ne hji, hC.radical_span_generatorPow_inertiaRing i, hC.map_basePrime_eq_inertiaPrime hRad hEt i, hC.instIsPrimeInertiaPrime i⟩
  exact hC.eq_basePrime_of_height_eq_one i Q hQh hGQ

include hfrac hprime hne hindep hm hG in

theorem exists_divisorialSetOfRings_eq_span_of_krullHeightOneDVRIntersection [IsNoetherianRing (localizedNormalization O mt)] (hK : KrullHeightOneDVRIntersection.{u}) (hRad : EssEtaleOverReducedIsReduced.{u})
    (hE29 : UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : UnramifiedIffLeInertiaField.{u}) (a : Fin r → ℤ)
    (ha : ∀ σ ∈ galInertiaSubgroup K O hOK mt, ∏ i, (σ (n i : L) / (n i : L)) ^ a i = 1) :
    ∃ f ∈ divisorialSetOfRings K O (localizedNormalization O mt) n (le_localizedNormalization hOK mt) a,
      (∀ x, x ∈ divisorialSetOfRings K O (localizedNormalization O mt) n (le_localizedNormalization hOK mt) a ↔ ∃ c ∈ O, x = c * f) ∧
      (∃ v : L, v ≠ 0 ∧ v ∈ localizedInertiaInvariants K O hOK mt ∧ v⁻¹ ∈ localizedInertiaInvariants K O hOK mt ∧ f = v * generatorMonomial n a) ∧
      (∀ z : L, z ∈ Submodule.span (localizedInertiaInvariants K O hOK mt) (divisorialSetOfRings K O (localizedNormalization O mt) n (le_localizedNormalization hOK mt) a) ↔
        ∃ y ∈ localizedInertiaInvariants K O hOK mt, z = y * generatorMonomial n a) := by
  have hEt := essentiallyEtale_localizedInertiaInvariants hOK mt hfrac hE29 hE30
  have hC := isKummerInertiaTower_of_essentiallyEtale hOK mt hfrac hEt n m hm hprime hne hindep hG
  have hna : generatorMonomial n a ∈ inertiaFixedField K O hOK mt := by
    show generatorMonomial n a ∈ IntermediateField.fixedField (galInertiaSubgroup K O hOK mt)
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hn0 : ∀ i, (n i : L) ≠ 0 := fun i h => hne i (Subtype.ext h)
    have e : σ (generatorMonomial n a) = (∏ i, (σ (n i : L) / (n i : L)) ^ a i) * generatorMonomial n a := by
      unfold generatorMonomial
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow₀, ← mul_zpow, div_mul_cancel₀ _ (hn0 i)]
    rw [e, ha σ hσ, one_mul]
  letI := algebraLocalizedInertiaInvariants hOK mt
  obtain ⟨f, hf, hgen, v, hv0, hv1, hv2, hfv⟩ := hC.exists_divisorialSet_eq_span hK hRad hEt a hna
  exact ⟨f, hf, hgen, ⟨v, hv0, hv1, hv2, hfv⟩, hC.span_inertiaRing_divisorialSet_eq hK hRad hEt a hna⟩

include hfrac hprime hne hindep hm hG in

theorem exists_divisorialSetOfRings_eq_span [IsNoetherianRing (localizedNormalization O mt)] (hRad : EssEtaleOverReducedIsReduced.{u})
    (hE29 : UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : UnramifiedIffLeInertiaField.{u}) (a : Fin r → ℤ)
    (ha : ∀ σ ∈ galInertiaSubgroup K O hOK mt, ∏ i, (σ (n i : L) / (n i : L)) ^ a i = 1) :
    ∃ f ∈ divisorialSetOfRings K O (localizedNormalization O mt) n (le_localizedNormalization hOK mt) a,
      (∀ x, x ∈ divisorialSetOfRings K O (localizedNormalization O mt) n (le_localizedNormalization hOK mt) a ↔ ∃ c ∈ O, x = c * f) ∧
      (∃ v : L, v ≠ 0 ∧ v ∈ localizedInertiaInvariants K O hOK mt ∧ v⁻¹ ∈ localizedInertiaInvariants K O hOK mt ∧ f = v * generatorMonomial n a) ∧
      (∀ z : L, z ∈ Submodule.span (localizedInertiaInvariants K O hOK mt) (divisorialSetOfRings K O (localizedNormalization O mt) n (le_localizedNormalization hOK mt) a) ↔
        ∃ y ∈ localizedInertiaInvariants K O hOK mt, z = y * generatorMonomial n a) :=
  exists_divisorialSetOfRings_eq_span_of_krullHeightOneDVRIntersection hOK hfrac mt n m hm hprime hne hindep hG GlobalStep.krullHeightOneDVRIntersection hRad hE29 hE30 a ha

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

theorem generator_conditions_of_regularParameters {R : Type*} [CommRing R] [IsRegularLocalRing R] {r : ℕ} (n : Fin r → R)
    (hx : ∀ i, n i ∈ IsLocalRing.maximalIdeal R)
    (hli : LinearIndependent (IsLocalRing.ResidueField R)
      (fun i => (IsLocalRing.maximalIdeal R).toCotangent ⟨n i, hx i⟩ :
        Fin r → IsLocalRing.CotangentSpace R)) :
    (∀ i, (Ideal.span {n i}).IsPrime) ∧ (∀ i, n i ≠ 0) ∧
      (∀ i j, i ≠ j → n j ∉ Ideal.span {n i}) := by
  refine ⟨fun i => IsRegularLocalRing.isPrime_span_singleton n hx hli i, fun i h => ?_,
    fun i j hij => IsRegularLocalRing.notMem_span_singleton n hx hli hij⟩
  apply IsRegularLocalRing.notMem_maximalIdeal_sq n hx hli i
  rw [h]; exact Ideal.zero_mem _

end Foliation.Curves.LocalToGlobal
