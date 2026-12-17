import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.SmoothCharts
import Desingularization.CommutativeAlgebra.KrullDimMvPolynomial
import Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen.KaehlerDifferentialRank
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
open Polynomial TensorProduct Module

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

section

lemma finrank_fibre_eq_rankAtStalk {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Flat R M] (P : PrimeSpectrum R) :
    finrank P.asIdeal.ResidueField (P.asIdeal.ResidueField ⊗[R] M) = rankAtStalk M P := by
  exact (Module.rankAtStalk_eq P).symm

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]

lemma rankAtStalk_kaehler_eq_add_one [Algebra k[X] B] [IsScalarTower k k[X] B] [Algebra.Smooth k[X] B]
    (P : PrimeSpectrum B) :
    rankAtStalk (Ω[B⁄k]) P = rankAtStalk (Ω[B⁄k[X]]) P + 1 := by
  have : Nontrivial B := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact P.isPrime.ne_top (Subsingleton.elim _ _)
  have hex := KaehlerDifferential.exact_mapBaseChange_map k k[X] B
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange k k[X] B) := by
    have hδ := Algebra.H1Cotangent.exact_δ_mapBaseChange k k[X] B
    haveI : Subsingleton (Algebra.H1Cotangent k[X] B) :=
      Algebra.FormallySmooth.subsingleton_h1Cotangent
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (hδ x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (KaehlerDifferential.map k k[X] B B)
    LinearMap.id (KaehlerDifferential.map_surjective k k[X] B)
  let e := (hex.splitSurjectiveEquiv hinj ⟨l, hl⟩).1
  let e1 : B ⊗[k[X]] Ω[k[X]⁄k] ≃ₗ[B] B :=
    (AlgebraTensorModule.congr (LinearEquiv.refl B B) (KaehlerDifferential.polynomialEquiv k)).trans
      (AlgebraTensorModule.rid k[X] B B)
  let e2 := e.trans (LinearEquiv.prodCongr e1 (LinearEquiv.refl B (Ω[B⁄k[X]])))
  rw [congrFun (rankAtStalk_eq_of_equiv e2) P, congrFun (rankAtStalk_prod B (Ω[B⁄k[X]])) P]
  simp [rankAtStalk_self, add_comm]

end

section

variable {k : Type u} [Field k]

lemma rankAtStalk_kaehler_minimalPrime [PerfectField k] {B : Type u} [CommRing B] [Algebra k B] [Algebra.Smooth k B]
    [IsReduced B] (q : Ideal B) [q.IsPrime] (hq : q ∈ minimalPrimes B) :
    (rankAtStalk (Ω[B⁄k]) ⟨q, inferInstance⟩ : Cardinal) = Algebra.trdeg k (Localization.AtPrime q) := by
  have : Ring.KrullDimLE 0 (Localization.AtPrime q) := .of_isLocalization _ hq _
  letI : Field (Localization.AtPrime q) := Ring.KrullDimLE.isField_of_isReduced.toField
  let e : LocalizedModule q.primeCompl (Ω[B⁄k]) ≃ₗ[Localization.AtPrime q]
      Ω[Localization.AtPrime q⁄k] :=
    (IsLocalizedModule.linearEquiv q.primeCompl (LocalizedModule.mkLinearMap _ _)
      (KaehlerDifferential.map k k B (Localization.AtPrime q))).extendScalarsOfIsLocalization
      q.primeCompl _
  rw [rankAtStalk]
  erw [e.finrank_eq]
  exact Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen.finrank_kaehlerDifferential_eq_trdeg k _

lemma trdeg_localization_atPrime_eq {B L : Type u} [CommRing B] [IsReduced B] [Algebra k B] [Field L] [Algebra k L]
    (φ : B →ₐ[k] L) [(RingHom.ker φ).IsPrime] (hq : RingHom.ker φ ∈ minimalPrimes B)
    (halg : ∀ (S : Type u) [Field S] [Algebra S L], (∀ b, φ b ∈ (algebraMap S L).range) →
      Algebra.IsAlgebraic S L) :
    Algebra.trdeg k (Localization.AtPrime (RingHom.ker φ)) = Algebra.trdeg k L := by
  have : Ring.KrullDimLE 0 (Localization.AtPrime (RingHom.ker φ)) := .of_isLocalization _ hq _
  letI : Field (Localization.AtPrime (RingHom.ker φ)) :=
    Ring.KrullDimLE.isField_of_isReduced.toField
  have hu : ∀ y : (RingHom.ker φ).primeCompl, IsUnit (φ y) := fun y =>
    isUnit_iff_ne_zero.2 (fun h => y.2 (RingHom.mem_ker.2 h))
  let f : Localization.AtPrime (RingHom.ker φ) →ₐ[k] L :=
    IsLocalization.liftAlgHom (M := (RingHom.ker φ).primeCompl) (f := φ) hu
  letI : Algebra (Localization.AtPrime (RingHom.ker φ)) L := f.toRingHom.toAlgebra
  haveI : IsScalarTower k (Localization.AtPrime (RingHom.ker φ)) L :=
    IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  have hrange : ∀ b, φ b ∈ (algebraMap (Localization.AtPrime (RingHom.ker φ)) L).range := by
    intro b
    refine ⟨algebraMap B _ b, ?_⟩
    change f (algebraMap B _ b) = φ b
    rw [IsLocalization.liftAlgHom_apply]
    exact IsLocalization.lift_eq _ _
  haveI := halg _ hrange
  have h := trdeg_add_eq (R := k) (S := Localization.AtPrime (RingHom.ker φ)) (A := L)
  rw [_root_.trdeg_eq_zero (R := Localization.AtPrime (RingHom.ker φ)) (A := L), add_zero] at h
  exact h

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]

noncomputable def pairToFinsupp : ℕ × ℕ →+ (Fin 2 →₀ ℕ) :=
  (Finsupp.singleAddHom 0).comp (AddMonoidHom.fst ℕ ℕ) + (Finsupp.singleAddHom 1).comp (AddMonoidHom.snd ℕ ℕ)

lemma pairToFinsupp_injective : Function.Injective pairToFinsupp := by
  intro a b h
  have h0 := congrArg (fun f => f 0) h
  have h1 := congrArg (fun f => f 1) h
  simp [pairToFinsupp] at h0 h1
  exact Prod.ext h0 h1

lemma isReduced_ambient [IsReduced A] : IsReduced K := by
  exact isReduced_localizationPreserves (nonZeroDivisors A) K inferInstance

lemma isReduced_chart [IsReduced A] (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : IsReduced (Q.Chart h₁ h₂) := by
  have : IsReduced K := isReduced_ambient (A := A)
  have hinj : Function.Injective (AddMonoidAlgebra.mapDomainRingHom K pairToFinsupp :
      AddMonoidAlgebra K (ℕ × ℕ) →+* MvPolynomial (Fin 2) K) :=
    AddMonoidAlgebra.mapDomain_injective pairToFinsupp_injective
  have : IsReduced (AddMonoidAlgebra K (ℕ × ℕ)) := isReduced_of_injective _ hinj
  have : IsReduced Q.bigradedAlgebra := isReduced_of_injective (Q.bigradedAlgebra.val : Q.bigradedAlgebra →ₐ[A] AddMonoidAlgebra K (ℕ × ℕ)) Subtype.val_injective
  exact isReduced_localizationPreserves (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) (Q.Chart h₁ h₂) inferInstance

abbrev QuotientField (p : Ideal A) : Type u := FractionRing (A ⧸ p)

abbrev TwoVariableField (p : Ideal A) : Type u := FractionRing (MvPolynomial (Fin 2) (QuotientField p))

variable (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A)

noncomputable def toQuotientField : K →+* QuotientField p :=
  IsLocalization.lift (M := nonZeroDivisors A) (S := K)
    (g := (algebraMap (A ⧸ p) (QuotientField p)).comp (Ideal.Quotient.mk p)) (fun y => by
      refine isUnit_iff_ne_zero.2 ?_
      rw [RingHom.comp_apply, Ne, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
      exact fun h => Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) h y.2)

lemma toQuotientField_algebraMap (a : A) : toQuotientField p hp (algebraMap A K a) = algebraMap (A ⧸ p) (QuotientField p) (Ideal.Quotient.mk p a) := by
  rw [toQuotientField, IsLocalization.lift_eq]
  rfl

noncomputable def monoidAlgebraToTwoVariable : AddMonoidAlgebra K (ℕ × ℕ) →+* TwoVariableField p :=
  (algebraMap (MvPolynomial (Fin 2) (QuotientField p)) (TwoVariableField p)).comp
    ((MvPolynomial.map (toQuotientField p hp)).comp
      (AddMonoidAlgebra.mapDomainRingHom K pairToFinsupp : AddMonoidAlgebra K (ℕ × ℕ) →+* MvPolynomial (Fin 2) K))

lemma monomial_pairToFinsupp {R : Type u} [CommRing R] (ν : ℕ × ℕ) (c : R) :
    MvPolynomial.monomial (pairToFinsupp ν) c = MvPolynomial.C c * MvPolynomial.X 0 ^ ν.1 * MvPolynomial.X 1 ^ ν.2 := by
  simp only [pairToFinsupp, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply,
    AddMonoidHom.coe_fst, AddMonoidHom.coe_snd]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul]
  simp

lemma monoidAlgebraToTwoVariable_single (ν : ℕ × ℕ) (x : K) :
    monoidAlgebraToTwoVariable p hp (AddMonoidAlgebra.single ν x) =
      algebraMap (MvPolynomial (Fin 2) (QuotientField p)) (TwoVariableField p) (MvPolynomial.monomial (pairToFinsupp ν) (toQuotientField p hp x)) := by
  simp only [monoidAlgebraToTwoVariable, RingHom.comp_apply]
  congr 1
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  exact MvPolynomial.map_monomial _ _ _

lemma monoidAlgebraToTwoVariable_single_eq_zero_iff (ν : ℕ × ℕ) (x : K) :
    monoidAlgebraToTwoVariable p hp (AddMonoidAlgebra.single ν x) = 0 ↔ toQuotientField p hp x = 0 := by
  rw [monoidAlgebraToTwoVariable_single, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    MvPolynomial.monomial_eq_zero]

lemma toQuotientField_coeff_eq_zero (f : AddMonoidAlgebra K (ℕ × ℕ)) (h : monoidAlgebraToTwoVariable p hp f = 0) (m : Fin 2 →₀ ℕ) :
    toQuotientField p hp (MvPolynomial.coeff m
      (AddMonoidAlgebra.mapDomainRingHom K pairToFinsupp f : MvPolynomial (Fin 2) K)) = 0 := by
  have h' : MvPolynomial.map (toQuotientField p hp)
      (AddMonoidAlgebra.mapDomainRingHom K pairToFinsupp f : MvPolynomial (Fin 2) K) = 0 := by
    simp only [monoidAlgebraToTwoVariable, RingHom.comp_apply] at h
    exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 h
  have := congrArg (MvPolynomial.coeff m) h'
  rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at this

omit [p.IsPrime] in
lemma eq_zero_of_toQuotientField_eq_zero [IsReduced A] (x : K)
    (h : ∀ (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A), toQuotientField p hp x = 0) : x = 0 := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) (S := K) x
  simp only at h ⊢
  have ha : a ∈ sInf (minimalPrimes A) := by
    refine Submodule.mem_sInf.2 fun (q : Ideal A) hq => ?_
    have : q.IsPrime := hq.1.1
    have hx := h q hq
    have h2 : toQuotientField q hq (algebraMap A K a) = 0 := by
      rw [← IsLocalization.mk'_spec K a s, map_mul, hx, zero_mul]
    rw [toQuotientField_algebraMap, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem] at h2
    exact h2
  change a ∈ sInf (Ideal.minimalPrimes (⊥ : Ideal A)) at ha
  rw [Ideal.sInf_minimalPrimes] at ha
  obtain ⟨k, hk⟩ := ha
  have ha0 : a = 0 := IsReduced.eq_zero a ⟨k, Ideal.mem_bot.1 hk⟩
  rw [ha0, IsLocalization.mk'_zero]

omit [p.IsPrime] in
lemma monoidAlgebra_eq_zero_of_forall [IsReduced A] (f : AddMonoidAlgebra K (ℕ × ℕ))
    (h : ∀ (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A), monoidAlgebraToTwoVariable p hp f = 0) : f = 0 := by
  have hinj : Function.Injective (AddMonoidAlgebra.mapDomainRingHom K pairToFinsupp :
      AddMonoidAlgebra K (ℕ × ℕ) →+* MvPolynomial (Fin 2) K) :=
    AddMonoidAlgebra.mapDomain_injective pairToFinsupp_injective
  apply hinj
  rw [map_zero]
  ext m
  rw [MvPolynomial.coeff_zero_apply]
  exact eq_zero_of_toQuotientField_eq_zero (A := A) _
    (fun p _ hp => toQuotientField_coeff_eq_zero p hp f (h p hp) m)

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]
  (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
  (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A)

noncomputable def bigradedToTwoVariable : Q.bigradedAlgebra →+* TwoVariableField p := (monoidAlgebraToTwoVariable p hp).comp (Q.bigradedAlgebra.val : Q.bigradedAlgebra →ₐ[A] _).toRingHom

lemma bigradedToTwoVariable_generator {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    bigradedToTwoVariable Q p hp (Q.generator hx) = monoidAlgebraToTwoVariable p hp (AddMonoidAlgebra.single ν x) := rfl

def GeneratorsNonvanish (m₁ m₂ : K) : Prop := toQuotientField p hp m₁ ≠ 0 ∧ toQuotientField p hp m₂ ≠ 0

lemma bigradedToTwoVariable_generator_mul_ne_zero (hr : GeneratorsNonvanish p hp m₁ m₂) : bigradedToTwoVariable Q p hp (Q.generator h₁ * Q.generator h₂) ≠ 0 := by
  rw [map_mul, bigradedToTwoVariable_generator, bigradedToTwoVariable_generator]
  exact mul_ne_zero ((monoidAlgebraToTwoVariable_single_eq_zero_iff p hp _ _).not.2 hr.1)
    ((monoidAlgebraToTwoVariable_single_eq_zero_iff p hp _ _).not.2 hr.2)

noncomputable def chartToGenericFibre (hr : GeneratorsNonvanish p hp m₁ m₂) : Q.Chart h₁ h₂ →+* TwoVariableField p :=
  IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂) (bigradedToTwoVariable_generator_mul_ne_zero Q h₁ h₂ p hp hr).isUnit

lemma chartToGenericFibre_algebraMap (hr : GeneratorsNonvanish p hp m₁ m₂) (x : Q.bigradedAlgebra) :
    chartToGenericFibre Q h₁ h₂ p hp hr (algebraMap Q.bigradedAlgebra _ x) = bigradedToTwoVariable Q p hp x := by
  exact IsLocalization.lift_eq _ _

lemma chartToGenericFibre_parameter_ne_zero (hr : GeneratorsNonvanish p hp m₁ m₂) : chartToGenericFibre Q h₁ h₂ p hp hr (Q.chartParameter h₁ h₂) ≠ 0 := by
  intro h0
  have key := congrArg (chartToGenericFibre Q h₁ h₂ p hp hr) (SmoothCharts.chartCoordinate_mul_eq h₁ h₂)
  rw [map_mul, h0, zero_mul, chartToGenericFibre_algebraMap, map_mul, bigradedToTwoVariable_generator,
    bigradedToTwoVariable_generator] at key
  exact mul_ne_zero ((monoidAlgebraToTwoVariable_single_eq_zero_iff p hp _ _).not.2 hr.2)
    ((monoidAlgebraToTwoVariable_single_eq_zero_iff p hp _ _).not.2 hr.1) key.symm

noncomputable def toGenericFibre (hr : GeneratorsNonvanish p hp m₁ m₂) : Localization.Away (Q.chartParameter h₁ h₂) →+* TwoVariableField p :=
  IsLocalization.Away.lift (Q.chartParameter h₁ h₂) (chartToGenericFibre_parameter_ne_zero Q h₁ h₂ p hp hr).isUnit

lemma toGenericFibre_algebraMap (hr : GeneratorsNonvanish p hp m₁ m₂) (c : Q.Chart h₁ h₂) :
    toGenericFibre Q h₁ h₂ p hp hr (algebraMap _ _ c) = chartToGenericFibre Q h₁ h₂ p hp hr c := by
  exact IsLocalization.lift_eq _ _

omit [p.IsPrime] in
lemma eq_zero_of_toGenericFibre [IsReduced A] (b : Localization.Away (Q.chartParameter h₁ h₂))
    (h : ∀ (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A) (hr : GeneratorsNonvanish p hp m₁ m₂),
      toGenericFibre Q h₁ h₂ p hp hr b = 0) : b = 0 := by
  classical
  have key : ∀ z : Q.bigradedAlgebra, (∀ (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A)
      (hr : GeneratorsNonvanish p hp m₁ m₂), bigradedToTwoVariable Q p hp z = 0) →
      z * (Q.generator h₁ * Q.generator h₂) = 0 := by
    intro z hz
    apply Subtype.ext
    show ((z * (Q.generator h₁ * Q.generator h₂) : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) = 0
    apply monoidAlgebra_eq_zero_of_forall (A := A)
    intro p _ hp
    show bigradedToTwoVariable Q p hp (z * (Q.generator h₁ * Q.generator h₂)) = 0
    rw [map_mul]
    by_cases hr : GeneratorsNonvanish p hp m₁ m₂
    · rw [hz p hp hr, zero_mul]
    · rw [map_mul, bigradedToTwoVariable_generator, bigradedToTwoVariable_generator]
      unfold GeneratorsNonvanish at hr
      rw [not_and_or] at hr
      rcases hr with hr | hr
      · rw [(monoidAlgebraToTwoVariable_single_eq_zero_iff p hp _ _).2 (not_not.1 hr)]; simp
      · rw [(monoidAlgebraToTwoVariable_single_eq_zero_iff p hp _ _).2 (not_not.1 hr)]; simp
  have key2 : ∀ c : Q.Chart h₁ h₂, (∀ (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A)
      (hr : GeneratorsNonvanish p hp m₁ m₂), chartToGenericFibre Q h₁ h₂ p hp hr c = 0) → c = 0 := by
    intro c hc
    obtain ⟨⟨z, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) c
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨_, Submonoid.mem_powers _⟩, ?_⟩
    rw [mul_comm]
    apply key
    intro p _ hp hr
    have hs := congrArg (chartToGenericFibre Q h₁ h₂ p hp hr) (IsLocalization.mk'_spec (Q.Chart h₁ h₂) z y)
    rw [map_mul, hc p hp hr, zero_mul, chartToGenericFibre_algebraMap] at hs
    exact hs.symm
  obtain ⟨⟨c, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Q.chartParameter h₁ h₂)) b
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨1, ?_⟩
  rw [OneMemClass.coe_one, one_mul]
  apply key2
  intro p _ hp hr
  have hs := congrArg (toGenericFibre Q h₁ h₂ p hp hr)
    (IsLocalization.mk'_spec (Localization.Away (Q.chartParameter h₁ h₂)) c y)
  rw [map_mul, h p hp hr, zero_mul, toGenericFibre_algebraMap] at hs
  exact hs.symm

omit [p.IsPrime] in
lemma exists_ker_toGenericFibre_eq [IsReduced A] [IsNoetherianRing A] (q : Ideal (Localization.Away (Q.chartParameter h₁ h₂)))
    (hq : q ∈ minimalPrimes (Localization.Away (Q.chartParameter h₁ h₂))) :
    ∃ (p : Ideal A) (_ : p.IsPrime) (hp : p ∈ minimalPrimes A) (hr : GeneratorsNonvanish p hp m₁ m₂),
      RingHom.ker (toGenericFibre Q h₁ h₂ p hp hr) = q := by
  classical
  by_contra hne
  push Not at hne
  have hqP : q.IsPrime := hq.1.1
  have hex : ∀ (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A) (hr : GeneratorsNonvanish p hp m₁ m₂),
      ∃ x ∈ RingHom.ker (toGenericFibre Q h₁ h₂ p hp hr), x ∉ q := by
    intro p _ hp hr
    by_contra hc
    push Not at hc
    exact hne p ‹_› hp hr (Minimal.eq_of_le (P := fun I : Ideal (Localization.Away (Q.chartParameter h₁ h₂)) => I.IsPrime ∧ ⊥ ≤ I)
      hq ⟨RingHom.ker_isPrime _, bot_le⟩ hc)
  let f : Ideal A → Localization.Away (Q.chartParameter h₁ h₂) := fun p =>
    if h : ∃ (_ : p.IsPrime) (hp : p ∈ minimalPrimes A), GeneratorsNonvanish p hp m₁ m₂ then
      Classical.choose (@hex p h.1 h.2.1 h.2.2)
    else 1
  have hfq : ∀ p, f p ∉ q := by
    intro p
    simp only [f]
    split_ifs with h
    · exact (Classical.choose_spec (@hex p h.1 h.2.1 h.2.2)).2
    · exact fun h1 => hqP.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  let T : Finset (Ideal A) := (minimalPrimes.finite_of_isNoetherianRing A).toFinset
  have hxq : ∏ p ∈ T, f p ∉ q := by
    intro hmem
    obtain ⟨p, -, hp⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hqP)).1 hmem
    exact hfq p hp
  have hx0 : ∏ p ∈ T, f p = 0 := by
    apply eq_zero_of_toGenericFibre Q h₁ h₂
    intro p _ hp hr
    rw [map_prod]
    apply Finset.prod_eq_zero (i := p) ((Set.Finite.mem_toFinset _).2 hp)
    have h : ∃ (_ : p.IsPrime) (hp : p ∈ minimalPrimes A), GeneratorsNonvanish p hp m₁ m₂ := ⟨‹_›, hp, hr⟩
    simp only [f, dif_pos h]
    exact RingHom.mem_ker.1 (Classical.choose_spec (@hex p h.1 h.2.1 h.2.2)).1
  exact hxq (hx0 ▸ q.zero_mem)

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]
  (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
  (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A)

lemma algebraMap_C_twoVariable (c : QuotientField p) :
    algebraMap (MvPolynomial (Fin 2) (QuotientField p)) (TwoVariableField p) (MvPolynomial.C c) = algebraMap (QuotientField p) (TwoVariableField p) c := by
  rfl

lemma toGenericFibre_algebraMap_base (hr : GeneratorsNonvanish p hp m₁ m₂) (a : A) :
    toGenericFibre Q h₁ h₂ p hp hr (algebraMap A (Localization.Away (Q.chartParameter h₁ h₂)) a) =
      algebraMap (QuotientField p) (TwoVariableField p) (algebraMap (A ⧸ p) (QuotientField p) (Ideal.Quotient.mk p a)) := by
  rw [IsScalarTower.algebraMap_apply A (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)),
    toGenericFibre_algebraMap, IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂),
    chartToGenericFibre_algebraMap]
  unfold bigradedToTwoVariable
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, monoidAlgebraToTwoVariable_single, map_zero,
    MvPolynomial.monomial_zero', toQuotientField_algebraMap, algebraMap_C_twoVariable]

lemma trdeg_twoVariableField (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (n : ℕ)
    (hdim : ringKrullDim (A ⧸ p) = n) : Algebra.trdeg k (TwoVariableField p) = n + 2 := by
  have : Algebra.FiniteType k (A ⧸ p) := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ k p) (Ideal.Quotient.mkₐ_surjective k p)
  obtain ⟨s, hs, ht⟩ :=
    Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k (A ⧸ p)
  have hsn : s = n := by
    rw [hdim] at hs
    exact_mod_cast hs.symm
  subst hsn
  have := IsLocalization.isAlgebraic (QuotientField p) (nonZeroDivisors (A ⧸ p))
  have := IsLocalization.isAlgebraic (TwoVariableField p) (nonZeroDivisors (MvPolynomial (Fin 2) (QuotientField p)))
  have h1 := trdeg_add_eq k (A ⧸ p) (A := QuotientField p)
  have h2 := trdeg_add_eq k (QuotientField p) (A := TwoVariableField p)
  have h3 := trdeg_add_eq (QuotientField p) (MvPolynomial (Fin 2) (QuotientField p)) (A := TwoVariableField p)
  rw [trdeg_eq_zero (R := A ⧸ p) (A := QuotientField p)] at h1
  rw [trdeg_eq_zero (R := MvPolynomial (Fin 2) (QuotientField p)) (A := TwoVariableField p),
    MvPolynomial.trdeg_of_isDomain] at h3
  rw [← h2, ← h3, ← h1, ht]
  simp

lemma isAlgebraic_twoVariableField (hr : GeneratorsNonvanish p hp m₁ m₂) (S : Type u) [Field S] [Algebra S (TwoVariableField p)]
    (hS : ∀ b, toGenericFibre Q h₁ h₂ p hp hr b ∈ (algebraMap S (TwoVariableField p)).range) : Algebra.IsAlgebraic S (TwoVariableField p) := by
  classical
  let F := algebraicClosure S (TwoVariableField p)
  have hS' : ∀ b, toGenericFibre Q h₁ h₂ p hp hr b ∈ F := fun b => by
    obtain ⟨s, hs⟩ := hS b
    rw [← hs]
    exact F.algebraMap_mem s
  have hA : ∀ a : A, algebraMap (QuotientField p) (TwoVariableField p)
      (algebraMap (A ⧸ p) (QuotientField p) (Ideal.Quotient.mk p a)) ∈ F := fun a => by
    rw [← toGenericFibre_algebraMap_base Q h₁ h₂ p hp hr a]
    exact hS' _
  have hQF : ∀ c : QuotientField p, algebraMap (QuotientField p) (TwoVariableField p) c ∈ F := fun c => by
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ p) c
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [map_div₀]
    exact F.div_mem (hA a) (hA b)
  have hmon : ∀ {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν),
      algebraMap (QuotientField p) (TwoVariableField p) (toQuotientField p hp x) *
        algebraMap (MvPolynomial (Fin 2) (QuotientField p)) (TwoVariableField p) (MvPolynomial.X 0) ^ ν.1 *
        algebraMap (MvPolynomial (Fin 2) (QuotientField p)) (TwoVariableField p) (MvPolynomial.X 1) ^ ν.2 ∈ F := by
    intro ν x hx
    have hb := hS' (algebraMap (Q.Chart h₁ h₂) _ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx)))
    rwa [toGenericFibre_algebraMap, chartToGenericFibre_algebraMap, bigradedToTwoVariable_generator,
      monoidAlgebraToTwoVariable_single, monomial_pairToFinsupp, map_mul, map_mul, map_pow, map_pow,
      algebraMap_C_twoVariable] at hb
  have hvar : ∀ (i : Fin 2) (c : QuotientField p) (d : ℕ), c ≠ 0 →
      algebraMap (QuotientField p) (TwoVariableField p) c *
        algebraMap (MvPolynomial (Fin 2) (QuotientField p)) (TwoVariableField p) (MvPolynomial.X i) ^ (d + 1) ∈ F →
      algebraMap (MvPolynomial (Fin 2) (QuotientField p)) (TwoVariableField p) (MvPolynomial.X i) ∈ F := by
    intro i c d hc h
    have hc' : algebraMap (QuotientField p) (TwoVariableField p) c ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap (QuotientField p) (TwoVariableField p)).injective]
      exact hc
    have hpow := F.mul_mem (F.inv_mem (hQF c)) h
    rw [← mul_assoc, inv_mul_cancel₀ hc', one_mul] at hpow
    exact mem_algebraicClosure_iff.2 (IsAlgebraic.of_pow (Nat.succ_pos d) (mem_algebraicClosure_iff.1 hpow))
  have hX0 := hvar 0 _ n hr.1 (by simpa using hmon h₁)
  have hX1 := hvar 1 _ n' hr.2 (by simpa using hmon h₂)
  have hP : ∀ P : MvPolynomial (Fin 2) (QuotientField p), algebraMap _ (TwoVariableField p) P ∈ F := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [algebraMap_C_twoVariable]
      exact hQF c
    | add P₁ P₂ ih₁ ih₂ =>
      rw [RingHom.map_add]
      exact F.add_mem ih₁ ih₂
    | mul_X P i ih =>
      rw [map_mul]
      refine F.mul_mem ih ?_
      fin_cases i
      exacts [hX0, hX1]
  refine ⟨fun x => ?_⟩
  obtain ⟨P, R, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) (QuotientField p)) x
  exact mem_algebraicClosure_iff.1 (F.div_mem (hP P) (hP R))

end
end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

section

private lemma ge_finrank_transport {R B B' : Type u} [CommRing R] [CommRing B] [CommRing B'] [Algebra R B] [Algebra R B']
    (θ : B ≃ₐ[R] B') (P' : PrimeSpectrum B') :
    finrank P'.asIdeal.ResidueField (P'.asIdeal.ResidueField ⊗[B'] Ω[B'⁄R]) =
      finrank (PrimeSpectrum.comap θ.toRingHom P').asIdeal.ResidueField
        ((PrimeSpectrum.comap θ.toRingHom P').asIdeal.ResidueField ⊗[B] Ω[B⁄R]) := by
  letI : Algebra B B' := θ.toRingHom.toAlgebra
  haveI : IsScalarTower R B B' := IsScalarTower.of_algebraMap_eq (fun r => (θ.commutes r).symm)
  let θ' : B ≃ₐ[B] B' := { θ.toRingEquiv with commutes' := fun b => rfl }
  haveI : Algebra.FormallyEtale B B' := Algebra.FormallyEtale.of_equiv θ'
  set P := PrimeSpectrum.comap θ.toRingHom P'
  let e1 : P'.asIdeal.ResidueField ⊗[B'] Ω[B'⁄R] ≃ₗ[P'.asIdeal.ResidueField] P'.asIdeal.ResidueField ⊗[B] Ω[B⁄R] :=
    (LinearEquiv.baseChange B' P'.asIdeal.ResidueField _ _ (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B B').symm).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange B B' P'.asIdeal.ResidueField P'.asIdeal.ResidueField Ω[B⁄R])
  rw [e1.finrank_eq]
  let i : P.asIdeal.ResidueField ≃+* P'.asIdeal.ResidueField := Ideal.residueFieldRingEquiv P.asIdeal P'.asIdeal θ.toRingEquiv rfl
  letI : Algebra P.asIdeal.ResidueField P'.asIdeal.ResidueField := i.toRingHom.toAlgebra
  haveI : IsScalarTower B P.asIdeal.ResidueField P'.asIdeal.ResidueField := IsScalarTower.of_algebraMap_eq (fun b => by
    show algebraMap B' P'.asIdeal.ResidueField (θ b) = i (algebraMap B P.asIdeal.ResidueField b)
    simp only [i, Ideal.residueFieldRingEquiv, IsLocalRing.ResidueField.mapEquiv]
    rw [IsScalarTower.algebraMap_apply B (Localization.AtPrime P.asIdeal) P.asIdeal.ResidueField,
      IsScalarTower.algebraMap_apply B' (Localization.AtPrime P'.asIdeal) P'.asIdeal.ResidueField]
    show _ = IsLocalRing.ResidueField.map _ (IsLocalRing.residue _ _)
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    exact (Localization.localRingHom_to_map P.asIdeal P'.asIdeal θ.toRingEquiv.toRingHom rfl b).symm)
  let e2 : P'.asIdeal.ResidueField ⊗[P.asIdeal.ResidueField] (P.asIdeal.ResidueField ⊗[B] Ω[B⁄R]) ≃ₗ[P'.asIdeal.ResidueField] P'.asIdeal.ResidueField ⊗[B] Ω[B⁄R] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange B P.asIdeal.ResidueField P'.asIdeal.ResidueField P'.asIdeal.ResidueField Ω[B⁄R]
  rw [← e2.finrank_eq, Module.finrank_baseChange]
lemma smooth_and_finrank_of_algEquiv {R B B' : Type u} [CommRing R] [CommRing B] [CommRing B'] [Algebra R B] [Algebra R B']
    (θ : B ≃ₐ[R] B') (D : ℕ) (hS : Algebra.Smooth R B)
    (hr : ∀ P : PrimeSpectrum B, finrank P.asIdeal.ResidueField
      (P.asIdeal.ResidueField ⊗[B] Ω[B⁄R]) = D) :
    Algebra.Smooth R B' ∧ ∀ P : PrimeSpectrum B', finrank P.asIdeal.ResidueField
      (P.asIdeal.ResidueField ⊗[B'] Ω[B'⁄R]) = D := by
  haveI := hS
  refine ⟨Algebra.Smooth.of_equiv θ, fun P' => ?_⟩
  rw [ge_finrank_transport θ P']
  exact hr _

end

def ChartSmoothOfDimension (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    (Q : BigradedData A K) {n₁ n₁' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n₁' + 1))
    (D : ℕ) : Prop :=
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂)) ∧
    ∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
      Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
        P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = D

lemma hasRelativeDimension_iff_chart (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    (Q : BigradedData A K) (D : ℕ) :
    HasRelativeDimension k Q D ↔ ∀ (n₁ n₁' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n₁' + 1)),
      ChartSmoothOfDimension k Q h₁ h₂ D := by
  rfl

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

noncomputable def restrictToIdempotent (Q : BigradedData A K) (e : K) : BigradedData A (Localization.Away e) where
  piece ν := (Q.piece ν).map (IsScalarTower.toAlgHom A K (Localization.Away e)).toLinearMap
  one_mem_piece := ⟨1, Q.one_mem_piece, by simp⟩
  mul_mem_piece ν ν' x y hx hy := by
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨x * y, Q.mul_mem_piece ν ν' x y hx hy, by simp⟩
  piece_step n n' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Q.piece_step n n' hx, rfl⟩
  baseIdeal := Q.baseIdeal

lemma restrictToIdempotent_isRestriction (Q : BigradedData A K) (e : K) : IsRestriction Q e (restrictToIdempotent Q e) := by
  refine ⟨rfl, fun ν => ?_⟩
  ext x
  simp [restrictToIdempotent]

variable (e : K) (he : IsIdempotentElem e)

include he in
lemma algebraMap_away_idempotent_self : algebraMap K (Localization.Away e) e = 1 := by
  have hu : IsUnit (algebraMap K (Localization.Away e) e) := IsLocalization.Away.algebraMap_isUnit e
  have h2 : algebraMap K (Localization.Away e) e * algebraMap K (Localization.Away e) e =
      algebraMap K (Localization.Away e) e * 1 := by
    rw [← map_mul, he.eq, mul_one]
  exact hu.mul_left_cancel h2

include he in
lemma idempotent_mul_eq_zero_of_algebraMap_eq_zero {x : K} (hx : algebraMap K (Localization.Away e) x = 0) : e * x = 0 := by
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers e) _ x).mp hx
  cases k with
  | zero => simp at hk; simp [hk]
  | succ k => simpa [he.pow_succ_eq] using hk

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
  (Q : BigradedData A K) (e : K) (he : IsIdempotentElem e) (Qe : BigradedData A (Localization.Away e))
  (hR : IsRestriction Q e Qe)

noncomputable abbrev monoidAlgebraRestrict : AddMonoidAlgebra K (ℕ × ℕ) →ₐ[A] AddMonoidAlgebra (Localization.Away e) (ℕ × ℕ) :=
  AddMonoidAlgebra.mapAlgHom (ℕ × ℕ) (IsScalarTower.toAlgHom A K (Localization.Away e))

lemma monoidAlgebraRestrict_monomial (ν : ℕ × ℕ) (x : K) : monoidAlgebraRestrict (A := A) e (bigradedMonomial ν x) = bigradedMonomial ν (algebraMap K (Localization.Away e) x) := by
  simp [monoidAlgebraRestrict, bigradedMonomial, AddMonoidAlgebra.mapAlgHom_single]

include hR in
lemma map_bigradedAlgebra_restrict : Q.bigradedAlgebra.map (monoidAlgebraRestrict (A := A) e) = Qe.bigradedAlgebra := by
  rw [BigradedData.bigradedAlgebra, BigradedData.bigradedAlgebra, AlgHom.map_adjoin]
  congr 1
  ext f
  constructor
  · rintro ⟨g, ⟨ν, x, hx, rfl⟩, rfl⟩
    refine ⟨ν, algebraMap K (Localization.Away e) x, ?_, monoidAlgebraRestrict_monomial e ν x⟩
    have := hR.2 ν
    have hmem : algebraMap K (Localization.Away e) x ∈ (↑(Qe.piece ν) : Set (Localization.Away e)) := by
      rw [this]; exact ⟨x, hx, rfl⟩
    exact hmem
  · rintro ⟨ν, y, hy, rfl⟩
    have hmem : y ∈ (↑(Qe.piece ν) : Set (Localization.Away e)) := hy
    rw [hR.2 ν] at hmem
    obtain ⟨x, hx, rfl⟩ := hmem
    exact ⟨bigradedMonomial ν x, ⟨ν, x, hx, rfl⟩, monoidAlgebraRestrict_monomial e ν x⟩

noncomputable def restrictAlgebra : Q.bigradedAlgebra →ₐ[A] Qe.bigradedAlgebra :=
  ((monoidAlgebraRestrict (A := A) e).comp Q.bigradedAlgebra.val).codRestrict Qe.bigradedAlgebra (fun z => by
    rw [← map_bigradedAlgebra_restrict Q e Qe hR]; exact Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩)

lemma coe_restrictAlgebra (z : Q.bigradedAlgebra) : ((restrictAlgebra Q e Qe hR z : Qe.bigradedAlgebra) : AddMonoidAlgebra (Localization.Away e) (ℕ × ℕ)) =
    monoidAlgebraRestrict (A := A) e (z : AddMonoidAlgebra K (ℕ × ℕ)) := rfl

lemma restrictAlgebra_generator {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) {y : Localization.Away e} (hy : y ∈ Qe.piece ν)
    (hxy : algebraMap K _ x = y) : restrictAlgebra Q e Qe hR (Q.generator hx) = Qe.generator hy := by
  apply Subtype.ext
  rw [coe_restrictAlgebra]
  simp only [BigradedData.generator]
  rw [monoidAlgebraRestrict_monomial, hxy]

lemma restrictAlgebra_surjective : Function.Surjective (restrictAlgebra Q e Qe hR) := by
  rintro ⟨w, hw⟩
  rw [← map_bigradedAlgebra_restrict Q e Qe hR] at hw
  obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hw
  exact ⟨⟨z, hz⟩, Subtype.ext rfl⟩

include he in
lemma mul_generator_eq_zero_of_restrictAlgebra_eq_zero {ν : ℕ × ℕ} {y : K} (hy : y ∈ Q.piece ν) (hye : y * e = y) (z : Q.bigradedAlgebra)
    (hz : restrictAlgebra Q e Qe hR z = 0) : z * Q.generator hy = 0 := by
  have hz' : monoidAlgebraRestrict (A := A) e (z : AddMonoidAlgebra K (ℕ × ℕ)) = 0 := by
    rw [← coe_restrictAlgebra Q e Qe hR z, hz]; rfl
  have hcoeff : ∀ μ, e * (z : AddMonoidAlgebra K (ℕ × ℕ)).coeff μ = 0 := by
    intro μ
    apply idempotent_mul_eq_zero_of_algebraMap_eq_zero e he
    have := congrArg (fun f : AddMonoidAlgebra (Localization.Away e) (ℕ × ℕ) => f.coeff μ) hz'
    simpa [monoidAlgebraRestrict] using this
  have h1 : (z : AddMonoidAlgebra K (ℕ × ℕ)) * AddMonoidAlgebra.single 0 e = 0 := by
    ext μ
    rw [AddMonoidAlgebra.coeff_mul_single_zero, mul_comm]
    simpa using hcoeff μ
  have h2 : (AddMonoidAlgebra.single ν y : AddMonoidAlgebra K (ℕ × ℕ)) =
      AddMonoidAlgebra.single 0 e * AddMonoidAlgebra.single ν y := by
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_comm e y, hye]
  apply Subtype.ext
  show (z : AddMonoidAlgebra K (ℕ × ℕ)) * bigradedMonomial ν y = 0
  rw [bigradedMonomial, h2, ← mul_assoc, h1, zero_mul]

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
  (Q : BigradedData A K) (e : K) (he : IsIdempotentElem e) (Qe : BigradedData A (Localization.Away e))
  (hR : IsRestriction Q e Qe)
  {n n' : ℕ} {y₁ y₂ : K} (h₁ : y₁ ∈ Q.piece (n + 1, 0)) (h₂ : y₂ ∈ Q.piece (0, n' + 1))
  {m₁ m₂ : Localization.Away e} (g₁ : m₁ ∈ Qe.piece (n + 1, 0)) (g₂ : m₂ ∈ Qe.piece (0, n' + 1))
  (hm₁ : algebraMap K _ y₁ = m₁) (hm₂ : algebraMap K _ y₂ = m₂)

include hm₁ hm₂ in
lemma restrictAlgebra_generator_mul : restrictAlgebra Q e Qe hR (Q.generator h₁ * Q.generator h₂) = Qe.generator g₁ * Qe.generator g₂ := by
  rw [map_mul, restrictAlgebra_generator Q e Qe hR h₁ g₁ hm₁, restrictAlgebra_generator Q e Qe hR h₂ g₂ hm₂]

include hm₁ hm₂ in
noncomputable def chartRestriction : Q.Chart h₁ h₂ →+* Qe.Chart g₁ g₂ :=
  IsLocalization.map (M := Submonoid.powers (Q.generator h₁ * Q.generator h₂))
    (T := Submonoid.powers (Qe.generator g₁ * Qe.generator g₂)) (Qe.Chart g₁ g₂)
    ((restrictAlgebra Q e Qe hR : Q.bigradedAlgebra →ₐ[A] Qe.bigradedAlgebra) : Q.bigradedAlgebra →+* Qe.bigradedAlgebra)
    (Submonoid.powers_le.2 (by
      show (restrictAlgebra Q e Qe hR) (Q.generator h₁ * Q.generator h₂) ∈ Submonoid.powers (Qe.generator g₁ * Qe.generator g₂)
      rw [restrictAlgebra_generator_mul Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂]
      exact Submonoid.mem_powers _))

include hm₁ hm₂ in
lemma chartRestriction_algebraMap (z : Q.bigradedAlgebra) : chartRestriction Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ (algebraMap Q.bigradedAlgebra _ z) =
    algebraMap Qe.bigradedAlgebra _ (restrictAlgebra Q e Qe hR z) := by
  exact IsLocalization.map_eq _ _

include he hm₁ hm₂ in
lemma chartRestriction_bijective (hy : y₁ * e = y₁) : Function.Bijective (chartRestriction Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂) := by
  constructor
  · rw [RingHom.injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨w, ⟨_, N, rfl⟩⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) x
    rw [chartRestriction, IsLocalization.map_mk', IsLocalization.mk'_eq_zero_iff] at hx
    obtain ⟨⟨_, M, rfl⟩, hm0⟩ := hx
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨(Q.generator h₁ * Q.generator h₂) ^ (M + 1), M + 1, rfl⟩, ?_⟩
    have hz : restrictAlgebra Q e Qe hR ((Q.generator h₁ * Q.generator h₂) ^ M * w) = 0 := by
      rw [map_mul, map_pow, restrictAlgebra_generator_mul Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂]
      exact hm0
    have h0 := mul_generator_eq_zero_of_restrictAlgebra_eq_zero Q e he Qe hR h₁ hy _ hz
    dsimp only
    calc (Q.generator h₁ * Q.generator h₂) ^ (M + 1) * w
        = ((Q.generator h₁ * Q.generator h₂) ^ M * w * Q.generator h₁) * Q.generator h₂ := by ring
      _ = 0 := by rw [h0, zero_mul]
  · intro x
    obtain ⟨⟨w, ⟨_, N, rfl⟩⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (Qe.generator g₁ * Qe.generator g₂)) x
    obtain ⟨w', rfl⟩ := restrictAlgebra_surjective Q e Qe hR w
    refine ⟨IsLocalization.mk' (Q.Chart h₁ h₂) w'
      ⟨(Q.generator h₁ * Q.generator h₂) ^ N, Submonoid.pow_mem _ (Submonoid.mem_powers _) N⟩, ?_⟩
    rw [chartRestriction, IsLocalization.map_mk']
    congr 1
    apply Subtype.ext
    dsimp only
    rw [map_pow]
    exact congrArg (· ^ N) (restrictAlgebra_generator_mul Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂)

include hm₁ hm₂ in
lemma chartRestriction_parameter : chartRestriction Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ (Q.chartParameter h₁ h₂) = Qe.chartParameter g₁ g₂ := by
  have hu : IsUnit (algebraMap Qe.bigradedAlgebra (Qe.Chart g₁ g₂) (Qe.generator g₁ * Qe.generator g₂)) :=
    IsLocalization.Away.algebraMap_isUnit _
  apply hu.mul_left_injective
  dsimp only
  have e1 := congrArg (chartRestriction Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂) (SmoothCharts.chartCoordinate_mul_eq h₁ h₂)
  rw [map_mul, chartRestriction_algebraMap, chartRestriction_algebraMap,
    restrictAlgebra_generator_mul Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂,
    map_mul (restrictAlgebra Q e Qe hR) (Q.generator (Q.piece_step 0 n' h₂)) (Q.generator h₁),
    restrictAlgebra_generator Q e Qe hR (Q.piece_step 0 n' h₂) (Qe.piece_step 0 n' g₂) hm₂,
    restrictAlgebra_generator Q e Qe hR h₁ g₁ hm₁] at e1
  rw [e1, SmoothCharts.chartCoordinate_mul_eq g₁ g₂]

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
  (Q : BigradedData A K) (e : K) (he : IsIdempotentElem e) (Qe : BigradedData A (Localization.Away e))
  (hR : IsRestriction Q e Qe)
  {n n' : ℕ} {y₁ y₂ : K} (h₁ : y₁ ∈ Q.piece (n + 1, 0)) (h₂ : y₂ ∈ Q.piece (0, n' + 1))
  {m₁ m₂ : Localization.Away e} (g₁ : m₁ ∈ Qe.piece (n + 1, 0)) (g₂ : m₂ ∈ Qe.piece (0, n' + 1))
  (hm₁ : algebraMap K _ y₁ = m₁) (hm₂ : algebraMap K _ y₂ = m₂) (hy : y₁ * e = y₁)

noncomputable def chartRestrictionEquiv : Q.Chart h₁ h₂ ≃+* Qe.Chart g₁ g₂ :=
  RingEquiv.ofBijective (chartRestriction Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂) (chartRestriction_bijective Q e he Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ hy)

lemma chartRestrictionEquiv_apply (x : Q.Chart h₁ h₂) :
    chartRestrictionEquiv Q e he Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ hy x = chartRestriction Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ x := rfl

lemma map_powers_chartRestrictionEquiv : (Submonoid.powers (Q.chartParameter h₁ h₂)).map (chartRestrictionEquiv Q e he Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ hy).toMonoidHom =
    Submonoid.powers (Qe.chartParameter g₁ g₂) := by
  rw [Submonoid.map_powers]
  congr 1
  exact chartRestriction_parameter Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂

noncomputable def chartLocalizationEquiv : Localization.Away (Q.chartParameter h₁ h₂) ≃+* Localization.Away (Qe.chartParameter g₁ g₂) :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (Q.chartParameter h₁ h₂))
    (T := Submonoid.powers (Qe.chartParameter g₁ g₂)) (Localization.Away (Q.chartParameter h₁ h₂))
    (Localization.Away (Qe.chartParameter g₁ g₂)) (chartRestrictionEquiv Q e he Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ hy)
    (map_powers_chartRestrictionEquiv Q e he Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ hy)

lemma chartLocalizationEquiv_algebraMap (x : Q.Chart h₁ h₂) : chartLocalizationEquiv Q e he Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ hy (algebraMap _ _ x) =
    algebraMap _ (Localization.Away (Qe.chartParameter g₁ g₂)) (chartRestriction Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ x) := by
  exact IsLocalization.ringEquivOfRingEquiv_eq _ x

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
  (Q : BigradedData A K) (e : K) (he : IsIdempotentElem e) (Qe : BigradedData A (Localization.Away e))
  (hR : IsRestriction Q e Qe)
  {n n' : ℕ} {y₁ y₂ : K} (h₁ : y₁ ∈ Q.piece (n + 1, 0)) (h₂ : y₂ ∈ Q.piece (0, n' + 1))
  {m₁ m₂ : Localization.Away e} (g₁ : m₁ ∈ Qe.piece (n + 1, 0)) (g₂ : m₂ ∈ Qe.piece (0, n' + 1))
  (hm₁ : algebraMap K _ y₁ = m₁) (hm₂ : algebraMap K _ y₂ = m₂)

lemma chartRestriction_algebraMap_base (a : A) : chartRestriction Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ (algebraMap A _ a) = algebraMap A _ a := by
  rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂),
    chartRestriction_algebraMap, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

include he hR hm₁ hm₂ in
lemma chartSmoothOfDimension_restrict_iff (hy : y₁ * e = y₁) (k : Type u) [Field k] [Algebra k A] (D : ℕ) :
    ChartSmoothOfDimension k Q h₁ h₂ D ↔ ChartSmoothOfDimension k Qe g₁ g₂ D := by
  letI iA : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI iB : Algebra k (Qe.Chart g₁ g₂) := ((algebraMap A (Qe.Chart g₁ g₂)).comp (algebraMap k A)).toAlgebra
  letI pA := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  letI pB := polynomialAlgebraOf (k := k) (Qe.chartParameter g₁ g₂)
  have hc : ∀ c : Q.Chart h₁ h₂, ∀ p : k[X], chartRestriction Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ (Polynomial.aeval c p) =
      Polynomial.aeval (chartRestriction Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ c) p := by
    intro c p
    simp only [Polynomial.aeval_def]
    rw [Polynomial.hom_eval₂]
    congr 1
    ext c'
    show chartRestriction Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ (algebraMap A _ (algebraMap k A c')) = algebraMap A _ (algebraMap k A c')
    exact chartRestriction_algebraMap_base Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ _
  let θ : Localization.Away (Q.chartParameter h₁ h₂) ≃ₐ[k[X]] Localization.Away (Qe.chartParameter g₁ g₂) :=
    AlgEquiv.ofRingEquiv (f := chartLocalizationEquiv Q e he Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ hy) (by
      intro p
      rw [IsScalarTower.algebraMap_apply k[X] (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)) p,
        IsScalarTower.algebraMap_apply k[X] (Qe.Chart g₁ g₂) (Localization.Away (Qe.chartParameter g₁ g₂)) p,
        chartLocalizationEquiv_algebraMap]
      congr 1
      show chartRestriction Q e Qe hR h₁ h₂ g₁ g₂ hm₁ hm₂ (Polynomial.aeval (Q.chartParameter h₁ h₂) p) =
        Polynomial.aeval (Qe.chartParameter g₁ g₂) p
      rw [hc, chartRestriction_parameter])
  constructor
  · intro h
    exact smooth_and_finrank_of_algEquiv θ D h.1 h.2
  · intro h
    exact smooth_and_finrank_of_algEquiv θ.symm D h.1 h.2

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

section

variable {k : Type u} [Field k] [PerfectField k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
  [Algebra k A] [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
lemma chartSmoothOfDimension_of_smooth (Q : BigradedData A K) {n₁ n₁' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n₁ + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n₁' + 1)) (n : ℕ)
    (hdim : ∀ (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A), GeneratorsNonvanish p hp m₁ m₂ →
      ringKrullDim (A ⧸ p) = n)
    (hS : letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
      Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂))) :
    ChartSmoothOfDimension k Q h₁ h₂ (n + 1) := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  unfold ChartSmoothOfDimension
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  refine ⟨hS, fun P => ?_⟩
  haveI hT : IsScalarTower k k[X] (Localization.Away (Q.chartParameter h₁ h₂)) :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      rw [IsScalarTower.algebraMap_apply k (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)),
        IsScalarTower.algebraMap_apply k[X] (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂))]
      congr 1
      change algebraMap k (Q.Chart h₁ h₂) c = Polynomial.aeval (Q.chartParameter h₁ h₂) (Polynomial.C c)
      rw [Polynomial.aeval_C])
  haveI : Algebra.Smooth k k[X] := {}
  haveI : Algebra.Smooth k (Localization.Away (Q.chartParameter h₁ h₂)) :=
    Algebra.Smooth.comp k k[X] (Localization.Away (Q.chartParameter h₁ h₂))
  haveI : IsReduced (Q.Chart h₁ h₂) := isReduced_chart Q h₁ h₂
  haveI : Module.FinitePresentation (Localization.Away (Q.chartParameter h₁ h₂))
      Ω[Localization.Away (Q.chartParameter h₁ h₂)⁄k[X]] := Module.finitePresentation_of_projective _ _
  rw [finrank_fibre_eq_rankAtStalk]
  obtain ⟨q, hq, hqP⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := P.asIdeal) bot_le
  haveI hqprime : q.IsPrime := hq.1.1
  have hloc : rankAtStalk Ω[Localization.Away (Q.chartParameter h₁ h₂)⁄k[X]] P =
      rankAtStalk Ω[Localization.Away (Q.chartParameter h₁ h₂)⁄k[X]] ⟨q, hqprime⟩ := by
    have hc := Module.isLocallyConstant_rankAtStalk (R := Localization.Away (Q.chartParameter h₁ h₂))
      (M := Ω[Localization.Away (Q.chartParameter h₁ h₂)⁄k[X]])
    have hopen := hc.isOpen_fiber (rankAtStalk Ω[Localization.Away (Q.chartParameter h₁ h₂)⁄k[X]] P)
    have hsp : (⟨q, hqprime⟩ : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂))) ⤳ P :=
      (PrimeSpectrum.le_iff_specializes _ _).1 hqP
    exact (hsp.mem_open hopen rfl).symm
  rw [hloc]
  have hadd := rankAtStalk_kaehler_eq_add_one (k := k) (B := Localization.Away (Q.chartParameter h₁ h₂)) ⟨q, hqprime⟩
  have hmin := rankAtStalk_kaehler_minimalPrime (k := k) (B := Localization.Away (Q.chartParameter h₁ h₂)) q hq
  obtain ⟨p, hpP, hp, hr, hker⟩ := exists_ker_toGenericFibre_eq Q h₁ h₂ q hq
  have hkB : ∀ c : k, algebraMap k (Localization.Away (Q.chartParameter h₁ h₂)) c =
      algebraMap A (Localization.Away (Q.chartParameter h₁ h₂)) (algebraMap k A c) := fun c => by
    rw [IsScalarTower.algebraMap_apply k (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)),
      IsScalarTower.algebraMap_apply A (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂))]
    rfl
  let φ : Localization.Away (Q.chartParameter h₁ h₂) →ₐ[k] TwoVariableField p :=
    { toGenericFibre Q h₁ h₂ p hp hr with
      commutes' := fun c => by
        change toGenericFibre Q h₁ h₂ p hp hr _ = _
        rw [hkB, toGenericFibre_algebraMap_base, ← algebraMap_C_twoVariable,
          IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) (QuotientField p)) (TwoVariableField p),
          MvPolynomial.algebraMap_apply, IsScalarTower.algebraMap_apply k (A ⧸ p) (QuotientField p)]
        rfl }
  have hkerφ : RingHom.ker φ = q := hker
  subst hkerφ
  have htr := trdeg_localization_atPrime_eq (k := k) φ hq
    (fun S _ _ hS => isAlgebraic_twoVariableField Q h₁ h₂ p hp hr S hS)
  have htw := trdeg_twoVariableField (p := p) k n (hdim p hp hr)
  rw [htr, htw] at hmin
  have h2 : rankAtStalk Ω[Localization.Away (Q.chartParameter h₁ h₂)⁄k] ⟨RingHom.ker φ, hqprime⟩ = n + 2 := by
    exact_mod_cast hmin
  omega

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]
  [IsReduced A] [IsNoetherianRing A]

omit [IsLocalization (nonZeroDivisors A) K] [IsNoetherianRing A] in
lemma mem_nonZeroDivisors_of_not_mem_minimalPrimes (t : A) (ht : ∀ p ∈ minimalPrimes A, t ∉ p) : t ∈ nonZeroDivisors A := by
  have key : ∀ x : A, x * t = 0 → x = 0 := by
    intro x hx
    have hmem : x ∈ (⊥ : Ideal A).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      refine Submodule.mem_sInf.2 fun p hp => ?_
      have hpr : Ideal.IsPrime p := hp.1.1
      have h0 : x * t ∈ p := by rw [hx]; exact p.zero_mem
      exact (hpr.mem_or_mem h0).resolve_right (ht p hp)
    obtain ⟨k, hk⟩ := hmem
    exact IsReduced.eq_zero x ⟨k, by simpa using hk⟩
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

omit [IsLocalization (nonZeroDivisors A) K] [IsReduced A] in
lemma exists_separating_element (p : Ideal A) (hp : p ∈ minimalPrimes A) :
    ∃ a : A, a ∉ p ∧ ∀ q ∈ minimalPrimes A, q ≠ p → a ∈ q := by
  classical
  have hfin := minimalPrimes.finite_of_isNoetherianRing A
  have hpP : p.IsPrime := hp.1.1
  by_contra hcon
  push Not at hcon
  have hle : (hfin.toFinset.erase p).inf id ≤ p := by
    intro a ha
    by_contra hap
    obtain ⟨q, hq, hqp, haq⟩ := hcon a hap
    have : a ∈ q := by
      have := (Finset.inf_le (f := id) (Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩) : _ ≤ q) ha
      exact this
    exact haq this
  obtain ⟨q, hqs, hqle⟩ := (Ideal.IsPrime.inf_le' hpP).1 hle
  obtain ⟨hqp, hqm⟩ := Finset.mem_erase.1 hqs
  have hq : q ∈ minimalPrimes A := hfin.mem_toFinset.1 hqm
  exact hqp (le_antisymm hqle (hp.2 hq.1 hqle))

omit [IsLocalization (nonZeroDivisors A) K] [IsReduced A] in
variable (A) in
noncomputable abbrev minimalPrimeSet : Finset (Ideal A) := (minimalPrimes.finite_of_isNoetherianRing A).toFinset

omit [IsLocalization (nonZeroDivisors A) K] [IsReduced A] in
lemma mem_minimalPrimeSet {p : Ideal A} : p ∈ minimalPrimeSet A ↔ p ∈ minimalPrimes A := by
  exact Set.Finite.mem_toFinset _

omit [IsLocalization (nonZeroDivisors A) K] [IsReduced A] in
noncomputable def separatingElement (p : Ideal A) : A := by
  classical exact if hp : p ∈ minimalPrimes A then Classical.choose (exists_separating_element p hp) else 0

omit [IsLocalization (nonZeroDivisors A) K] [IsReduced A] in
lemma separatingElement_spec {p : Ideal A} (hp : p ∈ minimalPrimes A) :
    separatingElement p ∉ p ∧ ∀ q ∈ minimalPrimes A, q ≠ p → separatingElement p ∈ q := by
  unfold separatingElement
  rw [dif_pos hp]
  exact Classical.choose_spec (exists_separating_element p hp)

omit [IsLocalization (nonZeroDivisors A) K] [IsReduced A] in
variable (A) in
noncomputable def separatingSum : A := ∑ p ∈ minimalPrimeSet A, separatingElement p

omit [IsLocalization (nonZeroDivisors A) K] [IsReduced A] in
lemma separatingSum_sub_mem {q : Ideal A} (hq : q ∈ minimalPrimes A) : separatingSum A - separatingElement q ∈ q := by
  classical
  unfold separatingSum
  rw [← Finset.add_sum_erase _ _ (mem_minimalPrimeSet.2 hq), add_sub_cancel_left]
  refine Ideal.sum_mem _ fun p hp => ?_
  obtain ⟨hpq, hpm⟩ := Finset.mem_erase.1 hp
  exact (separatingElement_spec (mem_minimalPrimeSet.1 hpm)).2 q hq (Ne.symm hpq)

omit [IsLocalization (nonZeroDivisors A) K] [IsReduced A] in
lemma separatingSum_not_mem {q : Ideal A} (hq : q ∈ minimalPrimes A) : separatingSum A ∉ q := by
  intro h
  have h2 := separatingSum_sub_mem hq
  have : separatingElement q ∈ q := by
    have := q.sub_mem h h2
    simpa using this
  exact (separatingElement_spec hq).1 this

omit [IsLocalization (nonZeroDivisors A) K] in
lemma separatingSum_mem_nonZeroDivisors : separatingSum A ∈ nonZeroDivisors A := by
  exact mem_nonZeroDivisors_of_not_mem_minimalPrimes _ fun p hp => separatingSum_not_mem hp

variable (K) in
noncomputable def componentIdempotent (p : Ideal A) : K := IsLocalization.mk' K (separatingElement p) (⟨separatingSum A, separatingSum_mem_nonZeroDivisors⟩ : nonZeroDivisors A)

lemma toQuotientField_ne_zero_iff (q : Ideal A) [q.IsPrime] (hq : q ∈ minimalPrimes A) (a : A) :
    toQuotientField (K := K) q hq (algebraMap A K a) ≠ 0 ↔ a ∉ q := by
  rw [toQuotientField_algebraMap, Ne, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

lemma toQuotientField_componentIdempotent (q : Ideal A) [q.IsPrime] (hq : q ∈ minimalPrimes A) {p : Ideal A} (hp : p ∈ minimalPrimes A) :
    toQuotientField q hq (componentIdempotent K p) = if p = q then 1 else 0 := by
  have hspec : toQuotientField (K := K) q hq (componentIdempotent K p) *
      toQuotientField (K := K) q hq (algebraMap A K (separatingSum A)) =
      toQuotientField (K := K) q hq (algebraMap A K (separatingElement p)) := by
    rw [← map_mul]
    unfold componentIdempotent
    rw [IsLocalization.mk'_spec]
  have hs : toQuotientField (K := K) q hq (algebraMap A K (separatingSum A)) ≠ 0 :=
    (toQuotientField_ne_zero_iff q hq _).2 (separatingSum_not_mem hq)
  split_ifs with hpq
  · subst hpq
    have heq : toQuotientField (K := K) p hq (algebraMap A K (separatingElement p)) =
        toQuotientField (K := K) p hq (algebraMap A K (separatingSum A)) := by
      rw [toQuotientField_algebraMap, toQuotientField_algebraMap, Ideal.Quotient.eq.2]
      have := separatingSum_sub_mem (A := A) hp
      rw [← neg_mem_iff, neg_sub] at this
      exact this
    rw [heq] at hspec
    exact mul_right_cancel₀ hs (hspec.trans (one_mul _).symm)
  · have hmem := (separatingElement_spec hp).2 q hq (Ne.symm hpq)
    rw [toQuotientField_algebraMap (K := K) q hq (separatingElement p), Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero] at hspec
    exact (mul_eq_zero.1 hspec).resolve_right hs

omit [IsNoetherianRing A] in
lemma ext_of_toQuotientField (x y : K) (h : ∀ (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A), toQuotientField p hp x = toQuotientField p hp y) :
    x = y := by
  rw [← sub_eq_zero]
  refine eq_zero_of_toQuotientField_eq_zero (A := A) (x - y) (fun p _ hp => ?_)
  rw [map_sub, h p hp, sub_self]

variable (A) in
noncomputable def componentDimension (p : Ideal A) : ℕ := by
  classical exact if h : ∃ s : ℕ, ringKrullDim (A ⧸ p) = s then Classical.choose h else 0

omit [IsLocalization (nonZeroDivisors A) K] [IsReduced A] [IsNoetherianRing A] in
lemma componentDimension_spec (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (p : Ideal A) [p.IsPrime] :
    ringKrullDim (A ⧸ p) = componentDimension A p := by
  have h : ∃ s : ℕ, ringKrullDim (A ⧸ p) = s := by
    obtain ⟨s, hs, -⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k (A ⧸ p)
    exact ⟨s, hs⟩
  unfold componentDimension
  rw [dif_pos h]
  exact Classical.choose_spec h

variable (K) in
noncomputable def dimensionIdempotent (D : ℕ) : K := ∑ p ∈ (minimalPrimeSet A).filter (fun p => componentDimension A p + 1 = D), componentIdempotent K p

lemma toQuotientField_dimensionIdempotent (q : Ideal A) [q.IsPrime] (hq : q ∈ minimalPrimes A) (D : ℕ) :
    toQuotientField q hq (dimensionIdempotent (A := A) K D) = if componentDimension A q + 1 = D then 1 else 0 := by
  classical
  unfold dimensionIdempotent
  rw [map_sum]
  rw [Finset.sum_congr rfl (g := fun p => if p = q then (1 : QuotientField q) else 0) (fun p hp' => by
    have hp'' : p ∈ minimalPrimes A := mem_minimalPrimeSet.1 (Finset.mem_filter.1 hp').1
    haveI : p.IsPrime := hp''.1.1
    convert toQuotientField_componentIdempotent (K := K) q hq hp'')]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, mem_minimalPrimeSet, hq, true_and]

lemma dimensionIdempotent_isIdempotentElem (D : ℕ) : IsIdempotentElem (dimensionIdempotent (A := A) K D) := by
  unfold IsIdempotentElem
  refine ext_of_toQuotientField (A := A) _ _ (fun q _ hq => ?_)
  rw [map_mul, toQuotientField_dimensionIdempotent q hq]
  split_ifs <;> simp

lemma dimensionIdempotent_mul_of_ne {D D' : ℕ} (hne : D ≠ D') : dimensionIdempotent (A := A) K D * dimensionIdempotent (A := A) K D' = 0 := by
  refine ext_of_toQuotientField (A := A) _ _ (fun q _ hq => ?_)
  rw [map_mul, map_zero, toQuotientField_dimensionIdempotent q hq, toQuotientField_dimensionIdempotent q hq]
  split_ifs with h1 h2 <;> simp_all

variable (A) in
noncomputable def dimensionSet : Finset ℕ := (minimalPrimeSet A).image (fun p => componentDimension A p + 1)

lemma sum_dimensionIdempotent : ∑ D ∈ dimensionSet A, dimensionIdempotent (A := A) K D = 1 := by
  classical
  refine ext_of_toQuotientField (A := A) _ _ (fun q _ hq => ?_)
  rw [map_sum, map_one]
  simp only [toQuotientField_dimensionIdempotent q hq]
  rw [Finset.sum_ite_eq]
  rw [if_pos]
  exact Finset.mem_image.2 ⟨q, mem_minimalPrimeSet.2 hq, rfl⟩

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma isIntegralOverIdeal_top_of_isIdempotentElem (x : K) (hx : IsIdempotentElem x) : IsIntegralOverIdeal (⊤ : Ideal A) x := by
  unfold IsIntegralOverIdeal
  refine ⟨1, fun i => if i = 1 then -1 else 0, fun i => by rw [Ideal.top_pow]; exact Submodule.mem_top, ?_⟩
  have hx' : x * x = x := hx
  simp [Finset.sum_range_succ, pow_two, hx']

lemma isIntegralOverIdeal_algebraMap_of_mem (I : Ideal A) (c : A) (hc : c ∈ I) : IsIntegralOverIdeal I (algebraMap A K c) := by
  unfold IsIntegralOverIdeal
  refine ⟨0, fun i => if i = 1 then -c else 0, fun i => ?_, ?_⟩
  · by_cases hi : i = 1
    · subst hi; simpa using I.neg_mem hc
    · simp [hi]
  · simp

lemma mem_piece_zero_of_isIdempotentElem {𝔠 IS : Ideal A} (Q : BigradedData A K) (hQ : IsReesData Q 𝔠 IS) (x : K) (hx : IsIdempotentElem x) :
    x ∈ Q.piece 0 := by
  unfold IsReesData at hQ
  have h := hQ.2 0
  have hx' : x ∈ (Q.piece 0 : Set K) := by
    rw [h]
    show IsIntegralOverIdeal _ x
    simpa using isIntegralOverIdeal_top_of_isIdempotentElem (A := A) x hx
  exact hx'

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

private lemma gj_mem_restrict {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    {Q : BigradedData A K} {e : K} {Qe : BigradedData A (Localization.Away e)} (hR : IsRestriction Q e Qe)
    {ν : ℕ × ℕ} {y : K} (hy : y ∈ Q.piece ν) : algebraMap K (Localization.Away e) y ∈ Qe.piece ν := by
  have h := hR.2 ν
  rw [← SetLike.mem_coe, h]
  exact ⟨y, hy, rfl⟩

private lemma gj_exists_of_mem_restrict {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    {Q : BigradedData A K} {e : K} {Qe : BigradedData A (Localization.Away e)} (hR : IsRestriction Q e Qe)
    {ν : ℕ × ℕ} {m : Localization.Away e} (hm : m ∈ Qe.piece ν) : ∃ y ∈ Q.piece ν, algebraMap K _ y = m := by
  have h := hR.2 ν
  rw [← SetLike.mem_coe, h] at hm
  exact hm

theorem relativeDimensionDecomposition_of_smooth (hsm : ReesSmoothAwayFromParameter.{u}) : RelativeDimensionDecomposition.{u} := by
  intro k _ _ A K _ _ _ _ _ _ _ 𝔞 IS a b ha hb hN Q hQ
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine ⟨dimensionSet A, fun D => dimensionIdempotent (A := A) K D, ?_, ?_, ?_, ?_⟩
  · intro D _
    exact ⟨mem_piece_zero_of_isIdempotentElem Q hQ _ (dimensionIdempotent_isIdempotentElem D),
      dimensionIdempotent_isIdempotentElem D⟩
  · intro D _ D' _ hne
    exact dimensionIdempotent_mul_of_ne hne
  · exact sum_dimensionIdempotent
  · intro D hD Qe hR
    set e := dimensionIdempotent (A := A) K D with he_def
    have he : IsIdempotentElem e := dimensionIdempotent_isIdempotentElem D
    have he0 : e ∈ Q.piece 0 := mem_piece_zero_of_isIdempotentElem Q hQ _ he
    obtain ⟨p₀, _, hp₀⟩ := Finset.mem_image.1 hD
    have hD1 : 1 ≤ D := by omega
    rw [hasRelativeDimension_iff_chart]
    intro n₁ n₁' m₁ m₂ g₁ g₂
    obtain ⟨y₁', hy₁', rfl⟩ := gj_exists_of_mem_restrict hR g₁
    obtain ⟨y₂, h₂, rfl⟩ := gj_exists_of_mem_restrict hR g₂
    have h₁ : y₁' * e ∈ Q.piece (n₁ + 1, 0) := by
      have := Q.mul_mem_piece _ _ _ _ hy₁' he0
      rwa [add_zero] at this
    have hm₁ : algebraMap K (Localization.Away e) (y₁' * e) = algebraMap K _ y₁' := by
      rw [map_mul, algebraMap_away_idempotent_self e he, mul_one]
    have hy : y₁' * e * e = y₁' * e := by rw [mul_assoc, he.eq]
    rw [← (chartSmoothOfDimension_restrict_iff Q e he Qe hR h₁ h₂ g₁ g₂ hm₁ rfl hy k D)]
    · have hS := hsm k A K 𝔞 IS a b ha hb hN Q hQ n₁ n₁' (y₁' * e) y₂ h₁ h₂
      have key := chartSmoothOfDimension_of_smooth (k := k) Q h₁ h₂ (D - 1) (by
        intro p _ hp hr
        have hpe : toQuotientField p hp e ≠ 0 := by
          intro h0
          apply hr.1
          rw [map_mul, h0, mul_zero]
        rw [he_def, toQuotientField_dimensionIdempotent p hp D] at hpe
        split_ifs at hpe with hc
        · rw [componentDimension_spec k p]
          congr 1
          omega
        · exact absurd rfl hpe) (by
        letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
        letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
        convert hS using 1
        apply Algebra.algebra_ext
        refine fun r => RingHom.congr_fun (Polynomial.ringHom_ext (fun c => ?_) ?_) r
        · rw [IsScalarTower.algebraMap_apply k[X] (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂))]
          simp only [polynomialAlgebraOf, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
          first
            | rfl
            | exact (IsScalarTower.algebraMap_apply k (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)) c).symm
        · rw [IsScalarTower.algebraMap_apply k[X] (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂))]
          simp only [polynomialAlgebraOf, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X])
      rwa [Nat.sub_add_cancel hD1] at key

private lemma gj_chart_of_restrict (k : Type u) [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [Algebra k A] (Q : BigradedData A K) (e : K) (he : IsIdempotentElem e) (D : ℕ)
    (hD : ∀ Qe : BigradedData A (Localization.Away e), IsRestriction Q e Qe → HasRelativeDimension k Qe D)
    {n n' : ℕ} {y₁ y₂ : K} (h₁ : y₁ ∈ Q.piece (n + 1, 0)) (h₂ : y₂ ∈ Q.piece (0, n' + 1)) (hy : y₁ * e = y₁) :
    ChartSmoothOfDimension k Q h₁ h₂ D := by
  have hR := restrictToIdempotent_isRestriction Q e
  have h := (hasRelativeDimension_iff_chart k _ D).1 (hD _ hR) n n' _ _ (gj_mem_restrict hR h₁)
    (gj_mem_restrict hR h₂)
  exact (chartSmoothOfDimension_restrict_iff Q e he _ hR h₁ h₂ _ _ rfl rfl hy k D).2 h

theorem relativeDimensionUnique : RelativeDimensionUnique.{u} := by
  intro k _ _ A K _ _ _ _ _ _ _ 𝔞 IS a b ha hb _ ⟨f₀, hf₀, hf₀n⟩ ⟨g₀, hg₀, hg₀n⟩ Q hQ s e he1 he2 he3 he4 D f hf0 hf
    hfne hfD
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have mem : ∀ (ν : ℕ × ℕ) (x : K), IsIntegralOverIdeal ((𝔞 ^ a * IS ^ b) ^ (ν.1 + ν.2) * IS ^ ν.2) x →
      x ∈ Q.piece ν := by
    intro ν x hx
    have h := hQ.2 ν
    rw [← SetLike.mem_coe, h]
    exact hx
  have hc : f₀ ^ a * g₀ ^ b ∈ 𝔞 ^ a * IS ^ b := Ideal.mul_mem_mul (Ideal.pow_mem_pow hf₀ a) (Ideal.pow_mem_pow hg₀ b)
  have hcn : f₀ ^ a * g₀ ^ b ∈ nonZeroDivisors A := mul_mem (pow_mem hf₀n a) (pow_mem hg₀n b)
  have hcgn : f₀ ^ a * g₀ ^ b * g₀ ∈ nonZeroDivisors A := mul_mem hcn hg₀n
  have hc1 : algebraMap A K (f₀ ^ a * g₀ ^ b) ∈ Q.piece (0 + 1, 0) :=
    mem _ _ (isIntegralOverIdeal_algebraMap_of_mem _ _ (by simpa using hc))
  have h₂ : algebraMap A K (f₀ ^ a * g₀ ^ b * g₀) ∈ Q.piece (0, 0 + 1) :=
    mem _ _ (isIntegralOverIdeal_algebraMap_of_mem _ _ (by simpa using Ideal.mul_mem_mul hc hg₀))
  have key : ∀ D' ∈ s, f * e D' ≠ 0 → D = D' := by
    intro D' hD' hne
    have heD := (he1 D' hD').2
    have hu0 : f * e D' ∈ Q.piece 0 := by
      have := Q.mul_mem_piece _ _ _ _ hf0 (he1 D' hD').1
      rwa [add_zero] at this
    have h₁ : algebraMap A K (f₀ ^ a * g₀ ^ b) * (f * e D') ∈ Q.piece (0 + 1, 0) := by
      have := Q.mul_mem_piece _ _ _ _ hc1 hu0
      rwa [add_zero] at this
    have hyf : algebraMap A K (f₀ ^ a * g₀ ^ b) * (f * e D') * f = algebraMap A K (f₀ ^ a * g₀ ^ b) * (f * e D') := by
      rw [mul_assoc, mul_right_comm f, hf.eq]
    have hye : algebraMap A K (f₀ ^ a * g₀ ^ b) * (f * e D') * e D' =
        algebraMap A K (f₀ ^ a * g₀ ^ b) * (f * e D') := by
      rw [mul_assoc, mul_assoc f, heD.eq]
    have cs1 := gj_chart_of_restrict k Q f hf D hfD h₁ h₂ hyf
    have cs2 := gj_chart_of_restrict k Q (e D') heD D' (he4 D' hD') h₁ h₂ hye
    have hex : ¬ ∀ (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A), toQuotientField (K := K) p hp (f * e D') = 0 :=
      fun h => hne (eq_zero_of_toQuotientField_eq_zero _ h)
    push Not at hex
    obtain ⟨p, _, hp, hpu⟩ := hex
    have hnot : ∀ t ∈ nonZeroDivisors A, t ∉ p := fun t ht htp =>
      Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) htp ht
    have hr : GeneratorsNonvanish p hp (algebraMap A K (f₀ ^ a * g₀ ^ b) * (f * e D'))
        (algebraMap A K (f₀ ^ a * g₀ ^ b * g₀)) := by
      refine ⟨?_, ?_⟩
      · rw [map_mul]
        exact mul_ne_zero ((toQuotientField_ne_zero_iff p hp _).2 (hnot _ hcn)) hpu
      · exact (toQuotientField_ne_zero_iff p hp _).2 (hnot _ hcgn)
    haveI := (toGenericFibre Q h₁ h₂ p hp hr).domain_nontrivial
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (Localization.Away (Q.chartParameter h₁ h₂))
    exact (cs1.2 ⟨M, hM.isPrime⟩).symm.trans (cs2.2 ⟨M, hM.isPrime⟩)
  have hzero : ∀ D' ∈ s, D' ≠ D → f * e D' = 0 := fun D' hD' hne => by
    by_contra h
    exact hne (key D' hD' h).symm
  have hsum : f = ∑ D' ∈ s, f * e D' := by rw [← Finset.mul_sum, he3, mul_one]
  by_cases hDs : D ∈ s
  · refine ⟨?_, hDs⟩
    rw [Finset.sum_eq_single D (fun D' hD' hne => hzero D' hD' hne) (fun h => absurd hDs h)] at hsum
    exact hsum.symm
  · exfalso
    apply hfne
    rw [hsum]
    exact Finset.sum_eq_zero (fun D' hD' => hzero D' hD' (fun h => hDs (h ▸ hD')))

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

theorem relativeDimensionDecomposition_and_unique_of_smooth (hsm : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesSmoothAwayFromParameter.{u}) :
    Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimensionDecomposition.{u} ∧ Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimensionUnique.{u} := by
  exact ⟨DimensionDecomposition.relativeDimensionDecomposition_of_smooth hsm, DimensionDecomposition.relativeDimensionUnique⟩

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

theorem relativeDimensionDecomposition_and_unique : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimensionDecomposition.{u} ∧ Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimensionUnique.{u} := by
  exact relativeDimensionDecomposition_and_unique_of_smooth normalBirees_smooth_away_from_chartVariable

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
