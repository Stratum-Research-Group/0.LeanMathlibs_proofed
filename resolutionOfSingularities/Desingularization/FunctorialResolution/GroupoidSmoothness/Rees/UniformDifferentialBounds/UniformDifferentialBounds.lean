import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.ProofSteps.JetNeighborhoodsAndCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbeddingData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HomogeneousGenerators
import Desingularization.FunctorialResolution.FormalTubes.CotangentAnnihilator
import Desingularization.FunctorialResolution.FormalTubes.AdmissibleExponents.CotangentTorsion
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes ChartEmbedding

lemma cotangent_bound_of_data {k B : Type u} [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (t : B) (hT : F.parameter = t)
    (h3 : ℕ) (H : letI := polynomialAlgebraOf (k := k) t; ∀ x : Algebra.H1Cotangent k[X] B, t ^ h3 • x = 0) :
    AnnihilatesH1Cotangent F h3 := by
  subst hT
  exact H

lemma fitting_bound_of_data {k B : Type u} [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (t : B) (hT : F.parameter = t) (D : ℕ)
    (hD : F.relativeDimension = D) (h : ℕ) (H : letI := polynomialAlgebraOf (k := k) t; t ^ h ∈ fittingIdeal B (KaehlerDifferential k[X] B) D) :
    letI := polynomialAlgebraOf (k := k) F.parameter; F.parameter ^ h ∈ fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension := by
  subst hT hD
  exact H

lemma fittingIdeal_eq_top_of_generators_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (m : Fin n → M)
    (hm : Submodule.span R (Set.range m) = ⊤) {D : ℕ} (hD : n ≤ D) : fittingIdeal R M D = ⊤ := by
  haveI : IsEmpty (Fin (n - D)) := ⟨fun a => by have := a.2; omega⟩
  rw [Ideal.eq_top_iff_one]
  unfold fittingIdeal
  refine Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm
    (Ideal.subset_span ⟨fun _ _ => 0, ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩,
      fun a => isEmptyElim a, ?_⟩)))
  rw [Matrix.det_isEmpty]

lemma finrank_kaehler_fiber_of_formallyEtale {R C C' : Type u} [CommRing R] [CommRing C] [CommRing C'] [Algebra R C] [Algebra C C']
    [Algebra R C'] [IsScalarTower R C C'] [Algebra.FormallyEtale C C'] (p : PrimeSpectrum C') :
    Module.finrank p.asIdeal.ResidueField (TensorProduct C' p.asIdeal.ResidueField (KaehlerDifferential R C')) =
    Module.finrank (p.asIdeal.comap (algebraMap C C')).ResidueField
      (TensorProduct C (p.asIdeal.comap (algebraMap C C')).ResidueField (KaehlerDifferential R C)) := by
  set q := p.asIdeal.comap (algebraMap C C') with hq
  letI : Algebra q.ResidueField p.asIdeal.ResidueField :=
    (Ideal.ResidueField.map q p.asIdeal (algebraMap C C') rfl).toAlgebra
  haveI : IsScalarTower C q.ResidueField p.asIdeal.ResidueField := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [RingHom.algebraMap_toAlgebra, Ideal.ResidueField.map_algebraMap, ← IsScalarTower.algebraMap_apply]
  let e1 := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R C C').symm
  let e1' := LinearEquiv.baseChange C' p.asIdeal.ResidueField _ _ e1
  let e2 := TensorProduct.AlgebraTensorModule.cancelBaseChange C C' p.asIdeal.ResidueField
    p.asIdeal.ResidueField (KaehlerDifferential R C)
  let e3 := (TensorProduct.AlgebraTensorModule.cancelBaseChange C q.ResidueField p.asIdeal.ResidueField
    p.asIdeal.ResidueField (KaehlerDifferential R C)).symm
  rw [LinearEquiv.finrank_eq ((e1'.trans e2).trans e3), Module.finrank_baseChange]

def CotangentKilledByPower (k : Type u) [Field k] {B : Type u} [CommRing B] [Algebra k B] (T : B) (h3 : ℕ) : Prop :=
  letI := polynomialAlgebraOf (k := k) T
  ∀ x : Algebra.H1Cotangent k[X] B, T ^ h3 • x = 0

def FittingBound (k : Type u) [Field k] {B : Type u} [CommRing B] [Algebra k B] (T : B) (D hh : ℕ) : Prop :=
  ∃ f₀ : B, (letI := polynomialAlgebraOf (k := k) T; f₀ ∈ fittingIdeal B (KaehlerDifferential k[X] B) D) ∧
    ∀ g : B, (letI := polynomialAlgebraOf (k := k) (algebraMap B (Localization.Away g) T)
      ∀ P : PrimeSpectrum (Localization.Away (algebraMap B (Localization.Away g) T)),
        Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (algebraMap B (Localization.Away g) T))
          P.asIdeal.ResidueField
          (KaehlerDifferential k[X] (Localization.Away (algebraMap B (Localization.Away g) T)))) = D) →
      algebraMap B (Localization.Away g) T ^ hh = algebraMap B (Localization.Away g) (T * f₀)

lemma cotangentKilledByPower_mono {k B : Type u} [Field k] [CommRing B] [Algebra k B] {T : B} {h3 h3' : ℕ}
    (H : CotangentKilledByPower k T h3) (hle : h3 ≤ h3') : CotangentKilledByPower k T h3' := by
  intro x
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, mul_smul, smul_comm, H x, smul_zero]

lemma fittingBound_mono {k B : Type u} [Field k] [CommRing B] [Algebra k B] {T : B} {D hh hh' : ℕ}
    (H : FittingBound k T D hh) (hle : hh ≤ hh') : FittingBound k T D hh' := by
  obtain ⟨f₀, hf₀, hg⟩ := H
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨T ^ d * f₀, Ideal.mul_mem_left _ _ hf₀, ?_⟩
  intro g hP
  rw [pow_add, hg g hP]
  simp only [map_mul, map_pow]
  ring

private lemma h1Cotangent_finite_aux {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [hR : Algebra.FiniteType R S] : Module.Finite S (Algebra.H1Cotangent R S) := by
  haveI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hR
  have hs : Function.Surjective (MvPolynomial.aeval (R := R) (fun i => f (MvPolynomial.X i))) := by
    have : MvPolynomial.aeval (R := R) (fun i => f (MvPolynomial.X i)) = f :=
      MvPolynomial.algHom_ext (fun i => by simp)
    rw [this]; exact hf
  let P : Algebra.Generators R S (Fin n) := Algebra.Generators.ofSurjective _ hs
  haveI : IsNoetherianRing P.toExtension.Ring :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin n) R))
  haveI : Module.Finite S P.toExtension.Cotangent :=
    Algebra.Extension.Cotangent.finite (IsNoetherian.noetherian _)
  haveI : IsNoetherian S P.toExtension.Cotangent :=
    isNoetherian_of_isNoetherianRing_of_finite S _
  haveI : Module.Finite S P.toExtension.H1Cotangent :=
    Module.IsNoetherian.finite S (LinearMap.ker P.toExtension.cotangentComplex)
  exact Module.Finite.equiv P.equivH1Cotangent

private lemma h1Cotangent_away_subsingleton {k B : Type u} [Field k] [CommRing B] [Algebra k B] (T : B)
    (hsm : letI := polynomialAlgebraOf (k := k) T; Algebra.Smooth k[X] (Localization.Away T)) :
    letI := polynomialAlgebraOf (k := k) (algebraMap B (Localization.Away T) T)
    Subsingleton (Algebra.H1Cotangent k[X] (Localization.Away T)) := by
  letI i1 := polynomialAlgebraOf (k := k) T
  have e : (inferInstance : Algebra k[X] (Localization.Away T)) =
      polynomialAlgebraOf (k := k) (algebraMap B (Localization.Away T) T) := by
    apply Algebra.algebra_ext
    intro p
    show algebraMap B (Localization.Away T) (Polynomial.aeval T p) =
      Polynomial.aeval (algebraMap B (Localization.Away T) T) p
    rw [Polynomial.aeval_algebraMap_apply]
  haveI := hsm
  exact e ▸ (Algebra.FormallySmooth.subsingleton_h1Cotangent (R := k[X]) (A := Localization.Away T))

lemma exists_cotangent_bound {k B : Type u} [Field k] [CommRing B] [Algebra k B] (T : B)
    (hfg : letI := polynomialAlgebraOf (k := k) T; Algebra.FiniteType k[X] B)
    (hsm : letI := polynomialAlgebraOf (k := k) T; Algebra.Smooth k[X] (Localization.Away T)) : ∃ h3, CotangentKilledByPower k T h3 := by
  letI := polynomialAlgebraOf (k := k) T
  haveI := h1Cotangent_finite_aux (R := k[X]) (S := B)
  have hpt : ∀ y : Algebra.H1Cotangent k[X] B, ∃ r ∈ Submonoid.powers T, r • y = 0 := by
    intro y
    obtain ⟨n, hn⟩ := AdmissibleExponents.cotangentTorsionBound_away (k := k) (L := Localization.Away T) T T
      (algebraMap B (Localization.Away T) T) rfl 0 (by
        intro x
        haveI := h1Cotangent_away_subsingleton (k := k) T hsm
        exact Subsingleton.elim _ _) y
    exact ⟨T ^ n, ⟨n, rfl⟩, by simpa using hn⟩
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_forall T hpt
  exact ⟨n, hn⟩

private lemma exists_idempotent_rank_aux {L M : Type u} [CommRing L] [AddCommGroup M] [Module L M]
    [Module.FinitePresentation L M] [Module.Flat L M] (D : ℕ) :
    ∃ e : L, IsIdempotentElem e ∧ ∀ P : PrimeSpectrum L, (e ∉ P.asIdeal ↔ Module.rankAtStalk M P = D) := by
  have hc := (Module.isLocallyConstant_rankAtStalk (R := L) (M := M)).isClopen_fiber D
  obtain ⟨e, ⟨he, hs⟩, -⟩ := PrimeSpectrum.existsUnique_idempotent_basicOpen_eq_of_isClopen hc
  refine ⟨e, he, fun P => ?_⟩
  have h := Set.ext_iff.mp hs P
  simp only [Set.mem_setOf_eq, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at h
  exact h.symm

private lemma idempotent_mem_fitting_aux {L M : Type u} [CommRing L] [AddCommGroup M] [Module L M]
    [Module.Finite L M] [Module.Flat L M] (D : ℕ) (e : L) (he : IsIdempotentElem e)
    (hS : ∀ P : PrimeSpectrum L, e ∉ P.asIdeal → Module.rankAtStalk M P = D) :
    e ∈ fittingIdeal L M D := by
  apply Ideal.mem_of_localization_maximal
  intro P hP
  by_cases heP : e ∈ P
  · have h1 : (1 - e) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr (by
      simpa using P.add_mem heP h))
    have hu : IsUnit (algebraMap L (Localization.AtPrime P) (1 - e)) :=
      IsLocalization.map_units (Localization.AtPrime P) (⟨1 - e, h1⟩ : P.primeCompl)
    have h0 : algebraMap L (Localization.AtPrime P) e * algebraMap L (Localization.AtPrime P) (1 - e) = 0 := by
      rw [← map_mul, mul_sub, mul_one, he.eq, sub_self, map_zero]
    have h2 : algebraMap L (Localization.AtPrime P) e = 0 := hu.mul_left_eq_zero.mp h0
    rw [h2]
    exact Ideal.zero_mem _
  · have hr := hS ⟨P, hP.isPrime⟩ heP
    have hbc := fittingIdeal_baseChange L (Localization.AtPrime P) M D inferInstance
    have htop : fittingIdeal (Localization.AtPrime P) (TensorProduct L (Localization.AtPrime P) M) D = ⊤ := by
      haveI : Module.Free (Localization.AtPrime P) (TensorProduct L (Localization.AtPrime P) M) :=
        Module.free_of_flat_of_isLocalRing
      have hfr : Module.finrank (Localization.AtPrime P) (TensorProduct L (Localization.AtPrime P) M) = D := by
        have h3 := Module.rankAtStalk_eq_finrank_tensorProduct (M := M) (⟨P, hP.isPrime⟩ : PrimeSpectrum L)
        rw [hr] at h3
        exact h3.symm
      let b := Module.finBasis (Localization.AtPrime P) (TensorProduct L (Localization.AtPrime P) M)
      exact fittingIdeal_eq_top_of_generators_le b b.span_eq hfr.le
    rw [← hbc, htop]
    exact Submodule.mem_top

private lemma finrank_fiber_congr_aux {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {I J : Ideal B}
    [I.IsPrime] [J.IsPrime] (h : I = J) :
    Module.finrank I.ResidueField (TensorProduct B I.ResidueField (KaehlerDifferential R B)) =
    Module.finrank J.ResidueField (TensorProduct B J.ResidueField (KaehlerDifferential R B)) := by
  subst h
  rfl

theorem exists_uniform_fitting_and_cotangent_bounds {k B : Type u} [Field k] [CommRing B] [Algebra k B] [IsReduced B] (T : B)
    (hfg : letI := polynomialAlgebraOf (k := k) T; Algebra.FiniteType k[X] B)
    (hsm : letI := polynomialAlgebraOf (k := k) T; Algebra.Smooth k[X] (Localization.Away T)) (D : ℕ) :
    ∃ j : ℕ, FittingBound k T D (j + 1) := by
  classical
  letI := polynomialAlgebraOf (k := k) T
  haveI : Module.Projective (Localization.Away T) (KaehlerDifferential k[X] (Localization.Away T)) :=
    Algebra.FormallySmooth.projective_kaehlerDifferential
  obtain ⟨e, he, heS⟩ := exists_idempotent_rank_aux (L := Localization.Away T)
    (M := KaehlerDifferential k[X] (Localization.Away T)) D
  have heJ : e ∈ fittingIdeal (Localization.Away T) (KaehlerDifferential k[X] (Localization.Away T)) D :=
    idempotent_mem_fitting_aux D e he (fun P hP => (heS P).mp hP)
  rw [KaehlerLocalization.fittingIdeal_kaehler_map (R := k[X]) (B := B) (B' := Localization.Away T) T D] at heJ
  obtain ⟨⟨i, s⟩, his⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers T) (Localization.Away T)).mp heJ
  obtain ⟨j, hj⟩ := Submonoid.mem_powers_iff _ _ |>.mp s.2
  haveI : Algebra.FormallyEtale B (Localization.Away T) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers T)
  unfold FittingBound
  refine ⟨j, (i : B), i.2, fun g hg => ?_⟩
  letI : Algebra k[X] (Localization.Away g) := polynomialAlgebraOf (k := k) (algebraMap B (Localization.Away g) T)
  have hu : IsUnit (algebraMap B (Localization.Away (algebraMap B (Localization.Away g) T)) T) := by
    rw [IsScalarTower.algebraMap_apply B (Localization.Away g) (Localization.Away (algebraMap B (Localization.Away g) T))]
    exact IsLocalization.Away.algebraMap_isUnit _
  let φ : Localization.Away T →+* Localization.Away (algebraMap B (Localization.Away g) T) :=
    IsLocalization.Away.lift T hu
  have hφ : ∀ b : B, φ (algebraMap B (Localization.Away T) b) =
      algebraMap B (Localization.Away (algebraMap B (Localization.Away g) T)) b :=
    fun b => IsLocalization.Away.lift_eq T hu b
  haveI : IsScalarTower k[X] B (Localization.Away (algebraMap B (Localization.Away g) T)) := by
    first
    | (haveI := GenericallySmoothFamily.isScalarTower_localization_away (k := k) T g; infer_instance)
    | (apply IsScalarTower.of_algebraMap_eq
       intro p
       show algebraMap (Localization.Away g) (Localization.Away (algebraMap B (Localization.Away g) T))
           (algebraMap k[X] (Localization.Away g) p) =
         algebraMap B (Localization.Away (algebraMap B (Localization.Away g) T)) (Polynomial.aeval T p)
       rw [IsScalarTower.algebraMap_apply B (Localization.Away g) (Localization.Away (algebraMap B (Localization.Away g) T))]
       congr 1
       show Polynomial.aeval (algebraMap B (Localization.Away g) T) p = algebraMap B (Localization.Away g) (Polynomial.aeval T p)
       rw [Polynomial.aeval_algebraMap_apply])
  haveI hST : @IsScalarTower k[X] B (Localization.Away (algebraMap B (Localization.Away g) T))
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun p => by
      show algebraMap (Localization.Away g) (Localization.Away (algebraMap B (Localization.Away g) T))
          (algebraMap k[X] (Localization.Away g) p) =
        algebraMap B (Localization.Away (algebraMap B (Localization.Away g) T)) (Polynomial.aeval T p)
      rw [IsScalarTower.algebraMap_apply B (Localization.Away g) (Localization.Away (algebraMap B (Localization.Away g) T))]
      congr 1
      show Polynomial.aeval (algebraMap B (Localization.Away g) T) p = algebraMap B (Localization.Away g) (Polynomial.aeval T p)
      rw [Polynomial.aeval_algebraMap_apply])
  haveI : Algebra.FormallyEtale B (Localization.Away g) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)
  haveI : Algebra.FormallyEtale (Localization.Away g) (Localization.Away (algebraMap B (Localization.Away g) T)) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (algebraMap B (Localization.Away g) T))
  haveI : Algebra.FormallyEtale B (Localization.Away (algebraMap B (Localization.Away g) T)) :=
    Algebra.FormallyEtale.comp B (Localization.Away g) _
  have hφe : φ e = 1 := by
    have hid : IsIdempotentElem (φ e) := he.map φ
    have hunit : IsUnit (φ e) := by
      by_contra hne
      obtain ⟨Q, hQ, hmem⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hne)
      let P : PrimeSpectrum (Localization.Away T) := ⟨Q.comap φ, Ideal.comap_isPrime φ Q⟩
      have heP : e ∈ P.asIdeal := hmem
      apply (heS P).mpr _ heP
      have hcomap : P.asIdeal.comap (algebraMap B (Localization.Away T)) =
          Q.comap (algebraMap B (Localization.Away (algebraMap B (Localization.Away g) T))) := by
        show (Q.comap φ).comap _ = _
        rw [Ideal.comap_comap]
        congr 1
        exact RingHom.ext hφ
      have h1 := finrank_kaehler_fiber_of_formallyEtale (R := k[X]) (C := B) (C' := Localization.Away T) P
      have h2 := finrank_kaehler_fiber_of_formallyEtale (R := k[X]) (C := B)
        (C' := Localization.Away (algebraMap B (Localization.Away g) T)) ⟨Q, hQ.isPrime⟩
      have h3 := hg ⟨Q, hQ.isPrime⟩
      rw [← Ideal.finrank_fiber_eq_rankAtStalk]
      change Module.finrank P.asIdeal.ResidueField
        (TensorProduct (Localization.Away T) P.asIdeal.ResidueField
          (KaehlerDifferential k[X] (Localization.Away T))) = D
      exact h1.trans ((finrank_fiber_congr_aux hcomap).trans (h2.symm.trans h3))
    exact hunit.mul_left_cancel (by rw [hid.eq, mul_one])
  have hLg : algebraMap B (Localization.Away (algebraMap B (Localization.Away g) T)) (i : B) =
      algebraMap B (Localization.Away (algebraMap B (Localization.Away g) T)) (T ^ j) := by
    have h4 := congrArg φ his
    rw [map_mul, hφe, one_mul, hφ, hφ, ← hj] at h4
    exact h4.symm
  rw [IsScalarTower.algebraMap_apply B (Localization.Away g) (Localization.Away (algebraMap B (Localization.Away g) T)),
    IsScalarTower.algebraMap_apply B (Localization.Away g) (Localization.Away (algebraMap B (Localization.Away g) T)) (T ^ j)] at hLg
  obtain ⟨⟨c, hc⟩, hc'⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (algebraMap B (Localization.Away g) T)) hLg
  obtain ⟨n, rfl⟩ := hc
  haveI : IsReduced (Localization.Away g) :=
    isReduced_localizationPreserves (Submonoid.powers g) (Localization.Away g) inferInstance
  have h0 : algebraMap B (Localization.Away g) T ^ n *
      (algebraMap B (Localization.Away g) (i : B) - algebraMap B (Localization.Away g) (T ^ j)) = 0 := by
    rw [mul_sub, sub_eq_zero]
    exact hc'
  have key : ∀ (a x : Localization.Away g) (n : ℕ), a ^ n * x = 0 → (a * x) ^ (n + 1) = 0 := by
    intro a x n h
    have h6 : (a * x) ^ (n + 1) = (a ^ n * x) * (a * x ^ n) := by ring
    rw [h6, h, zero_mul]
  have hx : algebraMap B (Localization.Away g) T *
      (algebraMap B (Localization.Away g) (i : B) - algebraMap B (Localization.Away g) (T ^ j)) = 0 :=
    IsReduced.eq_zero _ ⟨n + 1, key _ _ n h0⟩
  rw [mul_sub, sub_eq_zero, map_pow] at hx
  rw [map_mul, pow_succ', hx]

theorem exists_uniform_bounds_on_base {k B : Type u} [Field k] [CommRing B] [Algebra k B] [IsReduced B] (T : B)
    (hfg : letI := polynomialAlgebraOf (k := k) T; Algebra.FiniteType k[X] B)
    (hsm : letI := polynomialAlgebraOf (k := k) T; Algebra.Smooth k[X] (Localization.Away T)) :
    ∃ hh : ℕ, ∀ D, FittingBound k T D hh := by
  classical
  letI := polynomialAlgebraOf (k := k) T
  obtain ⟨n, m, hm⟩ := Module.Finite.exists_fin (R := B) (M := KaehlerDifferential k[X] B)
  have H := fun D => exists_uniform_fitting_and_cotangent_bounds (k := k) T hfg hsm D
  choose j hj using H
  refine ⟨(Finset.range n).sup (fun D => j D + 1) + 1, fun D => ?_⟩
  by_cases hD : D < n
  · refine fittingBound_mono (hj D) ?_
    have : j D + 1 ≤ (Finset.range n).sup (fun D => j D + 1) :=
      Finset.le_sup (f := fun D => j D + 1) (Finset.mem_range.mpr hD)
    omega
  · refine ⟨T ^ (Finset.range n).sup (fun D => j D + 1), ?_, fun g _ => ?_⟩
    · rw [fittingIdeal_eq_top_of_generators_le m hm (by omega)]
      exact Submodule.mem_top
    · rw [map_mul, map_pow, pow_succ, mul_comm]

section

set_option synthInstance.maxHeartbeats 400000

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma gradedElement_mul_swap (Q : BigradedData A K) {n n' a b : ℕ} {m₁ m₂ x y : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    (hx : x ∈ Q.piece (a + 1, 0)) (hy : y ∈ Q.piece (0, b + 1)) :
    Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁ * (Q.generator hx * Q.generator hy) = Q.generator (Q.piece_step 0 b hy) * Q.generator hx * (Q.generator h₁ * Q.generator h₂) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_mul_single]
  congr 1
  · ext <;> simp <;> omega
  · ring

lemma chart_finiteType (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (Q : BigradedData A K) (hFG : Q.bigradedAlgebra.FG)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
    letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
    Algebra.FiniteType k[X] (Q.Chart h₁ h₂) := by
  letI iA : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI iP := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  haveI hR : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).mp hFG
  haveI : Algebra.FinitePresentation Q.bigradedAlgebra (Q.Chart h₁ h₂) :=
    IsLocalization.Away.finitePresentation (Q.generator h₁ * Q.generator h₂)
  have hk : (algebraMap k (Q.Chart h₁ h₂)).FiniteType := by
    show ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).FiniteType
    rw [IsScalarTower.algebraMap_eq A Q.bigradedAlgebra (Q.Chart h₁ h₂)]
    exact ((RingHom.finiteType_algebraMap.mpr inferInstance).comp
      (RingHom.finiteType_algebraMap.mpr inferInstance)).comp (RingHom.finiteType_algebraMap.mpr inferInstance)
  haveI : Algebra.FiniteType k (Q.Chart h₁ h₂) := RingHom.finiteType_algebraMap.mp hk
  haveI : IsScalarTower k k[X] (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [Polynomial.algebraMap_eq]
    exact (Polynomial.aeval_C (Q.chartParameter h₁ h₂) c).symm)
  exact Algebra.FiniteType.of_restrictScalars_finiteType k k[X] (Q.Chart h₁ h₂)

private lemma fitting_transfer_of_common_localization {k B C : Type u} [Field k] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] (tB : B) (tC : C) (g : B) (f : C) (D hh : ℕ)
    [Algebra C (Localization.Away g)] [IsScalarTower k C (Localization.Away g)]
    [IsLocalization.Away f (Localization.Away g)]
    (key : algebraMap C (Localization.Away g) tC = algebraMap B (Localization.Away g) tB)
    (hfgC : letI := polynomialAlgebraOf (k := k) tC; Algebra.FiniteType k[X] C)
    (hfgB : letI := polynomialAlgebraOf (k := k) tB; Algebra.FiniteType k[X] B)
    (hB : FittingBound k tB D hh)
    (hC : letI := polynomialAlgebraOf (k := k) tC
      ∀ P : PrimeSpectrum (Localization.Away tC),
        Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away tC)
          P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away tC))) = D) :
    letI := polynomialAlgebraOf (k := k) tC
    ∃ N : ℕ, f ^ N * tC ^ hh ∈ fittingIdeal C (KaehlerDifferential k[X] C) D := by
  letI iPC := polynomialAlgebraOf (k := k) tC
  letI iPB := polynomialAlgebraOf (k := k) tB
  letI iPT := polynomialAlgebraOf (k := k) (algebraMap B (Localization.Away g) tB)
  have twC : @IsScalarTower k[X] C (Localization.Away g) iPC.toSMul Algebra.toSMul iPT.toSMul := by
    have e := CotangentAnnihilatorLocalization.isScalarTower_polynomial (k := k) (B := C)
      (L := Localization.Away g) tC
    rw [key] at e
    exact e
  have twB : @IsScalarTower k[X] B (Localization.Away g) iPB.toSMul Algebra.toSMul iPT.toSMul :=
    CotangentAnnihilatorLocalization.isScalarTower_polynomial (k := k) (B := B) (L := Localization.Away g) tB
  haveI iFB : Algebra.FiniteType k[X] B := hfgB
  haveI iFC : Algebra.FiniteType k[X] C := hfgC
  have hfitB := KaehlerLocalization.fittingIdeal_kaehler_map (R := k[X]) (B := B) (B' := Localization.Away g) g D
  have hfitC := KaehlerLocalization.fittingIdeal_kaehler_map (R := k[X]) (B := C) (B' := Localization.Away g) f D
  have hrank := KaehlerLocalization.finrank_kaehler_fiber_of_localization (R := k[X]) (B := C)
    (B' := Localization.Away g) f tC D hC
  rw [key] at hrank
  obtain ⟨f₀, hf₀, hall⟩ := hB
  have hEq := hall g hrank
  have hmemT := Ideal.mem_map_of_mem (algebraMap B (Localization.Away g)) (Ideal.mul_mem_left _ tB hf₀)
  rw [← hfitB, ← hEq, hfitC, ← key, ← map_pow] at hmemT
  obtain ⟨⟨⟨a', ha'⟩, ⟨s, hs⟩⟩, hE⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f)
    (Localization.Away g)).mp hmemT
  simp only at hE
  rw [← map_mul] at hE
  obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) (Localization.Away g)).mp hE
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨j, rfl⟩ := hs
  refine ⟨i + j, ?_⟩
  have e4 : f ^ (i + j) * tC ^ hh = f ^ i * a' := by
    rw [pow_add]
    simp only at hc'
    linear_combination hc'
  rw [e4]
  exact Ideal.mul_mem_left _ _ ha'

set_option maxHeartbeats 1600000 in
lemma fitting_bound_transfer {k A K : Type u} [Field k] [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    (Q : BigradedData A K) {n n' a b : ℕ} {m₁ m₂ x y : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    (hx : x ∈ Q.piece (a + 1, 0)) (hy : y ∈ Q.piece (0, b + 1)) (D hh : ℕ)
    (hfgC : letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂); Algebra.FiniteType k[X] (Q.Chart h₁ h₂))
    (hfgB : letI : Algebra k (Q.Chart hx hy) := ((algebraMap A (Q.Chart hx hy)).comp (algebraMap k A)).toAlgebra
      letI := polynomialAlgebraOf (k := k) (Q.chartParameter hx hy); Algebra.FiniteType k[X] (Q.Chart hx hy))
    (hB : letI : Algebra k (Q.Chart hx hy) := ((algebraMap A (Q.Chart hx hy)).comp (algebraMap k A)).toAlgebra
      FittingBound k (Q.chartParameter hx hy) D hh)
    (hC : letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
      ∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
        Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
          P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = D) :
    letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
    letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
    ∃ N : ℕ, algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx * Q.generator hy) ^ N * (Q.chartParameter h₁ h₂) ^ hh ∈ fittingIdeal (Q.Chart h₁ h₂) (KaehlerDifferential k[X] (Q.Chart h₁ h₂)) D := by
  letI iC : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI iB : Algebra k (Q.Chart hx hy) := ((algebraMap A (Q.Chart hx hy)).comp (algebraMap k A)).toAlgebra
  have hu : IsUnit (algebraMap Q.bigradedAlgebra (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (Q.generator h₁ * Q.generator h₂)) := by
    rw [IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart hx hy) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂)))]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hv : IsUnit (algebraMap Q.bigradedAlgebra (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (Q.generator hx * Q.generator hy)) := by
    rw [IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart hx hy) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂)))]
    exact (IsLocalization.Away.algebraMap_isUnit (Q.generator hx * Q.generator hy)).map _
  letI iCT : Algebra (Q.Chart h₁ h₂) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) := (IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂) hu).toAlgebra
  haveI : IsScalarTower Q.bigradedAlgebra (Q.Chart h₁ h₂) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) :=
    IsScalarTower.of_algebraMap_eq (fun r => (IsLocalization.Away.lift_eq (Q.generator h₁ * Q.generator h₂) hu r).symm)
  haveI : IsLocalization.Away (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx * Q.generator hy)) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) :=
    IsLocalization.Away.commutes (Q.Chart h₁ h₂) (Q.Chart hx hy) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (Q.generator h₁ * Q.generator h₂) (Q.generator hx * Q.generator hy)
  haveI : IsScalarTower k (Q.Chart h₁ h₂) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) := IsScalarTower.of_algebraMap_eq (fun c => by
    show algebraMap (Q.Chart hx hy) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (algebraMap A (Q.Chart hx hy) (algebraMap k A c)) =
      algebraMap (Q.Chart h₁ h₂) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c))
    rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart hx hy),
      IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂),
      ← IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart hx hy) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))),
      ← IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart h₁ h₂) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂)))])
  have key : algebraMap (Q.Chart h₁ h₂) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (Q.chartParameter h₁ h₂) =
      algebraMap (Q.Chart hx hy) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (Q.chartParameter hx hy) := by
    have e3 := congrArg (algebraMap Q.bigradedAlgebra (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂)))) (gradedElement_mul_swap Q h₁ h₂ hx hy)
    have e1 := congrArg (algebraMap (Q.Chart h₁ h₂) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂)))) (IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂))
    have e2 := congrArg (algebraMap (Q.Chart hx hy) (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂)))) (IsLocalization.Away.mul_invSelf (S := Q.Chart hx hy) (Q.generator hx * Q.generator hy))
    simp only [map_mul, map_one, ← IsScalarTower.algebraMap_apply] at e1 e2 e3
    apply (hu.mul hv).mul_left_injective
    simp only [BigradedData.chartParameter, map_mul, ← IsScalarTower.algebraMap_apply]
    linear_combination (algebraMap Q.bigradedAlgebra (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (Q.generator (Q.piece_step 0 n' h₂)) *
        algebraMap Q.bigradedAlgebra (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (Q.generator h₁) * algebraMap Q.bigradedAlgebra (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (Q.generator hx) *
        algebraMap Q.bigradedAlgebra (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (Q.generator hy)) * e1 -
      (algebraMap Q.bigradedAlgebra (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (Q.generator (Q.piece_step 0 b hy)) *
        algebraMap Q.bigradedAlgebra (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (Q.generator hx) * algebraMap Q.bigradedAlgebra (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (Q.generator h₁) *
        algebraMap Q.bigradedAlgebra (Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))) (Q.generator h₂)) * e2 + e3
  exact fitting_transfer_of_common_localization (B := Q.Chart hx hy) (C := Q.Chart h₁ h₂)
    (Q.chartParameter hx hy) (Q.chartParameter h₁ h₂)
    (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))
    (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx * Q.generator hy)) D hh key hfgC hfgB hB hC

set_option maxHeartbeats 1600000 in
lemma cotangent_bound_transfer {k A K : Type u} [Field k] [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    (Q : BigradedData A K) {n n' a b : ℕ} {m₁ m₂ x y : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    (hx : x ∈ Q.piece (a + 1, 0)) (hy : y ∈ Q.piece (0, b + 1)) (h3 : ℕ)
    (hB : letI : Algebra k (Q.Chart hx hy) := ((algebraMap A (Q.Chart hx hy)).comp (algebraMap k A)).toAlgebra
      CotangentKilledByPower k (Q.chartParameter hx hy) h3) :
    letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
    letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
    ∀ z : Algebra.H1Cotangent k[X] (Q.Chart h₁ h₂), ∃ N : ℕ, algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx * Q.generator hy) ^ N • (Q.chartParameter h₁ h₂) ^ h3 • z = 0 := by
  letI iC : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI iB : Algebra k (Q.Chart hx hy) := ((algebraMap A (Q.Chart hx hy)).comp (algebraMap k A)).toAlgebra
  let T := Localization.Away (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂))
  have hu : IsUnit (algebraMap Q.bigradedAlgebra T (Q.generator h₁ * Q.generator h₂)) := by
    rw [IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart hx hy) T]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hv : IsUnit (algebraMap Q.bigradedAlgebra T (Q.generator hx * Q.generator hy)) := by
    rw [IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart hx hy) T]
    exact (IsLocalization.Away.algebraMap_isUnit (Q.generator hx * Q.generator hy)).map _
  letI iCT : Algebra (Q.Chart h₁ h₂) T := (IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂) hu).toAlgebra
  haveI : IsScalarTower Q.bigradedAlgebra (Q.Chart h₁ h₂) T :=
    IsScalarTower.of_algebraMap_eq (fun r => (IsLocalization.Away.lift_eq (Q.generator h₁ * Q.generator h₂) hu r).symm)
  haveI : IsLocalization.Away (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx * Q.generator hy)) T :=
    IsLocalization.Away.commutes (Q.Chart h₁ h₂) (Q.Chart hx hy) T (Q.generator h₁ * Q.generator h₂) (Q.generator hx * Q.generator hy)
  haveI : IsScalarTower k (Q.Chart h₁ h₂) T := IsScalarTower.of_algebraMap_eq (fun c => by
    show algebraMap (Q.Chart hx hy) T (algebraMap A (Q.Chart hx hy) (algebraMap k A c)) =
      algebraMap (Q.Chart h₁ h₂) T (algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c))
    rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart hx hy),
      IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂),
      ← IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart hx hy) T,
      ← IsScalarTower.algebraMap_apply Q.bigradedAlgebra (Q.Chart h₁ h₂) T])
  have key : algebraMap (Q.Chart h₁ h₂) T (Q.chartParameter h₁ h₂) =
      algebraMap (Q.Chart hx hy) T (Q.chartParameter hx hy) := by
    have e3 := congrArg (algebraMap Q.bigradedAlgebra T) (gradedElement_mul_swap Q h₁ h₂ hx hy)
    have e1 := congrArg (algebraMap (Q.Chart h₁ h₂) T) (IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂))
    have e2 := congrArg (algebraMap (Q.Chart hx hy) T) (IsLocalization.Away.mul_invSelf (S := Q.Chart hx hy) (Q.generator hx * Q.generator hy))
    simp only [map_mul, map_one, ← IsScalarTower.algebraMap_apply] at e1 e2 e3
    apply (hu.mul hv).mul_left_injective
    simp only [BigradedData.chartParameter, map_mul, ← IsScalarTower.algebraMap_apply]
    linear_combination (algebraMap Q.bigradedAlgebra T (Q.generator (Q.piece_step 0 n' h₂)) *
        algebraMap Q.bigradedAlgebra T (Q.generator h₁) * algebraMap Q.bigradedAlgebra T (Q.generator hx) *
        algebraMap Q.bigradedAlgebra T (Q.generator hy)) * e1 -
      (algebraMap Q.bigradedAlgebra T (Q.generator (Q.piece_step 0 b hy)) *
        algebraMap Q.bigradedAlgebra T (Q.generator hx) * algebraMap Q.bigradedAlgebra T (Q.generator h₁) *
        algebraMap Q.bigradedAlgebra T (Q.generator h₂)) * e2 + e3
  have H1 := CotangentAnnihilatorLocalization.annihilator_exponent_away (k := k) (B := Q.Chart hx hy) (L := T)
    (algebraMap Q.bigradedAlgebra (Q.Chart hx hy) (Q.generator h₁ * Q.generator h₂)) (Q.chartParameter hx hy) _ rfl h3 hB
  exact AdmissibleExponents.cotangentTorsionBound_away (k := k) (B := Q.Chart h₁ h₂) (L := T)
    (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx * Q.generator hy)) (Q.chartParameter h₁ h₂) _ key.symm h3 H1

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)

lemma gradedElement_congr {μ μ' : ℕ × ℕ} {z : K} (hμ : μ = μ') (h : z ∈ Q.piece μ) (h' : z ∈ Q.piece μ') : Q.generator h = Q.generator h' := by
  subst hμ
  rfl

lemma mem_first_axis_piece {μ : ℕ × ℕ} {z : K} (hz : z ∈ Q.piece μ) (h : μ.2 = 0 ∧ 1 ≤ μ.1) : z ∈ Q.piece (μ.1 - 1 + 1, 0) := by
  obtain ⟨μ1, μ2⟩ := μ
  obtain ⟨h2, h1⟩ := h
  simp only at h2 h1 ⊢
  subst h2
  rwa [Nat.sub_add_cancel h1]

lemma mem_second_axis_piece {μ : ℕ × ℕ} {z : K} (hz : z ∈ Q.piece μ) (h : μ.1 = 0 ∧ 1 ≤ μ.2) : z ∈ Q.piece (0, μ.2 - 1 + 1) := by
  obtain ⟨μ1, μ2⟩ := μ
  obtain ⟨h1, h2⟩ := h
  simp only at h2 h1 ⊢
  subst h1
  rwa [Nat.sub_add_cancel h2]

lemma exists_first_axis_generator_of_weight {ι : Type u} (ν : ι → ℕ × ℕ) (n : ℕ) (α : ι →₀ ℕ) (h : monomialBidegree ν α = (n + 1, 0)) :
    ∃ i ∈ α.support, (ν i).2 = 0 ∧ 1 ≤ (ν i).1 := by
  classical
  unfold monomialBidegree at h
  have h1 : ∑ i ∈ α.support, α i * (ν i).1 = n + 1 := by
    have := congrArg Prod.fst h
    simpa [Prod.fst_sum] using this
  have h2 : ∑ i ∈ α.support, α i * (ν i).2 = 0 := by
    have := congrArg Prod.snd h
    simpa [Prod.snd_sum] using this
  obtain ⟨i, hi, hne⟩ : ∃ i ∈ α.support, α i * (ν i).1 ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at h1
    omega
  refine ⟨i, hi, ?_, ?_⟩
  · have h3 := (Finset.sum_eq_zero_iff.mp h2) i hi
    have hai : α i ≠ 0 := Finsupp.mem_support_iff.mp hi
    simpa [hai] using h3
  · have h4 : (ν i).1 ≠ 0 := by
      intro h0
      simp [h0] at hne
    omega

lemma exists_second_axis_generator_of_weight {ι : Type u} (ν : ι → ℕ × ℕ) (n : ℕ) (α : ι →₀ ℕ) (h : monomialBidegree ν α = (0, n + 1)) :
    ∃ i ∈ α.support, (ν i).1 = 0 ∧ 1 ≤ (ν i).2 := by
  classical
  unfold monomialBidegree at h
  have h1 : ∑ i ∈ α.support, α i * (ν i).2 = n + 1 := by
    have := congrArg Prod.snd h
    simpa [Prod.snd_sum] using this
  have h2 : ∑ i ∈ α.support, α i * (ν i).1 = 0 := by
    have := congrArg Prod.fst h
    simpa [Prod.fst_sum] using this
  obtain ⟨i, hi, hne⟩ : ∃ i ∈ α.support, α i * (ν i).2 ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at h1
    omega
  refine ⟨i, hi, ?_, ?_⟩
  · have h3 := (Finset.sum_eq_zero_iff.mp h2) i hi
    have hai : α i ≠ 0 := Finsupp.mem_support_iff.mp hi
    simpa [hai] using h3
  · have h4 : (ν i).2 ≠ 0 := by
      intro h0
      simp [h0] at hne
    omega

lemma gradedElement_mem_span_of_weights {ι : Type u} [Fintype ι] (ν : ι → ℕ × ℕ) (x : ι → K) (hx : ∀ i, x i ∈ Q.piece (ν i))
    (hgen : Algebra.adjoin A (Set.range fun i => AddMonoidAlgebra.single (ν i) (x i)) = Q.bigradedAlgebra)
    (Z : ℕ × ℕ → Prop) {μ : ℕ × ℕ} {m : K} (hm : m ∈ Q.piece μ)
    (hZ : ∀ α : ι →₀ ℕ, monomialBidegree ν α = μ → ∃ i ∈ α.support, Z (ν i)) :
    Q.generator hm ∈ Ideal.span {s : Q.bigradedAlgebra | ∃ i, Z (ν i) ∧ s = Q.generator (hx i)} := by
  classical
  obtain ⟨p, hp⟩ := evalToSubalgebra_surjective Q ν x hgen (Q.generator hm)
  have hXi : ∀ i, evalToSubalgebra Q ν x hgen (MvPolynomial.X i) = Q.generator (hx i) := by
    intro i
    apply Subtype.ext
    rw [coe_evalToSubalgebra]
    simp [evalHomogeneous, BigradedData.generator, bigradedMonomial]
  have hmono : ∀ α : ι →₀ ℕ, monomialBidegree ν α = μ → ∀ c : A,
      evalToSubalgebra Q ν x hgen (MvPolynomial.monomial α c) ∈
        Ideal.span {s : Q.bigradedAlgebra | ∃ i, Z (ν i) ∧ s = Q.generator (hx i)} := by
    intro α hα c
    obtain ⟨i, hi, hZi⟩ := hZ α hα
    have h1 : α = Finsupp.single i 1 + (α - Finsupp.single i 1) := by
      ext j
      have := Finsupp.mem_support_iff.mp hi
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    rw [h1, ← one_mul c, ← MvPolynomial.monomial_mul, map_mul]
    have hX : MvPolynomial.monomial (Finsupp.single i 1) (1 : A) = MvPolynomial.X i := rfl
    rw [hX, hXi i]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hZi, rfl⟩)
  have hval : evalHomogeneous ν x p = AddMonoidAlgebra.single μ m := by
    have := congrArg Subtype.val hp
    rw [coe_evalToSubalgebra] at this
    rw [this]; rfl
  have hsum : evalToSubalgebra Q ν x hgen (∑ α ∈ p.support with monomialBidegree ν α = μ, MvPolynomial.monomial α (MvPolynomial.coeff α p)) = Q.generator hm := by
    apply Subtype.ext
    rw [coe_evalToSubalgebra, map_sum]
    have e1 : ∀ α ∈ p.support.filter (fun α => monomialBidegree ν α = μ), evalHomogeneous ν x (MvPolynomial.monomial α (MvPolynomial.coeff α p)) = AddMonoidAlgebra.single μ (MvPolynomial.coeff α p • monomialValue x α) := by
      intro α hα
      rw [evalHomogeneous_monomial, (Finset.mem_filter.mp hα).2]
    have hs : ∀ (s : Finset (ι →₀ ℕ)) (g : (ι →₀ ℕ) → K), ∑ α ∈ s, AddMonoidAlgebra.single μ (g α) = AddMonoidAlgebra.single μ (∑ α ∈ s, g α) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_add]
    rw [Finset.sum_congr rfl e1, hs, ← evalHomogeneous_coeff, hval]
    show AddMonoidAlgebra.single μ ((AddMonoidAlgebra.single μ m).coeff μ) = bigradedMonomial μ m
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl]; rfl
  rw [← hsum, map_sum]
  exact Ideal.sum_mem _ fun α hα => hmono α (Finset.mem_filter.mp hα).2 _

open scoped Pointwise in
lemma span_chart_generators_eq_top {ι : Type u} [Fintype ι] (ν : ι → ℕ × ℕ) (x : ι → K) (hx : ∀ i, x i ∈ Q.piece (ν i))
    (hgen : Algebra.adjoin A (Set.range fun i => AddMonoidAlgebra.single (ν i) (x i)) = Q.bigradedAlgebra)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    Ideal.span {c : Q.Chart h₁ h₂ | ∃ (i j : ι) (hi : (ν i).2 = 0 ∧ 1 ≤ (ν i).1) (hj : (ν j).1 = 0 ∧ 1 ≤ (ν j).2),
      c = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (mem_first_axis_piece Q (hx i) hi) * Q.generator (mem_second_axis_piece Q (hx j) hj))} = ⊤ := by
  classical
  have hg₁ : Q.generator h₁ ∈ Ideal.span {s : Q.bigradedAlgebra | ∃ i, ((ν i).2 = 0 ∧ 1 ≤ (ν i).1) ∧ s = Q.generator (hx i)} :=
    gradedElement_mem_span_of_weights Q ν x hx hgen (fun μ => μ.2 = 0 ∧ 1 ≤ μ.1) h₁
      (fun α hα => exists_first_axis_generator_of_weight ν n α hα)
  have hg₂ : Q.generator h₂ ∈ Ideal.span {s : Q.bigradedAlgebra | ∃ i, ((ν i).1 = 0 ∧ 1 ≤ (ν i).2) ∧ s = Q.generator (hx i)} :=
    gradedElement_mem_span_of_weights Q ν x hx hgen (fun μ => μ.1 = 0 ∧ 1 ≤ μ.2) h₂
      (fun α hα => exists_second_axis_generator_of_weight ν n' α hα)
  have hprod : Q.generator h₁ * Q.generator h₂ ∈ Ideal.span
      ({s : Q.bigradedAlgebra | ∃ i, ((ν i).2 = 0 ∧ 1 ≤ (ν i).1) ∧ s = Q.generator (hx i)} *
        {s : Q.bigradedAlgebra | ∃ i, ((ν i).1 = 0 ∧ 1 ≤ (ν i).2) ∧ s = Q.generator (hx i)}) := by
    rw [← Ideal.span_mul_span']
    exact Ideal.mul_mem_mul hg₁ hg₂
  refine Ideal.eq_top_of_isUnit_mem _ ?_ (IsLocalization.Away.algebraMap_isUnit (Q.generator h₁ * Q.generator h₂))
  have h1 := Ideal.mem_map_of_mem (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) hprod
  rw [Ideal.map_span] at h1
  refine Ideal.span_mono ?_ h1
  rintro _ ⟨_, ⟨a, ⟨i, hi, rfl⟩, b, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
  refine ⟨i, j, hi, hj, ?_⟩
  rw [gradedElement_congr Q (Prod.ext (by show (ν i).1 = (ν i).1 - 1 + 1; omega) (by show (ν i).2 = 0; exact hi.1))
      (hx i) (mem_first_axis_piece Q (hx i) hi),
    gradedElement_congr Q (Prod.ext (by show (ν j).1 = 0; exact hj.1) (by show (ν j).2 = (ν j).2 - 1 + 1; omega))
      (hx j) (mem_second_axis_piece Q (hx j) hj)]

end

private lemma eq_zero_of_forall_pow_smul_of_span {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {s : Set R}
    (hs : Ideal.span s = ⊤) {w : M} (h : ∀ g ∈ s, ∃ N : ℕ, g ^ N • w = 0) : w = 0 := by
  have hle : Ideal.span s ≤ ((⊥ : Submodule R M).colon {w}).radical := by
    rw [Ideal.span_le]
    intro g hg
    obtain ⟨N, hN⟩ := h g hg
    refine ⟨N, ?_⟩
    rw [Submodule.mem_colon_singleton, hN]
    exact Submodule.zero_mem _
  rw [hs, top_le_iff, Ideal.radical_eq_top] at hle
  have h1 : (1 : R) ∈ (⊥ : Submodule R M).colon {w} := by
    rw [hle]
    exact Submodule.mem_top
  rw [Submodule.mem_colon_singleton, one_smul, Submodule.mem_bot] at h1
  exact h1

private lemma mem_of_forall_pow_mul_mem_of_span {R : Type*} [CommRing R] {s : Set R} (hs : Ideal.span s = ⊤)
    {I : Ideal R} {y : R} (h : ∀ g ∈ s, ∃ N : ℕ, g ^ N * y ∈ I) : y ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine eq_zero_of_forall_pow_smul_of_span (M := R ⧸ I) hs fun g hg => ?_
  obtain ⟨N, hN⟩ := h g hg
  refine ⟨N, ?_⟩
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact hN

private lemma isReduced_chart_of_isReduced {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsReduced A]
    [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : IsReduced (Q.Chart h₁ h₂) := by
  haveI : IsReduced K := isReduced_localizationPreserves (nonZeroDivisors A) K inferInstance
  let φ : (ℕ × ℕ) →+ (Fin 2 →₀ ℕ) :=
    (Finsupp.singleAddHom 0).comp (AddMonoidHom.fst ℕ ℕ) + (Finsupp.singleAddHom 1).comp (AddMonoidHom.snd ℕ ℕ)
  have hφ : Function.Injective φ := by
    intro a b hab
    have h0 := congrArg (fun f => f 0) hab
    have h1 := congrArg (fun f => f 1) hab
    simp [φ] at h0 h1
    exact Prod.ext h0 h1
  haveI : IsReduced (AddMonoidAlgebra K (ℕ × ℕ)) := by
    haveI : IsReduced (AddMonoidAlgebra K (Fin 2 →₀ ℕ)) := (inferInstance : IsReduced (MvPolynomial (Fin 2) K))
    refine isReduced_of_injective (AddMonoidAlgebra.mapDomainRingHom K φ) ?_
    intro a b hab
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomainRingHom_apply] at hab
    exact AddMonoidAlgebra.mapDomain_injective (R := K) hφ hab
  haveI : IsReduced Q.bigradedAlgebra := isReduced_of_injective Q.bigradedAlgebra.val Subtype.val_injective
  unfold BigradedData.Chart
  infer_instance

theorem exists_uniform_chart_bounds_of_generators (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K) (hFG : Q.bigradedAlgebra.FG)
    {ι : Type u} [Fintype ι] (ν : ι → ℕ × ℕ) (x : ι → K) (hx : ∀ i, x i ∈ Q.piece (ν i))
    (hgen : Algebra.adjoin A (Set.range fun i => AddMonoidAlgebra.single (ν i) (x i)) = Q.bigradedAlgebra)
    (hsm : ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
      Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂))) :
    ∃ h h₃ : ℕ, ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      (∀ D : ℕ, (letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
          ∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
          Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
            P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = D) →
        (letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
         Q.chartParameter h₁ h₂ ^ h ∈ fittingIdeal (Q.Chart h₁ h₂) (KaehlerDifferential k[X] (Q.Chart h₁ h₂)) D)) ∧
      ∀ F : GenericallySmoothFamily k (Q.Chart h₁ h₂), F.parameter = Q.chartParameter h₁ h₂ → AnnihilatesH1Cotangent F h₃ := by
  classical
  have base : ∀ p : ι × ι, ∃ hh h3 : ℕ, ∀ (hi : (ν p.1).2 = 0 ∧ 1 ≤ (ν p.1).1) (hj : (ν p.2).1 = 0 ∧ 1 ≤ (ν p.2).2),
      letI : Algebra k (Q.Chart (mem_first_axis_piece Q (hx p.1) hi) (mem_second_axis_piece Q (hx p.2) hj)) :=
        ((algebraMap A (Q.Chart (mem_first_axis_piece Q (hx p.1) hi) (mem_second_axis_piece Q (hx p.2) hj))).comp
          (algebraMap k A)).toAlgebra
      (∀ D, FittingBound k (Q.chartParameter (mem_first_axis_piece Q (hx p.1) hi)
          (mem_second_axis_piece Q (hx p.2) hj)) D hh) ∧
        CotangentKilledByPower k (Q.chartParameter (mem_first_axis_piece Q (hx p.1) hi)
          (mem_second_axis_piece Q (hx p.2) hj)) h3 := by
    intro p
    by_cases hc : ((ν p.1).2 = 0 ∧ 1 ≤ (ν p.1).1) ∧ ((ν p.2).1 = 0 ∧ 1 ≤ (ν p.2).2)
    · obtain ⟨hi, hj⟩ := hc
      letI : Algebra k (Q.Chart (mem_first_axis_piece Q (hx p.1) hi) (mem_second_axis_piece Q (hx p.2) hj)) :=
        ((algebraMap A (Q.Chart (mem_first_axis_piece Q (hx p.1) hi) (mem_second_axis_piece Q (hx p.2) hj))).comp
          (algebraMap k A)).toAlgebra
      haveI := isReduced_chart_of_isReduced Q (mem_first_axis_piece Q (hx p.1) hi) (mem_second_axis_piece Q (hx p.2) hj)
      have hfg := chart_finiteType k Q hFG (mem_first_axis_piece Q (hx p.1) hi) (mem_second_axis_piece Q (hx p.2) hj)
      have hs := hsm _ _ _ _ (mem_first_axis_piece Q (hx p.1) hi) (mem_second_axis_piece Q (hx p.2) hj)
      obtain ⟨hh, hhh⟩ := exists_uniform_bounds_on_base (k := k) _ hfg hs
      obtain ⟨h3, hh3⟩ := exists_cotangent_bound (k := k) _ hfg hs
      exact ⟨hh, h3, fun _ _ => ⟨hhh, hh3⟩⟩
    · exact ⟨0, 0, fun hi hj => absurd ⟨hi, hj⟩ hc⟩
  choose hh h3 hbase using base
  refine ⟨Finset.univ.sup hh, Finset.univ.sup h3, ?_⟩
  intro n n' m₁ m₂ h₁ h₂
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  have hspan := span_chart_generators_eq_top Q ν x hx hgen h₁ h₂
  have hfgC := chart_finiteType k Q hFG h₁ h₂
  refine ⟨fun D hD => ?_, fun F hF => ?_⟩
  · refine mem_of_forall_pow_mul_mem_of_span hspan ?_
    rintro c ⟨i, j, hi, hj, rfl⟩
    letI : Algebra k (Q.Chart (mem_first_axis_piece Q (hx i) hi) (mem_second_axis_piece Q (hx j) hj)) :=
      ((algebraMap A (Q.Chart (mem_first_axis_piece Q (hx i) hi) (mem_second_axis_piece Q (hx j) hj))).comp
        (algebraMap k A)).toAlgebra
    have hfgB := chart_finiteType k Q hFG (mem_first_axis_piece Q (hx i) hi) (mem_second_axis_piece Q (hx j) hj)
    have hB := fittingBound_mono ((hbase (i, j) hi hj).1 D) (Finset.le_sup (f := hh) (Finset.mem_univ (i, j)))
    exact fitting_bound_transfer Q h₁ h₂ (mem_first_axis_piece Q (hx i) hi) (mem_second_axis_piece Q (hx j) hj) D _
      hfgC hfgB hB hD
  · refine cotangent_bound_of_data F _ hF _ ?_
    intro z
    refine eq_zero_of_forall_pow_smul_of_span hspan ?_
    rintro c ⟨i, j, hi, hj, rfl⟩
    letI : Algebra k (Q.Chart (mem_first_axis_piece Q (hx i) hi) (mem_second_axis_piece Q (hx j) hj)) :=
      ((algebraMap A (Q.Chart (mem_first_axis_piece Q (hx i) hi) (mem_second_axis_piece Q (hx j) hj))).comp
        (algebraMap k A)).toAlgebra
    have hB := cotangentKilledByPower_mono ((hbase (i, j) hi hj).2) (Finset.le_sup (f := h3) (Finset.mem_univ (i, j)))
    exact cotangent_bound_transfer Q h₁ h₂ (mem_first_axis_piece Q (hx i) hi) (mem_second_axis_piece Q (hx j) hj) _ hB z

theorem exists_uniform_chart_bounds : Desingularization.FunctorialResolution.ProofSteps.UniformFittingBounds.{u} := by
  intro k _ _ A K _ _ _ _ _ _ _ Q hFG hsm
  obtain ⟨T, hT, hgen⟩ := exists_finite_homogeneous_generators Q hFG
  exact exists_uniform_chart_bounds_of_generators k A K Q hFG (fun p : T => p.1.1) (fun p : T => p.1.2)
    (fun p => hT p.1 p.2) hgen hsm

def JetChartsEmbedGenerically : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] (A K : Type u) [CommRing A]
    [CommRing K] [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A]
    [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K) (𝔞 : Ideal A) (a b e m : ℕ) (d : ℕ) (t : Fin d → A) (q : ℕ), q = p ^ e →
    1 ≤ a → 1 ≤ b → IsReesData Q (𝔞 ^ a * Q.baseIdeal ^ b) Q.baseIdeal → Q.baseIdeal.IsPrime → Algebra.Smooth k (A ⧸ Q.baseIdeal) →
    (MvPolynomial.aeval (fun i => Ideal.Quotient.mk Q.baseIdeal (t i)) : MvPolynomial (Fin d) k →ₐ[k] A ⧸ Q.baseIdeal).toRingHom.Etale →
    1 ≤ m → m ≤ q →
    ∀ (κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m) (J : JetPresentation (powerSubalgebra k Q.baseIdeal q)) (w : Fin J.rank → K)
      (hJ : Q.IsJetBasis q m κ J w), Q.IsPresentedInDegree J.degreeBound →
    ∀ σ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A, (∀ c, Ideal.Quotient.mk _ (σ c) = κ c) →
    ∀ (Dij : Fin J.rank → Fin J.rank → ℕ),
    (∀ (i j : Fin J.rank) (a' b' : ℕ) (hi : J.degree i = (a' + 1, 0)) (hj : J.degree j = (0, b' + 1)),
      let h₁ : w i ∈ Q.piece (a' + 1, 0) := hi ▸ hJ.1 i
      let h₂ : w j ∈ Q.piece (0, b' + 1) := hj ▸ hJ.1 j
      letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
      Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂)) ∧
      (∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
        Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
          P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = Dij i j) ∧
      Dij i j ≤ J.rank + d) → Q.bigradedAlgebra.FG →
    (∀ (i j : Fin J.rank) (a' b' : ℕ) (hi : J.degree i = (a' + 1, 0)) (hj : J.degree j = (0, b' + 1)),
        let h₁ : w i ∈ Q.piece (a' + 1, 0) := hi ▸ hJ.1 i
        let h₂ : w j ∈ Q.piece (0, b' + 1) := hj ▸ hJ.1 j
        let φ₀ := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartPolynomialEval Q σ.toRingHom w J.degree hJ.1 h₁ h₂
        let xf : ChartPolynomialRing k Q.baseIdeal q J.rank := MvPolynomial.X (some i) * MvPolynomial.X (some j)
        letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
        letI : Algebra k (Localization.Away xf) :=
          ((algebraMap (ChartPolynomialRing k Q.baseIdeal q J.rank) (Localization.Away xf)).comp
            ((MvPolynomial.C : powerSubalgebra k Q.baseIdeal q →+* ChartPolynomialRing k Q.baseIdeal q J.rank).comp
              (algebraMap k (powerSubalgebra k Q.baseIdeal q)))).toAlgebra
        ∃ (F : GenericallySmoothFamily k (Q.Chart h₁ h₂)) (E : EtaleCoordinateChart F (Localization.Away xf)),
          F.parameter = Q.chartParameter h₁ h₂ ∧ F.relativeDimension = Dij i j ∧
          E.parameter = algebraMap (ChartPolynomialRing k Q.baseIdeal q J.rank) (Localization.Away xf) (MvPolynomial.X none) ∧
          (∀ x : ChartPolynomialRing k Q.baseIdeal q J.rank, E.restriction (algebraMap _ (Localization.Away xf) x) = φ₀ x) ∧
          ∃ hR : E.numCoords = J.rank + d, ∀ l : Fin (J.rank + d), E.coord (hR ▸ l) =
            algebraMap (ChartPolynomialRing k Q.baseIdeal q J.rank) (Localization.Away xf)
              (Fin.append (fun l' : Fin J.rank => (MvPolynomial.X (some l') : ChartPolynomialRing k Q.baseIdeal q J.rank))
                (fun i' : Fin d => MvPolynomial.C ⟨_, pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal q (t i')⟩) l)) ∧
    (∀ (Λ : Type u) [Field Λ] (P : Q.FibrePoint Λ), P.HasParameter 0 →
      ∃ (i j : Fin J.rank) (a' b' : ℕ) (_ : J.degree i = (a' + 1, 0)) (_ : J.degree j = (0, b' + 1)),
        P.eval (Q.generator (hJ.1 i)) ≠ 0 ∧ P.eval (Q.generator (hJ.1 j)) ≠ 0)

theorem jetCharts_embed_generically : JetChartsEmbedGenerically.{u} := by
  intro k _ p _ _ _ A K _ _ _ _ _ _ _ Q 𝔞 a b e m d t q hq
  subst hq
  exact exists_chart_embedding_data k p A K Q 𝔞 a b e m d t

theorem uniform_bounds_on_jet_charts : Desingularization.FunctorialResolution.ProofSteps.BlowupChartsSmooth.{u} := by
  intro k _ A _ _ Q q m _ S 𝔞 a b ha hb hR Dij hD
  haveI := S.perfectField
  haveI := S.p_prime
  haveI := S.charP
  haveI := S.finiteType
  haveI := S.isReduced
  have hm1 : 1 ≤ m := by
    have h1 := S.consts
    have h2 := S.m_eq
    unfold Desingularization.FunctorialResolution.FormalTubes.AdmissibleExponents at h1
    omega
  obtain ⟨hemb, hcov⟩ := jetCharts_embed_generically k S.p A (FractionRing A) Q 𝔞 a b S.e m S.dim
    S.liftedCoordinates q S.q_eq ha hb hR S.ideal_isPrime S.smooth_quotient S.liftedCoordinates_etale hm1
    S.m_le_q S.truncatedJetMap S.jetData S.jetElements S.isJetOf S.presented S.jetLift S.jetLift_spec Dij
    (fun i j a' b' hi hj => ⟨(hD i j a' b' hi hj).1, (hD i j a' b' hi hj).2.1, (hD i j a' b' hi hj).2.2.1⟩)
    S.reesAlgebra_fg
  choose F E hFp hFd hEp hEmap hRk hcoord using hemb
  refine ⟨⟨fun i j a' b' hi hj h₁ h₂ => ?_, hcov⟩⟩
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI : Algebra k (Localization.Away ((MvPolynomial.X (some i) * MvPolynomial.X (some j) :
      ChartPolynomialRing k Q.baseIdeal q S.jetData.rank))) :=
    ((algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (Localization.Away
      ((MvPolynomial.X (some i) * MvPolynomial.X (some j) : ChartPolynomialRing k Q.baseIdeal q S.jetData.rank)))).comp
      ((MvPolynomial.C : powerSubalgebra k Q.baseIdeal q →+* ChartPolynomialRing k Q.baseIdeal q S.jetData.rank).comp
        (algebraMap k (powerSubalgebra k Q.baseIdeal q)))).toAlgebra
  have hfit := (hD i j a' b' hi hj).2.2.2.1
  have hann := (hD i j a' b' hi hj).2.2.2.2
  refine ⟨⟨(F i j a' b' hi hj).1, (F i j a' b' hi hj).2, S.fittingExponent, (F i j a' b' hi hj).4,
      (F i j a' b' hi hj).5, (F i j a' b' hi hj).6, (F i j a' b' hi hj).7, (F i j a' b' hi hj).8, ?_⟩,
    ⟨(E i j a' b' hi hj).1, (E i j a' b' hi hj).2, (E i j a' b' hi hj).3, (E i j a' b' hi hj).4,
      (E i j a' b' hi hj).5, (E i j a' b' hi hj).6, (E i j a' b' hi hj).7, (E i j a' b' hi hj).8,
      (E i j a' b' hi hj).9, (E i j a' b' hi hj).10, (E i j a' b' hi hj).11⟩,
    hFp i j a' b' hi hj, rfl, ?_, hEp i j a' b' hi hj, hEmap i j a' b' hi hj, hRk i j a' b' hi hj, fun l => ?_⟩
  · exact fitting_bound_of_data (F i j a' b' hi hj) _ (hFp i j a' b' hi hj) (Dij i j) (hFd i j a' b' hi hj)
      S.fittingExponent hfit
  · exact hann _ (hFp i j a' b' hi hj)
  · refine (hcoord i j a' b' hi hj l).trans ?_
    congr 2
    funext l'
    congr 1
    congr 1
    exact (congrArg Subtype.val (S.etaleCoordinates_eq l')).symm

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

theorem uniform_chart_bounds_and_jet_chart_bounds : Desingularization.FunctorialResolution.ProofSteps.UniformFittingBounds.{u} ∧ Desingularization.FunctorialResolution.ProofSteps.BlowupChartsSmooth.{u} := by
  exact ⟨UniformDifferentialBounds.exists_uniform_chart_bounds, UniformDifferentialBounds.uniform_bounds_on_jet_charts⟩

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
