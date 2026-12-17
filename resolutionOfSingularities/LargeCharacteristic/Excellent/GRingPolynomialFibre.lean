import LargeCharacteristic.Excellent.GRingPolynomialBasics
import LargeCharacteristic.Excellent.JacobianSeries
import LargeCharacteristic.Excellent.RegularityField
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.Foundations.FormalFibreTransfer

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

private theorem gRingPolynomialFibre_map_tower {E : Type*} [CommRing E] (Q : Ideal E) [Q.IsPrime]
    (Y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q))) [Y.IsPrime] (y : Ideal E) :
    (y.map (algebraMap E (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))).map
      (algebraMap (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)) (Localization.AtPrime Y)) = y.map (algebraMap E (Localization.AtPrime Y)) := by
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]

theorem gRingPolynomialFibre_transfer {S E : Type*} [CommRing S] [IsNoetherianRing S] [CommRing E]
    (ψ : S →+* E) (hψ : Function.Surjective ψ) (Q : Ideal E) [Q.IsPrime]
    (Y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))
    [Y.IsPrime] :
    ∃ (Y' : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime (Q.comap ψ)))
        (Localization.AtPrime (Q.comap ψ)))) (_ : Y'.IsPrime),
      Y'.comap (algebraMap S (AdicCompletion (maximalIdeal (Localization.AtPrime (Q.comap ψ)))
        (Localization.AtPrime (Q.comap ψ)))) =
        (Y.comap (algebraMap E (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
          (Localization.AtPrime Q)))).comap ψ ∧
      Nonempty ((Localization.AtPrime Y' ⧸
        ((Y.comap (algebraMap E (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
          (Localization.AtPrime Q)))).comap ψ).map (algebraMap S (Localization.AtPrime Y'))) ≃+*
        (Localization.AtPrime Y ⧸
          (Y.comap (algebraMap E (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
            (Localization.AtPrime Q)))).map (algebraMap E (Localization.AtPrime Y)))) := by
  classical
  have hkL := gRingPolynomial_ker_localRingHom_le ψ hψ Q
  set q := Q.comap ψ with hq
  let L := Localization.localRingHom q Q ψ rfl
  have hL : Function.Surjective L := gRingPolynomial_localRingHom_surjective ψ hψ Q
  have hmax : (maximalIdeal (Localization.AtPrime q)).map L =
      maximalIdeal (Localization.AtPrime Q) := by
    have hle : (maximalIdeal (Localization.AtPrime q)).map L ≤
        maximalIdeal (Localization.AtPrime Q) :=
      Ideal.map_le_iff_le_comap.2 (IsLocalRing.maximalIdeal_comap L).ge
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective L hL (maximalIdeal.isMaximal _) with h | h
    · exact absurd (top_le_iff.1 (h ▸ hle)) (maximalIdeal.isMaximal _).ne_top
    · exact IsLocalRing.eq_maximalIdeal h
  obtain ⟨e, he⟩ := completionQuotient_exists_ringEquiv L hL (maximalIdeal (Localization.AtPrime q))
    (maximalIdeal (Localization.AtPrime Q)) hmax
  let ψ' : AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) →+*
      AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q) :=
    e.toRingHom.comp (Ideal.Quotient.mk _)
  have hψ' : Function.Surjective ψ' := e.surjective.comp Ideal.Quotient.mk_surjective
  have hcomm : ψ'.comp (algebraMap S
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) =
      (algebraMap E (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
        (Localization.AtPrime Q))).comp ψ := by
    refine RingHom.ext fun s => ?_
    simp only [RingHom.comp_apply, ψ']
    rw [IsScalarTower.algebraMap_apply S (Localization.AtPrime q),
      IsScalarTower.algebraMap_apply E (Localization.AtPrime Q)]
    change e (Ideal.Quotient.mk _ _) = _
    rw [he, Localization.localRingHom_to_map]
  set y := Y.comap (algebraMap E (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
    (Localization.AtPrime Q))) with hy
  refine ⟨Y.comap ψ', inferInstance, ?_, ?_⟩
  · rw [hy, Ideal.comap_comap, hcomm, Ideal.comap_comap]
  have hker : RingHom.ker ψ' ≤ (y.comap ψ).map (algebraMap S
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) := by
    intro z hz
    have hz' : Ideal.Quotient.mk _ z = 0 := e.injective (by rw [map_zero]; exact hz)
    rw [Ideal.Quotient.eq_zero_iff_mem] at hz'
    refine Ideal.map_le_iff_le_comap.2 ?_ hz'
    refine hkL.trans ?_
    refine Ideal.map_le_iff_le_comap.2 fun s hs => ?_
    rw [Ideal.mem_comap, Ideal.mem_comap]
    show algebraMap (Localization.AtPrime q) (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))
      (algebraMap S (Localization.AtPrime q) s) ∈ _
    rw [← IsScalarTower.algebraMap_apply S (Localization.AtPrime q) (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))]
    refine Ideal.mem_map_of_mem _ ?_
    rw [Ideal.mem_comap, RingHom.mem_ker.1 hs]
    exact y.zero_mem
  have h2 : ((y.comap ψ).map (algebraMap S (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))).map ψ' =
      y.map (algebraMap E (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q))) := by
    rw [Ideal.map_map, hcomm, ← Ideal.map_map, Ideal.map_comap_of_surjective ψ hψ]
  obtain ⟨e₂, -⟩ := formalFibreTransfer_equiv' ψ' hψ' Y ((y.comap ψ).map (algebraMap S
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))) hker
    ((y.comap ψ).map (algebraMap S (Localization.AtPrime (Y.comap ψ'))))
    (y.map (algebraMap E (Localization.AtPrime Y)))
    (gRingPolynomialFibre_map_tower q (Y.comap ψ') (y.comap ψ))
    (by rw [h2]; exact gRingPolynomialFibre_map_tower Q Y y)
  exact ⟨e₂⟩

theorem gRingPolynomialFibre_completed {p : ℕ} [Fact p.Prime] {C E : Type u} [CommRing C]
    [IsLocalRing C] [IsNoetherianRing C] [IsAdicComplete (maximalIdeal C) C] [CharP C p]
    [CommRing E] [Algebra C E] [Algebra.FiniteType C E] (Q : Ideal E) [Q.IsPrime]
    (Y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))
    [Y.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Y ⧸
      (Y.comap (algebraMap E (AdicCompletion (maximalIdeal (Localization.AtPrime Q))
        (Localization.AtPrime Q)))).map (algebraMap E (Localization.AtPrime Y))) := by
  have : CharP (ResidueField C) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (residue C),
      CharP.cast_eq_zero C p, map_zero]
  obtain ⟨n, Φ, hΦ⟩ := gRingPolynomial_exists_surjective_mvPowerSeries (p := p) (D := C)
  obtain ⟨m, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType C E)
  let ψ : jacobianSeriesRing (ResidueField C) n m →+* E :=
    (g : MvPolynomial (Fin m) C →+* E).comp (MvPolynomial.map Φ)
  have hψ : Function.Surjective ψ := hg.comp (MvPolynomial.map_surjective Φ hΦ)
  obtain ⟨Y', _, hY', ⟨e⟩⟩ := gRingPolynomialFibre_transfer ψ hψ Q Y
  have := jacobianSeries_completedFibre (p := p) n m (Q.comap ψ) _ Y' hY'
  exact IsRegularLocalRing.of_ringEquiv e

private theorem gRingPolynomialFibre_localization {B T : Type*} [CommRing B] [IsDomain B] [CommRing T]
    [Algebra B T] (hW : IsRegularRing (TensorProduct B T (FractionRing B))) (y : Ideal T) [y.IsPrime]
    (hy : y.comap (algebraMap B T) = ⊥) : IsRegularLocalRing (Localization.AtPrime y) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid T (nonZeroDivisors B))
      (TensorProduct B T (FractionRing B)) :=
    IsLocalization.tensor (R := B) (S := T) (FractionRing B) (nonZeroDivisors B)
  have hdisj : Disjoint ((Algebra.algebraMapSubmonoid T (nonZeroDivisors B) : Submonoid T) :
      Set T) y := by
    rw [Set.disjoint_left]
    rintro _ ⟨b, hb, rfl⟩ hby
    have hb' : b ∈ y.comap (algebraMap B T) := hby
    rw [hy, Ideal.mem_bot] at hb'
    exact nonZeroDivisors.ne_zero hb hb'
  have : (y.map (algebraMap T (TensorProduct B T (FractionRing B)))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint
      (Algebra.algebraMapSubmonoid T (nonZeroDivisors B)) _ y ‹_› hdisj
  have hcomap : (y.map (algebraMap T (TensorProduct B T (FractionRing B)))).comap
      (algebraMap T (TensorProduct B T (FractionRing B))) = y :=
    IsLocalization.under_map_of_isPrime_disjoint
      (Algebra.algebraMapSubmonoid T (nonZeroDivisors B)) _ ‹_› hdisj
  have hloc := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (Algebra.algebraMapSubmonoid T (nonZeroDivisors B))
    (Localization.AtPrime (y.map (algebraMap T (TensorProduct B T (FractionRing B)))))
    (y.map (algebraMap T (TensorProduct B T (FractionRing B))))
  have hloc' : IsLocalization.AtPrime
      (Localization.AtPrime (y.map (algebraMap T (TensorProduct B T (FractionRing B))))) y := by
    convert hloc
    exact hcomap.symm
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv y.primeCompl
    (Localization.AtPrime (y.map (algebraMap T (TensorProduct B T (FractionRing B)))))
    (Localization.AtPrime y)).toRingEquiv

theorem gRingPolynomialFibre_generic_of {R : Type u} [CommRing R] [IsNoetherianRing R]
    (hG : IsGRing R) {B : Type u} [CommRing B] [IsDomain B] [Algebra R B] [Algebra.FiniteType R B]
    (x : Ideal R) [x.IsPrime] (hx : RingHom.ker (algebraMap R B) ≤ x)
    (hZ : ∀ (k S K : Type u) [Field k] [Algebra R k] [CommRing S] [Algebra k S] [IsNoetherianRing S]
      [Field K] [Algebra k K] [Algebra.EssFiniteType k K],
      (∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k'],
        IsRegularRing (TensorProduct k S k')) → IsRegularRing (TensorProduct k S K))
    (y : Ideal (TensorProduct R B (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x))))
    [y.IsPrime]
    (hy : y.comap (algebraMap B (TensorProduct R B (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)))) = ⊥) :
    IsRegularLocalRing (Localization.AtPrime y) := by
  classical

  have hunit : ∀ s : x.primeCompl, IsUnit (algebraMap R (FractionRing B) s) := by
    intro s
    rw [IsScalarTower.algebraMap_apply R B (FractionRing B)]
    refine Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).2 ?_)
    intro h0
    exact s.2 (hx (RingHom.mem_ker.2 h0))
  let φ : Localization.AtPrime x →+* FractionRing B :=
    IsLocalization.lift (M := x.primeCompl) (g := algebraMap R (FractionRing B)) hunit
  let : Algebra (Localization.AtPrime x) (FractionRing B) := φ.toAlgebra
  have : IsScalarTower R (Localization.AtPrime x) (FractionRing B) :=
    IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.lift_eq hunit r).symm

  set P : Ideal (Localization.AtPrime x) := RingHom.ker φ with hP
  have : P.IsPrime := RingHom.ker_isPrime φ
  have hP₂ : P.primeCompl ≤ (IsUnit.submonoid (FractionRing B)).comap φ := by
    intro a ha
    exact Ne.isUnit fun h0 => ha (RingHom.mem_ker.2 h0)
  let ψk : P.ResidueField →+* FractionRing B := Ideal.ResidueField.lift P φ le_rfl hP₂
  let : Algebra P.ResidueField (FractionRing B) := ψk.toAlgebra
  have : IsScalarTower (Localization.AtPrime x) P.ResidueField (FractionRing B) :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (Ideal.ResidueField.lift_algebraMap P φ le_rfl hP₂ a).symm
  let : Algebra R P.ResidueField :=
    ((algebraMap (Localization.AtPrime x) P.ResidueField).comp
      (algebraMap R (Localization.AtPrime x))).toAlgebra

  have : Algebra.EssFiniteType R (FractionRing B) := Algebra.EssFiniteType.comp R B (FractionRing B)
  have : Algebra.EssFiniteType (Localization.AtPrime x) (FractionRing B) :=
    Algebra.EssFiniteType.of_comp R _ _
  have : Algebra.EssFiniteType P.ResidueField (FractionRing B) :=
    Algebra.EssFiniteType.of_comp (Localization.AtPrime x) _ _

  have hC : IsRegularRing (TensorProduct (Localization.AtPrime x) (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)) P.ResidueField) := hG x P P.ResidueField
  have : IsNoetherianRing (TensorProduct (Localization.AtPrime x) P.ResidueField (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x))) :=
    isNoetherianRing_of_ringEquiv _
      (Algebra.TensorProduct.comm (Localization.AtPrime x) (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)) P.ResidueField).toRingEquiv
  have hS : ∀ (k' : Type u) [Field k'] [Algebra P.ResidueField k'] [FiniteDimensional P.ResidueField k'],
      IsRegularRing (TensorProduct P.ResidueField (TensorProduct (Localization.AtPrime x) P.ResidueField (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x))) k') := by
    intro k' _ _ _
    let : Algebra (Localization.AtPrime x) k' := ((algebraMap P.ResidueField k').comp
      (algebraMap (Localization.AtPrime x) P.ResidueField)).toAlgebra
    have : IsScalarTower (Localization.AtPrime x) P.ResidueField k' := IsScalarTower.of_algebraMap_eq' rfl
    have h := hG x P k'
    exact IsRegularRing.of_ringEquiv ((Algebra.TensorProduct.comm (Localization.AtPrime x) (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)) k').toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange (Localization.AtPrime x) P.ResidueField P.ResidueField k'
        (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x))).symm.toRingEquiv.trans
      (Algebra.TensorProduct.comm P.ResidueField k'
        (TensorProduct (Localization.AtPrime x) P.ResidueField (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)))).toRingEquiv))
  have hW := hZ P.ResidueField (TensorProduct (Localization.AtPrime x) P.ResidueField (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x))) (FractionRing B) hS
  have hW₁ : IsRegularRing (TensorProduct R (FractionRing B) (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x))) :=
    IsRegularRing.of_ringEquiv ((Algebra.TensorProduct.comm P.ResidueField
      (TensorProduct (Localization.AtPrime x) P.ResidueField (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x))) (FractionRing B)).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange (Localization.AtPrime x) P.ResidueField P.ResidueField (FractionRing B)
        (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x))).toRingEquiv.trans
      (IsLocalization.algebraTensorEquiv x.primeCompl (Localization.AtPrime x) (FractionRing B) (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x))).toRingEquiv))
  have hW₀ : IsRegularRing (TensorProduct B (TensorProduct R B (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x))) (FractionRing B)) :=
    IsRegularRing.of_ringEquiv ((Algebra.TensorProduct.cancelBaseChange R B B (FractionRing B)
      (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x))).symm.toRingEquiv.trans
      (Algebra.TensorProduct.comm B (FractionRing B) (TensorProduct R B (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)))).toRingEquiv)
  exact gRingPolynomialFibre_localization hW₀ y hy

theorem gRingPolynomialFibre_generic {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [IsNoetherianRing R] (hp : (p : R) = 0) (hG : IsGRing R) {B : Type u} [CommRing B] [IsDomain B]
    [Algebra R B] [Algebra.FiniteType R B] (x : Ideal R) [x.IsPrime]
    (hx : RingHom.ker (algebraMap R B) ≤ x)
    (y : Ideal (TensorProduct R B
      (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x))))
    [y.IsPrime]
    (hy : y.comap (algebraMap B (TensorProduct R B
      (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)))) = ⊥) :
    IsRegularLocalRing (Localization.AtPrime y) := by
  refine gRingPolynomialFibre_generic_of hG x hx ?_ y hy
  intro k S K _ _ _ _ _ _ _ _ hS
  have : CharP k p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (algebraMap R k), hp,
      map_zero]
  exact regularityField_finitelyGenerated (p := p) hS

end Excellent

end LargeCharacteristic

end
