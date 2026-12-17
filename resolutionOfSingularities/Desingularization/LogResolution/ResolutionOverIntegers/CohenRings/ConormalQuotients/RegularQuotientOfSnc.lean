import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ConormalQuotients.SymmetricAlgebraRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.QuotientByPartRegularSystem
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularDescentAlongFlat
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.StrictNormalCrossingsOfChart
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.RegularSystemOfParametersPolynomial
import Desingularization.RegularLocalRing.IntegrallyClosedOfQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RegularRingOfSncChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.SncQuotientRegularity
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

theorem prime_of_independent_mod_maximalIdeal_sq {R : Type u} [CommRing R] [IsRegularLocalRing R] (x : R) (hx : x ∈ maximalIdeal R)
    (hind : ∀ c : R, c * x ∈ maximalIdeal R ^ 2 → c ∈ maximalIdeal R) : Prime x := by
  have hP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters ![x] := by
    refine ⟨fun i => by fin_cases i; simpa using hx, fun c hc i => ?_⟩
    fin_cases i
    simpa using hind (c 0) (by simpa using hc)
  obtain ⟨hreg, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.regularQuotientOfPartRegularSystem R 1 ![x] hP
  have hdom := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (R ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange ![x])
  have hspan : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange ![x] = Ideal.span {x} := by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange]
  rw [hspan] at hdom
  have hx0 : x ≠ 0 := by
    intro h0
    have := hind 1 (by rw [h0, mul_zero]; exact zero_mem _)
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)
  exact (Ideal.span_singleton_prime hx0).1 ((Ideal.Quotient.isDomain_iff_prime _).1 hdom)

theorem isPartRegularSystemOfParameters_comp_injective {R : Type u} [CommRing R] [IsLocalRing R] {s n : ℕ} (x : Fin s → R)
    (hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters x) (f : Fin n → Fin s) (hf : Function.Injective f) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters (fun k => x (f k)) := by
  classical
  refine ⟨fun k => hx.1 _, fun c hc k => ?_⟩
  let c' : Fin s → R := fun l => ∑ k', if f k' = l then c k' else 0
  have hsum : ∑ l, c' l * x l = ∑ k', c k' * x (f k') := by
    simp only [c', Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have h1 := hx.2 c' (by rw [hsum]; exact hc) (f k)
  have h2 : c' (f k) = c k := by
    simp only [c']
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; rw [if_neg (fun h => hb (hf h))]
    · intro h; exact absurd (Finset.mem_univ k) h
  rwa [h2] at h1

theorem isRegularLocalRing_localization_quotient_span {A : Type u} [CommRing A] {r : ℕ} (X : Fin r → A) (α : Fin r → ℕ) (hα : ∀ i, 1 ≤ α i)
    (hX : ∀ i, (Ideal.span {X i}).IsPrime) (hdist : ∀ i i', Ideal.span {X i} = Ideal.span {X i'} → i = i')
    (I : Finset (Fin r)) (Q : Ideal A) [Q.IsPrime] (hIQ : ∀ i ∈ I, X i ∈ Q) (hsnc : IsSncAtPrime Q (∏ i, X i ^ α i)) :
    IsRegularLocalRing (Localization.AtPrime Q ⧸
      Ideal.span ((fun i => algebraMap A (Localization.AtPrime Q) (X i)) '' (I : Set (Fin r)))) := by
  classical
  obtain ⟨hreg, s, x, a, hx, ha, hspan⟩ := hsnc
  have hdom := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (Localization.AtPrime Q)
  have hx' := (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.RegularParametersOfPolynomialRing.isPartOfRegularSystemOfParameters_iff x).1 hx
  have hxp : ∀ l, Prime (x l) := fun l => prime_of_independent_mod_maximalIdeal_sq (x l) (hx'.1 l) (fun c hc => by
    have := hx'.2 (Pi.single l c) (by simpa [Pi.single_apply, ite_mul] using hc) l
    simpa using this)
  set alg := algebraMap A (Localization.AtPrime Q) with halg
  have hXle : ∀ i ∈ I, Ideal.span {X i} ≤ Q := fun i hi => by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hIQ i hi
  have hdisj : ∀ i ∈ I, Disjoint (Q.primeCompl : Set A) (Ideal.span {X i}) := fun i hi =>
    Set.disjoint_left.2 fun y hy hy' => hy (hXle i hi hy')
  have hmapX : ∀ i, Ideal.map alg (Ideal.span {X i}) = Ideal.span {alg (X i)} := fun i => by
    rw [Ideal.map_span, Set.image_singleton]
  have hcm : ∀ i ∈ I, Ideal.comap alg (Ideal.span {alg (X i)}) = Ideal.span {X i} := fun i hi => by
    rw [← hmapX]
    exact IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl _ (hX i) (hdisj i hi)
  have hprod : ∏ l, x l ^ a l ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l _
    exact pow_ne_zero _ (hxp l).ne_zero
  have hdvd : ∀ i, alg (X i) ∣ ∏ l, x l ^ a l := by
    intro i
    have h1 : alg (X i) ∣ alg (∏ i, X i ^ α i) := by
      simp only [map_prod, map_pow]
      exact (dvd_pow_self (alg (X i)) (Nat.one_le_iff_ne_zero.1 (hα i))).trans
        (Finset.dvd_prod_of_mem (fun j => alg (X j) ^ α j) (Finset.mem_univ i))
    have h2 : alg (∏ i, X i ^ α i) ∣ ∏ l, x l ^ a l := by
      rw [← Ideal.mem_span_singleton, hspan]; exact Ideal.mem_span_singleton_self _
    exact h1.trans h2
  have hXp : ∀ i ∈ I, Prime (alg (X i)) := by
    intro i hi
    have h0 : alg (X i) ≠ 0 := by
      intro h0
      have := hdvd i
      rw [h0, zero_dvd_iff] at this
      exact hprod this
    have hP : (Ideal.span {alg (X i)}).IsPrime := by
      rw [← hmapX]
      exact IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl _ _ (hX i) (hdisj i hi)
    exact (Ideal.span_singleton_prime h0).1 hP
  have hassoc : ∀ i : I, ∃ l, Associated (alg (X i)) (x l) := by
    intro ⟨i, hi⟩
    obtain ⟨l, -, hl⟩ := ((hXp i hi).dvd_finsetProd_iff _).1 (hdvd i)
    exact ⟨l, (hXp i hi).associated_of_dvd (hxp l) ((hXp i hi).dvd_of_dvd_pow hl)⟩
  choose lf hlf using hassoc
  have hlinj : Function.Injective lf := by
    intro ⟨i, hi⟩ ⟨i', hi'⟩ h
    have e1 : Associated (alg (X i)) (alg (X i')) := by
      have := hlf ⟨i', hi'⟩
      rw [← h] at this
      exact (hlf ⟨i, hi⟩).trans this.symm
    have e2 : Ideal.span {alg (X i)} = Ideal.span {alg (X i')} := Ideal.span_singleton_eq_span_singleton.2 e1
    have e3 := congrArg (Ideal.comap alg) e2
    rw [hcm i hi, hcm i' hi'] at e3
    exact Subtype.ext (hdist i i' e3)
  let eI : Fin I.card ≃ I := I.equivFin.symm
  let y : Fin I.card → Localization.AtPrime Q := fun k => x (lf (eI k))
  have hy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters y :=
    isPartRegularSystemOfParameters_comp_injective x ⟨hx'.1, hx'.2⟩ (fun k => lf (eI k)) (hlinj.comp eI.injective)
  have hyspan : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange y =
      Ideal.span ((fun i => alg (X i)) '' (I : Set (Fin r))) := by
    apply le_antisymm
    · rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      show x (lf (eI k)) ∈ _
      obtain ⟨u, hu⟩ := hlf (eI k)
      rw [← hu]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(eI k).1, (eI k).2, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      show alg (X i) ∈ _
      obtain ⟨u, hu⟩ := (hlf ⟨i, hi⟩).symm
      change x (lf ⟨i, hi⟩) * u = alg (X i) at hu
      rw [← hu]
      refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨eI.symm ⟨i, hi⟩, ?_⟩)
      simp [y]
  have := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.regularQuotientOfPartRegularSystem _ I.card y hy).1
  rwa [hyspan] at this

theorem isRegularRing_quotient_span_of_isSncAtPrime {A : Type u} [CommRing A] [IsNoetherianRing A] {r : ℕ} (X : Fin r → A) (α : Fin r → ℕ)
    (hα : ∀ i, 1 ≤ α i) (hX : ∀ i, (Ideal.span {X i}).IsPrime)
    (hdist : ∀ i i', Ideal.span {X i} = Ideal.span {X i'} → i = i')
    (hsnc : ∀ (Q : Ideal A) [Q.IsPrime], IsSncAtPrime Q (∏ i, X i ^ α i)) (I : Finset (Fin r)) :
    IsRegularRing (A ⧸ Ideal.span (X '' (I : Set (Fin r)))) := by
  classical
  rw [isRegularRing_iff]
  intro P' hP'
  obtain ⟨Q, hQp, hKQ, rfl⟩ : ∃ Q : Ideal A, Q.IsPrime ∧ Ideal.span (X '' (I : Set (Fin r))) ≤ Q ∧
      Q.map (Ideal.Quotient.mk (Ideal.span (X '' (I : Set (Fin r))))) = P' :=
    ⟨P'.comap (Ideal.Quotient.mk _), Ideal.comap_isPrime _ _, fun x hx => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact P'.zero_mem,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P'⟩
  have h := isRegularLocalRing_localization_quotient_span X α hα hX hdist I Q (fun i hi => hKQ (Ideal.subset_span ⟨i, hi, rfl⟩)) (hsnc Q)
  have hKmap : (Ideal.span (X '' (I : Set (Fin r)))).map (algebraMap A (Localization.AtPrime Q)) =
      Ideal.span ((fun i => algebraMap A (Localization.AtPrime Q) (X i)) '' (I : Set (Fin r))) := by
    rw [Ideal.map_span, Set.image_image]
  rw [← hKmap] at h
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisCoefficients.isRegularLocalRing_localization_quotient_iff _ Q hKQ).1 h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.SncQuotientRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe v

theorem regularQuotientOfStrictNormalCrossings (Λ : Type v) [CommRing Λ] [IsNoetherianRing Λ] : RegularQuotientOfStrictNormalCrossings Λ := by
  intro K _ _ _ AA₀ π r α X hch hsnc hπ hα hX hdist I _
  have : IsRegularRing AA₀ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.isRegularRingOfSncChart Λ K AA₀ π hch hsnc
  have hs := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.ringStrictNormalCrossingsOfChart Λ K AA₀ π (∏ i, X i ^ α i) hch hsnc (fun R hR => by rw [hπ R hR]; simp)
  exact SncQuotientRegularity.isRegularRing_quotient_span_of_isSncAtPrime X α hα hX hdist hs I

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity
