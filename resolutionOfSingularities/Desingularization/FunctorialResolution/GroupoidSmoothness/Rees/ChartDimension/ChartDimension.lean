import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.BireesAlgebra
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingBaseChange.FittingBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothBaseChange
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open Polynomial TensorProduct

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

section

variable {K : Type u} [CommRing K]

lemma algebraMap_away_idempotent_self {e : K} (he : IsIdempotentElem e) : algebraMap K (Localization.Away e) e = 1 := by
  have hu : IsUnit (algebraMap K (Localization.Away e) e) := IsLocalization.Away.algebraMap_isUnit e
  have hid : algebraMap K (Localization.Away e) e * algebraMap K (Localization.Away e) e =
      algebraMap K (Localization.Away e) e * 1 := by
    rw [← map_mul, he.eq, mul_one]
  exact hu.mul_left_cancel hid

lemma algebraMap_away_idempotent_surjective {e : K} (he : IsIdempotentElem e) (x : Localization.Away e) :
    ∃ y : K, algebraMap K (Localization.Away e) y = x := by
  obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers e) x
  refine ⟨y, ?_⟩
  simp only [map_pow, algebraMap_away_idempotent_self he, one_pow, mul_one] at hy
  exact hy.symm

lemma mul_eq_zero_of_algebraMap_away_idempotent {e : K} (he : IsIdempotentElem e) {y : K} (h : algebraMap K (Localization.Away e) y = 0) :
    e * y = 0 := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers e) _ y).mp h
  rcases n with _ | n
  · simp only [pow_zero, one_mul] at hn
    rw [hn, mul_zero]
  · have : e ^ (n + 1) = e := he.pow_succ_eq n
    simpa [this] using hn

variable {A : Type u} [CommRing A] [Algebra A K]

noncomputable def restrictData (Q : BigradedData A K) (e : K) : BigradedData A (Localization.Away e) where
  piece ν := (Q.piece ν).map (IsScalarTower.toAlgHom A K (Localization.Away e)).toLinearMap
  one_mem_piece := ⟨1, Q.one_mem_piece, by simp⟩
  mul_mem_piece ν ν' x y hx hy := by
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨x' * y', Q.mul_mem_piece ν ν' x' y' hx' hy', by simp⟩
  piece_step n n' := Submodule.map_mono (Q.piece_step n n')
  baseIdeal := Q.baseIdeal

lemma restrictData_piece (Q : BigradedData A K) (e : K) (ν : ℕ × ℕ) :
    ((restrictData Q e).piece ν : Set (Localization.Away e)) = algebraMap K (Localization.Away e) '' (Q.piece ν : Set K) := by
  simp [restrictData, Submodule.map_coe]

lemma restrictData_isRestriction (Q : BigradedData A K) (e : K) : IsRestriction Q e (restrictData Q e) :=
  ⟨rfl, restrictData_piece Q e⟩

lemma isIntegralOverIdeal_algebraMap {I : Ideal A} {y : K} (h : IsIntegralOverIdeal I y) :
    ∀ (L : Type u) [CommRing L] [Algebra A L] [Algebra K L] [IsScalarTower A K L], IsIntegralOverIdeal I (algebraMap K L y) := by
  intro L _ _ _ _
  obtain ⟨N, a, ha, heq⟩ := h
  refine ⟨N, a, ha, ?_⟩
  have := congrArg (algebraMap K L) heq
  simpa only [map_add, map_sum, map_mul, map_pow, map_zero, ← IsScalarTower.algebraMap_apply] using this

lemma exists_isIntegralOverIdeal_lift {e : K} (he : IsIdempotentElem e) {I : Ideal A} {x : Localization.Away e}
    (h : IsIntegralOverIdeal I x) : ∃ z : K, IsIntegralOverIdeal I z ∧ algebraMap K (Localization.Away e) z = x := by
  obtain ⟨y, rfl⟩ := algebraMap_away_idempotent_surjective he x
  obtain ⟨N, a, ha, heq⟩ := h
  set z := e * y with hz
  have hzy : algebraMap K (Localization.Away e) z = algebraMap K (Localization.Away e) y := by
    rw [hz, map_mul, algebraMap_away_idempotent_self he, one_mul]
  refine ⟨z, ?_, hzy⟩
  have h0 : algebraMap K (Localization.Away e) (z ^ (N + 1) + ∑ i ∈ Finset.range (N + 1), algebraMap A K (a (i + 1)) * z ^ (N - i)) = 0 := by
    simp only [map_add, map_sum, map_mul, map_pow, hzy, ← IsScalarTower.algebraMap_apply]
    exact heq
  have h1 := mul_eq_zero_of_algebraMap_away_idempotent he h0
  have h2 : z * (z ^ (N + 1) + ∑ i ∈ Finset.range (N + 1), algebraMap A K (a (i + 1)) * z ^ (N - i)) = 0 := by
    have : z * (z ^ (N + 1) + ∑ i ∈ Finset.range (N + 1), algebraMap A K (a (i + 1)) * z ^ (N - i)) =
        y * (e * (z ^ (N + 1) + ∑ i ∈ Finset.range (N + 1), algebraMap A K (a (i + 1)) * z ^ (N - i))) := by
      rw [hz]; ring
    rw [this, h1, mul_zero]
  refine ⟨N + 1, fun i => if i ≤ N + 1 then a i else 0, fun i => ?_, ?_⟩
  · show (if i ≤ N + 1 then a i else 0) ∈ I ^ i
    split_ifs
    · exact ha i
    · exact zero_mem _
  · rw [Finset.sum_range_succ]
    have e1 : ∀ i ∈ Finset.range (N + 1), algebraMap A K (if i + 1 ≤ N + 1 then a (i + 1) else 0) * z ^ (N + 1 - i) =
        z * (algebraMap A K (a (i + 1)) * z ^ (N - i)) := by
      intro i hi
      have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [if_pos (by omega), show N + 1 - i = (N - i) + 1 by omega, pow_succ]
      ring
    have e2 : (fun i => if i ≤ N + 1 then a i else 0) (N + 1 + 1) = 0 := if_neg (by omega)
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, e2, map_zero, zero_mul, add_zero,
      show z ^ (N + 1 + 1) = z * z ^ (N + 1) by ring, ← mul_add]
    exact h2

lemma restrictData_isReesData {Q : BigradedData A K} {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) {e : K}
    (he : IsIdempotentElem e) : IsReesData (restrictData Q e) 𝔠 IS := by
  refine ⟨hQ.1, fun ν => ?_⟩
  rw [restrictData_piece]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ (Q.piece ν : Set K) := hy
    rw [hQ.2 ν] at hy'
    exact isIntegralOverIdeal_algebraMap hy' (Localization.Away e)
  · intro hx
    obtain ⟨z, hz, rfl⟩ := exists_isIntegralOverIdeal_lift he hx
    refine ⟨z, ?_, rfl⟩
    show z ∈ (Q.piece ν : Set K)
    rw [hQ.2 ν]
    exact hz

end

section

def SmoothOfDimension (D : ℕ) (R S : Type u) [CommRing R] [CommRing S] (i : Algebra R S) : Prop :=
  Algebra.Smooth R S ∧ ∀ P : PrimeSpectrum S,
    Module.finrank P.asIdeal.ResidueField (TensorProduct S P.asIdeal.ResidueField (KaehlerDifferential R S)) = D

lemma finrank_kaehler_fibre_eq_rankAtStalk {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    (P : PrimeSpectrum S) :
    Module.finrank P.asIdeal.ResidueField (TensorProduct S P.asIdeal.ResidueField (KaehlerDifferential R S)) =
      Module.rankAtStalk (KaehlerDifferential R S) P :=
  (Module.rankAtStalk_eq P).symm

lemma finrank_kaehler_fibre_etale {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T] [Algebra.Smooth R S] [Algebra.Smooth R T]
    (P : PrimeSpectrum T) :
    Module.finrank P.asIdeal.ResidueField (TensorProduct T P.asIdeal.ResidueField (KaehlerDifferential R T)) =
    Module.finrank (P.comap (algebraMap S T)).asIdeal.ResidueField
      (TensorProduct S (P.comap (algebraMap S T)).asIdeal.ResidueField (KaehlerDifferential R S)) := by
  rw [finrank_kaehler_fibre_eq_rankAtStalk, finrank_kaehler_fibre_eq_rankAtStalk]
  exact Module.rankAtStalk_isBaseChange (KaehlerDifferential.isBaseChange_of_formallyEtale R S T) P

lemma smoothOfDimension_of_etale {D : ℕ} {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (iRS : Algebra R S)
    (iRT : Algebra R T) [Algebra S T] [Algebra.Etale S T]
    (ht : ∀ r, algebraMap R T r = algebraMap S T (algebraMap R S r)) (h : SmoothOfDimension D R S iRS) :
    SmoothOfDimension D R T iRT := by
  haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq ht
  obtain ⟨hs, hr⟩ := h
  haveI : Algebra.Smooth R T := Algebra.Smooth.comp R S T
  refine ⟨this, fun P => ?_⟩
  rw [finrank_kaehler_fibre_etale (S := S) P]
  exact hr _

lemma smoothOfDimension_of_ringEquiv {D : ℕ} {R S S' : Type u} [CommRing R] [CommRing S] [CommRing S'] (i : Algebra R S)
    (i' : Algebra R S') (σ : S ≃+* S') (hσ : ∀ r, σ (algebraMap R S r) = algebraMap R S' r)
    (h : SmoothOfDimension D R S i) : SmoothOfDimension D R S' i' := by
  letI : Algebra S S' := σ.toRingHom.toAlgebra
  haveI : Algebra.Etale S S' :=
    Algebra.Etale.of_equiv (R := S) (A := S) (AlgEquiv.ofRingEquiv (f := σ) (fun _ => rfl))
  exact smoothOfDimension_of_etale i i' (fun r => (hσ r).symm) h

lemma smoothOfDimension_of_span {D : ℕ} {R S : Type u} [CommRing R] [CommRing S] (i : Algebra R S) (s : Set S)
    (hs : Ideal.span s = ⊤) (h : ∀ r ∈ s, SmoothOfDimension D R (Localization.Away r) inferInstance) : SmoothOfDimension D R S i := by
  have hsm : Algebra.Smooth R S := by
    rw [← RingHom.smooth_algebraMap]
    refine RingHom.Smooth.ofLocalizationSpanTarget (algebraMap R S) s hs fun r => ?_
    have := (h r.1 r.2).1
    rw [← RingHom.smooth_algebraMap, IsScalarTower.algebraMap_eq R S (Localization.Away (r : S))] at this
    exact this
  refine ⟨hsm, fun P => ?_⟩
  obtain ⟨r, hrs, hrP⟩ : ∃ r ∈ s, r ∉ P.asIdeal := by
    by_contra hc
    push_neg at hc
    have : Ideal.span s ≤ P.asIdeal := Ideal.span_le.2 hc
    rw [hs] at this
    exact P.isPrime.ne_top (top_le_iff.mp this)
  have hP : P ∈ Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away r))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
    exact hrP
  obtain ⟨P', rfl⟩ := hP
  haveI := (h r hrs).1
  rw [← finrank_kaehler_fibre_etale (T := Localization.Away r) P']
  exact (h r hrs).2 P'

noncomputable abbrev polynomialAlgebraOf {k S : Type u} [Field k] [CommRing S] (ι : k →+* S) (t : S) : Algebra k[X] S :=
  (Polynomial.eval₂RingHom ι t).toAlgebra

lemma smoothOfDimension_of_ringEquiv_polynomial {D : ℕ} {k S S' : Type u} [Field k] [CommRing S] [CommRing S'] (ι : k →+* S) (t : S)
    (ι' : k →+* S') (t' : S') (σ : S ≃+* S') (hι : ∀ c, σ (ι c) = ι' c) (ht : σ t = t')
    (h : SmoothOfDimension D k[X] S (polynomialAlgebraOf ι t)) : SmoothOfDimension D k[X] S' (polynomialAlgebraOf ι' t') := by
  refine smoothOfDimension_of_ringEquiv _ _ σ (fun p => ?_) h
  show (σ : S →+* S') (p.eval₂ ι t) = p.eval₂ ι' t'
  rw [Polynomial.hom_eval₂, RingEquiv.coe_toRingHom, ht]
  congr 1
  exact RingHom.ext hι

lemma smoothOfDimension_away {D : ℕ} {k S : Type u} [Field k] [CommRing S] (ι : k →+* S) (t : S) (r : S)
    (h : SmoothOfDimension D k[X] S (polynomialAlgebraOf ι t)) :
    SmoothOfDimension D k[X] (Localization.Away r) (polynomialAlgebraOf ((algebraMap S (Localization.Away r)).comp ι)
      (algebraMap S (Localization.Away r) t)) := by
  letI iS : Algebra k[X] S := polynomialAlgebraOf ι t
  letI iT : Algebra k[X] (Localization.Away r) := polynomialAlgebraOf ((algebraMap S (Localization.Away r)).comp ι)
      (algebraMap S (Localization.Away r) t)
  haveI : Algebra.Etale S (Localization.Away r) := Algebra.Etale.of_isLocalizationAway r
  refine smoothOfDimension_of_etale iS iT (fun p => ?_) h
  show Polynomial.eval₂ _ _ p = algebraMap S (Localization.Away r) (Polynomial.eval₂ ι t p)
  rw [Polynomial.hom_eval₂]

end

section

lemma smoothOfDimension_pushout {D l : ℕ} {k A B RA RB : Type u} [Field k] [CommRing A] [CommRing B] [CommRing RA]
    [CommRing RB] [Algebra A B] [Algebra A RA] [Algebra A RB] [Algebra B RB] [Algebra RA RB]
    [IsScalarTower A B RB] [IsScalarTower A RA RB] [Algebra.IsPushout A RA B RB] [Algebra.Smooth A B]
    (hfree : Module.Free B (KaehlerDifferential A B)) (hrank : Module.finrank B (KaehlerDifferential A B) = l)
    (iA : Algebra k[X] RA) (iB : Algebra k[X] RB)
    (ht : ∀ p, algebraMap k[X] RB p = algebraMap RA RB (algebraMap k[X] RA p))
    (h : SmoothOfDimension D k[X] RA iA) : SmoothOfDimension (D + l) k[X] RB iB := by
  haveI : IsScalarTower k[X] RA RB := IsScalarTower.of_algebraMap_eq ht
  obtain ⟨hs, hr⟩ := h
  haveI fs : Algebra.FormallySmooth RA RB :=
    Algebra.FormallySmooth.of_equiv (Algebra.IsPushout.equiv A RA B RB)
  haveI sm : Algebra.Smooth RA RB := Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv A RA B RB)
  haveI : Algebra.Smooth k[X] RB := Algebra.Smooth.comp k[X] RA RB
  refine ⟨this, fun P => ?_⟩
  haveI : Nontrivial RB := ⟨⟨0, 1, fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ P.asIdeal.zero_mem))⟩⟩
  haveI : Nontrivial B := (algebraMap B RB).domain_nontrivial
  haveI := hfree
  let bB : Module.Basis (Fin l) B (KaehlerDifferential A B) := Module.finBasisOfFinrankEq B _ hrank
  let bCh : Module.Basis (Fin l) RB (KaehlerDifferential RA RB) :=
    (bB.baseChange RB).map (KaehlerDifferential.tensorKaehlerEquiv A RA B RB)
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange k[X] RA RB) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k[X] RA RB x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  have hex : Function.Exact (KaehlerDifferential.mapBaseChange k[X] RA RB)
      (KaehlerDifferential.map k[X] RA RB RB) :=
    KaehlerDifferential.exact_mapBaseChange_map k[X] RA RB
  have hsurj : Function.Surjective (KaehlerDifferential.map k[X] RA RB RB) :=
    KaehlerDifferential.map_surjective k[X] RA RB
  haveI : Module.Free RB (KaehlerDifferential RA RB) := Module.Free.of_basis bCh
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property (KaehlerDifferential.map k[X] RA RB RB)
    LinearMap.id hsurj
  obtain ⟨e, -, -⟩ := (hex.splitSurjectiveEquiv hinj ⟨sec, hsec⟩)
  let e' : KaehlerDifferential k[X] RB ≃ₗ[RB] (RB ⊗[RA] KaehlerDifferential k[X] RA) × (Fin l → RB) :=
    e.trans (LinearEquiv.prodCongr (LinearEquiv.refl _ _) bCh.equivFun)
  have h1 : Module.rankAtStalk (KaehlerDifferential k[X] RB) P =
      Module.rankAtStalk (KaehlerDifferential k[X] RA) (P.comap (algebraMap RA RB)) + l := by
    rw [Module.rankAtStalk_eq_of_equiv e', Module.rankAtStalk_prod, Pi.add_apply,
      Module.rankAtStalk_baseChange]
    congr 1
    simp [Module.rankAtStalk_eq_finrank_of_free]
  rw [finrank_kaehler_fibre_eq_rankAtStalk, h1, ← finrank_kaehler_fibre_eq_rankAtStalk (R := k[X]) (S := RA), hr]

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma generator_congr (Q : BigradedData A K) {ν : ℕ × ℕ} {x y : K} (hx : x ∈ Q.piece ν) (hy : y ∈ Q.piece ν) (h : x = y) :
    Q.generator hx = Q.generator hy := by
  subst h; rfl

lemma generator_mul (Q : BigradedData A K) {ν ν' μ : ℕ × ℕ} {x y : K} (hx : x ∈ Q.piece ν) (hy : y ∈ Q.piece ν')
    (hxy : x * y ∈ Q.piece μ) (hμ : ν + ν' = μ) : Q.generator hxy = Q.generator hx * Q.generator hy := by
  subst hμ
  apply Subtype.ext
  simp [BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_mul_single]

lemma mul_idempotent_mem_piece (Q : BigradedData A K) {ν : ℕ × ℕ} {x e : K} (hx : x ∈ Q.piece ν) (he : e ∈ Q.piece 0) : x * e ∈ Q.piece ν := by
  simpa using Q.mul_mem_piece ν 0 x e hx he

noncomputable def chartElement (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : Q.bigradedAlgebra :=
  Q.generator h₁ * Q.generator h₂ * (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁)

lemma algebraMap_bigradedAlgebra_localization (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (x : Q.bigradedAlgebra) :
    algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter h₁ h₂)) x =
      algebraMap (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)) (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) x) := rfl

lemma isScalarTower_chart (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    @IsScalarTower Q.bigradedAlgebra (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)) Algebra.toSMul Algebra.toSMul
      Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem isLocalization_away_chartElement (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    IsLocalization.Away (chartElement Q h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)) := by
  have hu : IsUnit (IsLocalization.Away.invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) :=
    IsUnit.of_mul_eq_one_right _ (IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂))
  have hT : Associated (Q.chartParameter h₁ h₂)
      (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁)) :=
    (associated_mul_unit_right _ _ hu).symm
  haveI : IsLocalization.Away (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁))
      (Localization.Away (Q.chartParameter h₁ h₂)) := IsLocalization.Away.of_associated hT
  haveI := isScalarTower_chart Q h₁ h₂
  exact IsLocalization.Away.mul' (Q.Chart h₁ h₂) _ _ _

noncomputable abbrev chartCoordinate (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : Localization.Away (Q.chartParameter h₁ h₂) :=
  algebraMap (Q.Chart h₁ h₂) _ (Q.chartParameter h₁ h₂)

lemma chartCoordinate_mul (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    chartCoordinate Q h₁ h₂ * algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter h₁ h₂)) (Q.generator h₁ * Q.generator h₂) =
      algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter h₁ h₂)) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) := by
  rw [algebraMap_bigradedAlgebra_localization, algebraMap_bigradedAlgebra_localization, ← map_mul]
  congr 1
  rw [BigradedData.chartParameter, mul_assoc, mul_comm (IsLocalization.Away.invSelf _) _, IsLocalization.Away.mul_invSelf,
    mul_one]

lemma isUnit_chartCoordinate (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : IsUnit (chartCoordinate Q h₁ h₂) :=
  IsLocalization.Away.algebraMap_isUnit _

lemma isUnit_generator_mul_generator (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    IsUnit (algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter h₁ h₂)) (Q.generator h₁ * Q.generator h₂)) := by
  rw [algebraMap_bigradedAlgebra_localization]
  exact (IsLocalization.Away.algebraMap_isUnit (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)).map _

noncomputable def chartScalars (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : k →+* Localization.Away (Q.chartParameter h₁ h₂) :=
  (algebraMap (Q.Chart h₁ h₂) _).comp ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A))

lemma chartScalars_apply (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (c : k) :
    chartScalars k Q h₁ h₂ c = algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) := by
  simp only [chartScalars, RingHom.comp_apply]
  rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂),
    ← algebraMap_bigradedAlgebra_localization]

lemma hasRelativeDimension_iff (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) (D : ℕ) :
    HasRelativeDimension k Q D ↔ ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      SmoothOfDimension D k[X] (Localization.Away (Q.chartParameter h₁ h₂)) (polynomialAlgebraOf (chartScalars k Q h₁ h₂) (chartCoordinate Q h₁ h₂)) := by
  refine forall_congr' fun n => forall_congr' fun n' => forall_congr' fun m₁ => forall_congr' fun m₂ =>
    forall_congr' fun h₁ => forall_congr' fun h₂ => ?_
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI := Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  have key : ∀ p : k[X], algebraMap k[X] (Localization.Away (Q.chartParameter h₁ h₂)) p =
      Polynomial.eval₂ (chartScalars k Q h₁ h₂) (chartCoordinate Q h₁ h₂) p := by
    intro p
    show algebraMap (Q.Chart h₁ h₂) _ (Polynomial.eval₂ (algebraMap k (Q.Chart h₁ h₂)) (Q.chartParameter h₁ h₂) p) = _
    exact Polynomial.hom_eval₂ p _ _ _
  constructor
  · intro h
    exact smoothOfDimension_of_ringEquiv inferInstance _ (RingEquiv.refl _) key h
  · intro h
    exact smoothOfDimension_of_ringEquiv (polynomialAlgebraOf (chartScalars k Q h₁ h₂) (chartCoordinate Q h₁ h₂)) inferInstance (RingEquiv.refl _) (fun p => (key p).symm) h

end

section

lemma mul_eq_of_mul_eq_of_isUnit {R : Type u} [CommRing R] {t α β α' β' : R} (hβ : IsUnit β) (ht : t * β = α)
    (h : α * β' = α' * β) : t * β' = α' := by
  apply hβ.mul_left_cancel
  calc β * (t * β') = (t * β) * β' := by ring
    _ = α * β' := by rw [ht]
    _ = α' * β := h
    _ = β * α' := by ring

lemma smoothOfDimension_transfer {D : ℕ} {k R S S' : Type u} [Field k] [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra R S'] (a : R) [IsLocalization.Away a S] [IsLocalization.Away a S']
    (ι₀ : k →+* R) (ι : k →+* S) (ι' : k →+* S') (hι : ∀ c, ι c = algebraMap R S (ι₀ c))
    (hι' : ∀ c, ι' c = algebraMap R S' (ι₀ c)) (t : S) (t' : S') (α β α' β' : R)
    (ht : t * algebraMap R S β = algebraMap R S α) (ht' : t' * algebraMap R S' β' = algebraMap R S' α')
    (hβ : IsUnit (algebraMap R S β)) (hβ' : IsUnit (algebraMap R S' β')) (hαβ : α * β' = α' * β)
    (h : SmoothOfDimension D k[X] S (polynomialAlgebraOf ι t)) : SmoothOfDimension D k[X] S' (polynomialAlgebraOf ι' t') := by
  let σ : S ≃ₐ[R] S' := IsLocalization.algEquiv (Submonoid.powers a) S S'
  refine smoothOfDimension_of_ringEquiv_polynomial ι t ι' t' σ.toRingEquiv (fun c => ?_) ?_ h
  · show σ (ι c) = ι' c
    rw [hι, hι', σ.commutes]
  · show σ t = t'
    have h1 : σ t * algebraMap R S' β = algebraMap R S' α := by
      rw [← σ.commutes, ← σ.commutes, ← map_mul, ht]
    have hu : IsUnit (algebraMap R S' β) := by
      rw [← σ.commutes]; exact hβ.map σ
    have h2 : σ t * algebraMap R S' β' = algebraMap R S' α' :=
      mul_eq_of_mul_eq_of_isUnit hu h1 (by rw [← map_mul, ← map_mul, hαβ])
    exact hβ'.mul_right_cancel (h2.trans ht'.symm)

lemma isLocalization_away_of_surjective {R R' S : Type u} [CommRing R] [CommRing R'] [CommRing S] [Algebra R' S] [Algebra R S]
    (π : R →+* R') (hπ : Function.Surjective π) (hS : ∀ r, algebraMap R S r = algebraMap R' S (π r))
    (a : R) [IsLocalization.Away (π a) S] (hker : ∀ r, π r = 0 → a * r = 0) :
    IsLocalization.Away a S := by
  refine IsLocalization.Away.mk a ?_ (fun z => ?_) (fun x y h => ?_)
  · rw [hS]; exact IsLocalization.Away.algebraMap_isUnit (π a)
  · obtain ⟨n, b', hb⟩ := IsLocalization.Away.surj (π a) z
    obtain ⟨b, rfl⟩ := hπ b'
    exact ⟨n, b, by rw [hS, hS]; exact hb⟩
  · rw [hS, hS] at h
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (π a) h
    refine ⟨n + 1, ?_⟩
    have : π (a ^ n * (x - y)) = 0 := by rw [map_mul, map_sub, map_pow, mul_sub, hn, sub_self]
    have h2 := hker _ this
    linear_combination h2

end

section

variable {A K A' L : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing A'] [CommRing L] [Algebra A' L]

lemma mapRingHom_mem_bigradedAlgebra (Q : BigradedData A K) (Q' : BigradedData A' L) (α : A →+* A') (ρ : K →+* L)
    (hα : ∀ a, ρ (algebraMap A K a) = algebraMap A' L (α a))
    (hM : ∀ ν x, x ∈ Q.piece ν → ρ x ∈ Q'.piece ν) (s : Q.bigradedAlgebra) :
    AddMonoidAlgebra.mapRingHom (ℕ × ℕ) ρ (s : AddMonoidAlgebra K (ℕ × ℕ)) ∈ Q'.bigradedAlgebra := by
  obtain ⟨s, hs⟩ := s
  induction hs using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨ν, x, hx, rfl⟩ := hf
    simp only [bigradedMonomial, AddMonoidAlgebra.mapRingHom_single]
    exact Q'.bigradedMonomial_mem (hM ν x hx)
  | algebraMap a =>
    show AddMonoidAlgebra.mapRingHom (ℕ × ℕ) ρ (algebraMap A (AddMonoidAlgebra K (ℕ × ℕ)) a) ∈ Q'.bigradedAlgebra
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.mapRingHom_single, hα]
    exact Q'.bigradedAlgebra.algebraMap_mem (α a)
  | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
  | mul f g _ _ hf hg => rw [map_mul]; exact mul_mem hf hg

noncomputable def mapBigradedAlgebra (Q : BigradedData A K) (Q' : BigradedData A' L) (α : A →+* A') (ρ : K →+* L)
    (hα : ∀ a, ρ (algebraMap A K a) = algebraMap A' L (α a))
    (hM : ∀ ν x, x ∈ Q.piece ν → ρ x ∈ Q'.piece ν) : Q.bigradedAlgebra →+* Q'.bigradedAlgebra :=
  ((AddMonoidAlgebra.mapRingHom (ℕ × ℕ) ρ).comp (Q.bigradedAlgebra.val : Q.bigradedAlgebra →ₐ[A] _).toRingHom).codRestrict Q'.bigradedAlgebra
    (mapRingHom_mem_bigradedAlgebra Q Q' α ρ hα hM)

variable {Q : BigradedData A K} {Q' : BigradedData A' L} {α : A →+* A'} {ρ : K →+* L}
  {hα : ∀ a, ρ (algebraMap A K a) = algebraMap A' L (α a)} {hM : ∀ ν x, x ∈ Q.piece ν → ρ x ∈ Q'.piece ν}

lemma coe_mapBigradedAlgebra (s : Q.bigradedAlgebra) :
    (mapBigradedAlgebra Q Q' α ρ hα hM s : AddMonoidAlgebra L (ℕ × ℕ)) = AddMonoidAlgebra.mapRingHom (ℕ × ℕ) ρ s := rfl

lemma mapBigradedAlgebra_generator {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) (hx' : ρ x ∈ Q'.piece ν) :
    mapBigradedAlgebra Q Q' α ρ hα hM (Q.generator hx) = Q'.generator hx' := by
  apply Subtype.ext
  rw [coe_mapBigradedAlgebra]
  simp [BigradedData.generator, bigradedMonomial]

lemma mapBigradedAlgebra_algebraMap (a : A) : mapBigradedAlgebra Q Q' α ρ hα hM (algebraMap A Q.bigradedAlgebra a) = algebraMap A' Q'.bigradedAlgebra (α a) := by
  apply Subtype.ext
  rw [coe_mapBigradedAlgebra]
  show AddMonoidAlgebra.mapRingHom (ℕ × ℕ) ρ (algebraMap A (AddMonoidAlgebra K (ℕ × ℕ)) a) =
    algebraMap A' (AddMonoidAlgebra L (ℕ × ℕ)) (α a)
  rw [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Function.comp_apply,
    AddMonoidAlgebra.mapRingHom_single, hα]

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma restriction_maps_piece {Q : BigradedData A K} {e : K} {Qe : BigradedData A (Localization.Away e)} (hR : IsRestriction Q e Qe) :
    ∀ ν x, x ∈ Q.piece ν → algebraMap K (Localization.Away e) x ∈ Qe.piece ν := by
  intro ν x hx
  have : algebraMap K (Localization.Away e) x ∈ (Qe.piece ν : Set _) := by rw [hR.2 ν]; exact ⟨x, hx, rfl⟩
  exact this

noncomputable abbrev restrictBigradedAlgebra (Q : BigradedData A K) (e : K) (Qe : BigradedData A (Localization.Away e))
    (hR : IsRestriction Q e Qe) : Q.bigradedAlgebra →+* Qe.bigradedAlgebra :=
  mapBigradedAlgebra Q Qe (RingHom.id A) (algebraMap K (Localization.Away e))
    (fun a => (IsScalarTower.algebraMap_apply A K (Localization.Away e) a).symm) (restriction_maps_piece hR)

variable {Q : BigradedData A K} {e : K} {Qe : BigradedData A (Localization.Away e)}

lemma restrictBigradedAlgebra_surjective (hR : IsRestriction Q e Qe) : Function.Surjective (restrictBigradedAlgebra Q e Qe hR) := by
  rintro ⟨F, hF⟩
  suffices ∃ s : Q.bigradedAlgebra, (restrictBigradedAlgebra Q e Qe hR s : AddMonoidAlgebra _ (ℕ × ℕ)) = F by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, Subtype.ext hs⟩
  induction hF using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨ν, y, hy, rfl⟩ := hf
    have : y ∈ (Qe.piece ν : Set _) := hy
    rw [hR.2 ν] at this
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨Q.generator hx, by rw [mapBigradedAlgebra_generator hx hy]; rfl⟩
  | algebraMap a => exact ⟨algebraMap A Q.bigradedAlgebra a, by rw [mapBigradedAlgebra_algebraMap]; rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨s, hs⟩ := hf
    obtain ⟨t, ht⟩ := hg
    exact ⟨s + t, by rw [map_add, AddMemClass.coe_add, hs, ht]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨s, hs⟩ := hf
    obtain ⟨t, ht⟩ := hg
    exact ⟨s * t, by rw [map_mul, MulMemClass.coe_mul, hs, ht]⟩

lemma generator_mul_eq_zero_of_restrict_eq_zero (he0 : e ∈ Q.piece 0) (he : IsIdempotentElem e) (hR : IsRestriction Q e Qe) (s : Q.bigradedAlgebra)
    (hs : restrictBigradedAlgebra Q e Qe hR s = 0) : Q.generator he0 * s = 0 := by
  apply Subtype.ext
  have h0 : AddMonoidAlgebra.mapRingHom (ℕ × ℕ) (algebraMap K (Localization.Away e))
      (s : AddMonoidAlgebra K (ℕ × ℕ)) = 0 := congrArg Subtype.val hs
  rw [MulMemClass.coe_mul, ZeroMemClass.coe_zero]
  ext ν
  have := congrArg (fun F => AddMonoidAlgebra.coeff F ν) h0
  simp only [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero] at this
  show AddMonoidAlgebra.coeff (AddMonoidAlgebra.single 0 e * (s : AddMonoidAlgebra K (ℕ × ℕ))) ν = _
  rw [AddMonoidAlgebra.coeff_single_zero_mul, AddMonoidAlgebra.coeff_zero]
  exact mul_eq_zero_of_algebraMap_away_idempotent he this

lemma restrictBigradedAlgebra_generator (he : IsIdempotentElem e) (hR : IsRestriction Q e Qe) {ν : ℕ × ℕ} {x : K}
    (hxe : x * e ∈ Q.piece ν) (hy : algebraMap K (Localization.Away e) x ∈ Qe.piece ν) :
    restrictBigradedAlgebra Q e Qe hR (Q.generator hxe) = Qe.generator hy := by
  rw [mapBigradedAlgebra_generator hxe (restriction_maps_piece hR _ _ hxe)]
  exact generator_congr _ _ _ (by rw [map_mul, algebraMap_away_idempotent_self he, mul_one])

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

noncomputable abbrev restrictionChartAlgebra (Q : BigradedData A K) (e : K) (Qe : BigradedData A (Localization.Away e))
    (hR : IsRestriction Q e Qe) {n n' : ℕ} {y₁ y₂ : Localization.Away e} (hy₁ : y₁ ∈ Qe.piece (n + 1, 0))
    (hy₂ : y₂ ∈ Qe.piece (0, n' + 1)) : Algebra Q.bigradedAlgebra (Localization.Away (Qe.chartParameter hy₁ hy₂)) :=
  ((algebraMap Qe.bigradedAlgebra (Localization.Away (Qe.chartParameter hy₁ hy₂))).comp (restrictBigradedAlgebra Q e Qe hR)).toAlgebra

lemma isLocalization_away_restriction (Q : BigradedData A K) {e : K} (he0 : e ∈ Q.piece 0) (he : IsIdempotentElem e)
    (Qe : BigradedData A (Localization.Away e)) (hR : IsRestriction Q e Qe)
    {n n' : ℕ} {x₁ x₂ : K} (hx₁ : x₁ ∈ Q.piece (n + 1, 0)) (hx₂ : x₂ ∈ Q.piece (0, n' + 1))
    (hy₁ : algebraMap K _ x₁ ∈ Qe.piece (n + 1, 0)) (hy₂ : algebraMap K _ x₂ ∈ Qe.piece (0, n' + 1)) :
    @IsLocalization.Away Q.bigradedAlgebra _ (chartElement Q (mul_idempotent_mem_piece Q hx₁ he0) (mul_idempotent_mem_piece Q hx₂ he0))
      (Localization.Away (Qe.chartParameter hy₁ hy₂)) _ (restrictionChartAlgebra Q e Qe hR hy₁ hy₂) := by
  letI := restrictionChartAlgebra Q e Qe hR hy₁ hy₂
  haveI := isLocalization_away_chartElement Qe hy₁ hy₂
  have hw : restrictBigradedAlgebra Q e Qe hR (chartElement Q (mul_idempotent_mem_piece Q hx₁ he0) (mul_idempotent_mem_piece Q hx₂ he0)) = chartElement Qe hy₁ hy₂ := by
    simp only [chartElement, map_mul]
    rw [restrictBigradedAlgebra_generator he hR (mul_idempotent_mem_piece Q hx₁ he0) hy₁, restrictBigradedAlgebra_generator he hR (mul_idempotent_mem_piece Q hx₂ he0) hy₂,
      restrictBigradedAlgebra_generator he hR (Q.piece_step 0 n' (mul_idempotent_mem_piece Q hx₂ he0)) (Qe.piece_step 0 n' hy₂)]
  haveI : IsLocalization.Away (restrictBigradedAlgebra Q e Qe hR (chartElement Q (mul_idempotent_mem_piece Q hx₁ he0) (mul_idempotent_mem_piece Q hx₂ he0)))
      (Localization.Away (Qe.chartParameter hy₁ hy₂)) := by rw [hw]; infer_instance
  refine isLocalization_away_of_surjective (restrictBigradedAlgebra Q e Qe hR) (restrictBigradedAlgebra_surjective hR) (fun r => rfl) _ (fun r hr => ?_)
  have h0 := generator_mul_eq_zero_of_restrict_eq_zero he0 he hR r hr
  have hsplit : Q.generator (mul_idempotent_mem_piece Q hx₁ he0) = Q.generator hx₁ * Q.generator he0 := generator_mul Q hx₁ he0 _ (add_zero _)
  have hw' : chartElement Q (mul_idempotent_mem_piece Q hx₁ he0) (mul_idempotent_mem_piece Q hx₂ he0) = (Q.generator hx₁ * Q.generator (mul_idempotent_mem_piece Q hx₂ he0) *
      (Q.generator (Q.piece_step 0 n' (mul_idempotent_mem_piece Q hx₂ he0)) * Q.generator (mul_idempotent_mem_piece Q hx₁ he0))) * Q.generator he0 := by
    rw [chartElement]; nth_rewrite 1 [hsplit]; ring
  rw [hw', mul_assoc, h0, mul_zero]

lemma smoothOfDimension_restriction_iff (k : Type u) [Field k] [Algebra k A] {D : ℕ} (Q : BigradedData A K) {e : K} (he0 : e ∈ Q.piece 0)
    (he : IsIdempotentElem e) (Qe : BigradedData A (Localization.Away e)) (hR : IsRestriction Q e Qe)
    {n n' : ℕ} {x₁ x₂ : K} (hx₁ : x₁ ∈ Q.piece (n + 1, 0)) (hx₂ : x₂ ∈ Q.piece (0, n' + 1))
    (hy₁ : algebraMap K _ x₁ ∈ Qe.piece (n + 1, 0)) (hy₂ : algebraMap K _ x₂ ∈ Qe.piece (0, n' + 1)) :
    SmoothOfDimension D k[X] (Localization.Away (Q.chartParameter (mul_idempotent_mem_piece Q hx₁ he0) (mul_idempotent_mem_piece Q hx₂ he0)))
        (polynomialAlgebraOf (chartScalars k Q (mul_idempotent_mem_piece Q hx₁ he0) (mul_idempotent_mem_piece Q hx₂ he0)) (chartCoordinate Q (mul_idempotent_mem_piece Q hx₁ he0) (mul_idempotent_mem_piece Q hx₂ he0))) ↔
      SmoothOfDimension D k[X] (Localization.Away (Qe.chartParameter hy₁ hy₂)) (polynomialAlgebraOf (chartScalars k Qe hy₁ hy₂) (chartCoordinate Qe hy₁ hy₂)) := by
  letI := restrictionChartAlgebra Q e Qe hR hy₁ hy₂
  haveI := isLocalization_away_restriction Q he0 he Qe hR hx₁ hx₂ hy₁ hy₂
  haveI := isLocalization_away_chartElement Q (mul_idempotent_mem_piece Q hx₁ he0) (mul_idempotent_mem_piece Q hx₂ he0)
  have hres : ∀ s : Q.bigradedAlgebra, algebraMap Q.bigradedAlgebra (Localization.Away (Qe.chartParameter hy₁ hy₂)) s =
      algebraMap Qe.bigradedAlgebra _ (restrictBigradedAlgebra Q e Qe hR s) := fun s => rfl
  have hβ' : restrictBigradedAlgebra Q e Qe hR (Q.generator (mul_idempotent_mem_piece Q hx₁ he0) * Q.generator (mul_idempotent_mem_piece Q hx₂ he0)) = Qe.generator hy₁ * Qe.generator hy₂ := by
    rw [map_mul, restrictBigradedAlgebra_generator he hR (mul_idempotent_mem_piece Q hx₁ he0) hy₁, restrictBigradedAlgebra_generator he hR (mul_idempotent_mem_piece Q hx₂ he0) hy₂]
  have hα' : restrictBigradedAlgebra Q e Qe hR (Q.generator (Q.piece_step 0 n' (mul_idempotent_mem_piece Q hx₂ he0)) * Q.generator (mul_idempotent_mem_piece Q hx₁ he0)) =
      Qe.generator (Qe.piece_step 0 n' hy₂) * Qe.generator hy₁ := by
    rw [map_mul, restrictBigradedAlgebra_generator he hR (Q.piece_step 0 n' (mul_idempotent_mem_piece Q hx₂ he0)) (Qe.piece_step 0 n' hy₂), restrictBigradedAlgebra_generator he hR (mul_idempotent_mem_piece Q hx₁ he0) hy₁]
  have hι' : ∀ c : k, chartScalars k Qe hy₁ hy₂ c = algebraMap Q.bigradedAlgebra (Localization.Away (Qe.chartParameter hy₁ hy₂))
      (((algebraMap A Q.bigradedAlgebra).comp (algebraMap k A)) c) := by
    intro c
    rw [chartScalars_apply, RingHom.comp_apply, hres, mapBigradedAlgebra_algebraMap, RingHom.id_apply]
  have hι : ∀ c : k, chartScalars k Q (mul_idempotent_mem_piece Q hx₁ he0) (mul_idempotent_mem_piece Q hx₂ he0) c =
      algebraMap Q.bigradedAlgebra _ (((algebraMap A Q.bigradedAlgebra).comp (algebraMap k A)) c) :=
    fun c => chartScalars_apply k Q _ _ c
  have ht' : chartCoordinate Qe hy₁ hy₂ * algebraMap Q.bigradedAlgebra (Localization.Away (Qe.chartParameter hy₁ hy₂))
      (Q.generator (mul_idempotent_mem_piece Q hx₁ he0) * Q.generator (mul_idempotent_mem_piece Q hx₂ he0)) =
      algebraMap Q.bigradedAlgebra _ (Q.generator (Q.piece_step 0 n' (mul_idempotent_mem_piece Q hx₂ he0)) * Q.generator (mul_idempotent_mem_piece Q hx₁ he0)) := by
    rw [hres, hres, hβ', hα']; exact chartCoordinate_mul Qe hy₁ hy₂
  have hu' : IsUnit (algebraMap Q.bigradedAlgebra (Localization.Away (Qe.chartParameter hy₁ hy₂))
      (Q.generator (mul_idempotent_mem_piece Q hx₁ he0) * Q.generator (mul_idempotent_mem_piece Q hx₂ he0))) := by
    rw [hres, hβ']; exact isUnit_generator_mul_generator Qe hy₁ hy₂
  constructor
  · intro h
    exact smoothOfDimension_transfer (chartElement Q (mul_idempotent_mem_piece Q hx₁ he0) (mul_idempotent_mem_piece Q hx₂ he0)) _ _ _ hι hι' _ _ _ _ _ _
      (chartCoordinate_mul Q _ _) ht' (isUnit_generator_mul_generator Q _ _) hu' rfl h
  · intro h
    exact smoothOfDimension_transfer (chartElement Q (mul_idempotent_mem_piece Q hx₁ he0) (mul_idempotent_mem_piece Q hx₂ he0)) _ _ _ hι' hι _ _ _ _ _ _
      ht' (chartCoordinate_mul Q _ _) hu' (isUnit_generator_mul_generator Q _ _) rfl h

end

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  [Algebra A B]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
lemma smoothOfDimension_baseChange (k : Type u) [Field k] [Algebra k A] [Algebra k B] [IsScalarTower k A B] [Algebra.Smooth A B]
    {D l : ℕ} (hfree : Module.Free B (KaehlerDifferential A B))
    (hrank : Module.finrank B (KaehlerDifferential A B) = l) (φK : K →+* KB)
    (hα : ∀ a, φK (algebraMap A K a) = algebraMap B KB (algebraMap A B a))
    (Q : BigradedData A K) (QB : BigradedData B KB) (hM : ∀ ν x, x ∈ Q.piece ν → φK x ∈ QB.piece ν)
    (Φ : TensorProduct A B Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra)
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
      ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap B KB b * φK x))
    {n n' : ℕ} {x₁ x₂ : K} (h₁ : x₁ ∈ Q.piece (n + 1, 0)) (h₂ : x₂ ∈ Q.piece (0, n' + 1))
    (h : SmoothOfDimension D k[X] (Localization.Away (Q.chartParameter h₁ h₂)) (polynomialAlgebraOf (chartScalars k Q h₁ h₂) (chartCoordinate Q h₁ h₂))) :
    SmoothOfDimension (D + l) k[X] (Localization.Away (QB.chartParameter (hM _ _ h₁) (hM _ _ h₂)))
      (polynomialAlgebraOf (chartScalars k QB (hM _ _ h₁) (hM _ _ h₂)) (chartCoordinate QB (hM _ _ h₁) (hM _ _ h₂))) := by
  let g : Q.bigradedAlgebra →+* QB.bigradedAlgebra := mapBigradedAlgebra Q QB (algebraMap A B) φK hα hM
  have hΦg : ∀ s : Q.bigradedAlgebra, Φ (1 ⊗ₜ s) = g s := by
    rintro ⟨s, hs⟩
    induction hs using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨ν, x, hx, rfl⟩ := hy
      have e1 : (⟨bigradedMonomial ν x, Algebra.subset_adjoin ⟨ν, x, hx, rfl⟩⟩ : Q.bigradedAlgebra) = Q.generator hx := rfl
      rw [e1, mapBigradedAlgebra_generator hx (hM _ _ hx)]
      apply Subtype.ext
      rw [hΦ ν x hx 1, map_one, one_mul]
      rfl
    | algebraMap a =>
      have e1 : (⟨algebraMap A _ a, Subalgebra.algebraMap_mem _ a⟩ : Q.bigradedAlgebra) = algebraMap A Q.bigradedAlgebra a := rfl
      rw [e1, mapBigradedAlgebra_algebraMap]
      show Φ (Algebra.TensorProduct.includeRight (algebraMap A Q.bigradedAlgebra a)) = _
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A B (TensorProduct A B Q.bigradedAlgebra), AlgEquiv.commutes]
    | add x y hx hy ihx ihy =>
      have e1 : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ : Q.bigradedAlgebra) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [e1, TensorProduct.tmul_add, map_add, map_add, ihx, ihy]
    | mul x y hx hy ihx ihy =>
      have e1 : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ : Q.bigradedAlgebra) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [e1, map_mul, ← ihx, ← ihy, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hgalg : ∀ a, g (algebraMap A Q.bigradedAlgebra a) = algebraMap B QB.bigradedAlgebra (algebraMap A B a) :=
    fun a => mapBigradedAlgebra_algebraMap (Q := Q) (Q' := QB) (α := algebraMap A B) (ρ := φK) (hα := hα) (hM := hM) a
  letI iSS : Algebra Q.bigradedAlgebra QB.bigradedAlgebra := g.toAlgebra
  letI iASB : Algebra A QB.bigradedAlgebra := ((algebraMap B QB.bigradedAlgebra).comp (algebraMap A B)).toAlgebra
  haveI t1 : IsScalarTower A B QB.bigradedAlgebra := IsScalarTower.of_algebraMap_eq fun a => rfl
  haveI t2 : IsScalarTower A Q.bigradedAlgebra QB.bigradedAlgebra := IsScalarTower.of_algebraMap_eq fun a => (hgalg a).symm
  have hPB : Algebra.IsPushout A B Q.bigradedAlgebra QB.bigradedAlgebra := by
    rw [Algebra.isPushout_iff]
    exact IsBaseChange.of_equiv Φ.toLinearEquiv (fun x => hΦg x)
  haveI hPB' : Algebra.IsPushout A Q.bigradedAlgebra B QB.bigradedAlgebra := hPB.symm
  set h₁B := hM _ _ h₁
  set h₂B := hM _ _ h₂
  haveI hlA := isLocalization_away_chartElement Q h₁ h₂
  haveI hlB := isLocalization_away_chartElement QB h₁B h₂B
  have hgw : g (chartElement Q h₁ h₂) = chartElement QB h₁B h₂B := by
    simp only [chartElement, map_mul]
    rw [mapBigradedAlgebra_generator h₁ h₁B, mapBigradedAlgebra_generator h₂ h₂B, mapBigradedAlgebra_generator (Q.piece_step 0 n' h₂) (QB.piece_step 0 n' h₂B)]
  have hgβ : g (Q.generator h₁ * Q.generator h₂) = QB.generator h₁B * QB.generator h₂B := by
    rw [map_mul, mapBigradedAlgebra_generator h₁ h₁B, mapBigradedAlgebra_generator h₂ h₂B]
  have hgα : g (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) = QB.generator (QB.piece_step 0 n' h₂B) * QB.generator h₁B := by
    rw [map_mul, mapBigradedAlgebra_generator (Q.piece_step 0 n' h₂) (QB.piece_step 0 n' h₂B), mapBigradedAlgebra_generator h₁ h₁B]
  have hSRB : ∀ s : Q.bigradedAlgebra, algebraMap Q.bigradedAlgebra (Localization.Away (QB.chartParameter h₁B h₂B)) s =
      algebraMap QB.bigradedAlgebra (Localization.Away (QB.chartParameter h₁B h₂B)) (g s) := fun s => rfl
  have hunit : IsUnit (algebraMap Q.bigradedAlgebra (Localization.Away (QB.chartParameter h₁B h₂B)) (chartElement Q h₁ h₂)) := by
    rw [hSRB, hgw]; exact IsLocalization.Away.algebraMap_isUnit _
  letI iAB : Algebra (Localization.Away (Q.chartParameter h₁ h₂)) (Localization.Away (QB.chartParameter h₁B h₂B)) :=
    (IsLocalization.Away.lift (chartElement Q h₁ h₂) hunit).toAlgebra
  have hlift : ∀ s : Q.bigradedAlgebra, algebraMap (Localization.Away (Q.chartParameter h₁ h₂)) (Localization.Away (QB.chartParameter h₁B h₂B))
      (algebraMap Q.bigradedAlgebra _ s) = algebraMap Q.bigradedAlgebra (Localization.Away (QB.chartParameter h₁B h₂B)) s :=
    fun s => IsLocalization.Away.lift_eq _ hunit s
  haveI t3 : @IsScalarTower Q.bigradedAlgebra (Localization.Away (Q.chartParameter h₁ h₂)) (Localization.Away (QB.chartParameter h₁B h₂B))
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun s => (hlift s).symm
  haveI t3' : @IsScalarTower Q.bigradedAlgebra QB.bigradedAlgebra (Localization.Away (QB.chartParameter h₁B h₂B))
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun s => rfl
  haveI hloc : IsLocalization (Algebra.algebraMapSubmonoid QB.bigradedAlgebra (Submonoid.powers (chartElement Q h₁ h₂)))
      (Localization.Away (QB.chartParameter h₁B h₂B)) := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    show IsLocalization (Submonoid.powers (g (chartElement Q h₁ h₂))) _
    rw [hgw]; exact hlB
  haveI hPL : Algebra.IsPushout Q.bigradedAlgebra (Localization.Away (Q.chartParameter h₁ h₂)) QB.bigradedAlgebra
      (Localization.Away (QB.chartParameter h₁B h₂B)) :=
    (Algebra.isPushout_of_isLocalization (Submonoid.powers (chartElement Q h₁ h₂)) (Localization.Away (Q.chartParameter h₁ h₂))
      QB.bigradedAlgebra (Localization.Away (QB.chartParameter h₁B h₂B))).symm
  haveI t4 : IsScalarTower A B (Localization.Away (QB.chartParameter h₁B h₂B)) :=
    IsScalarTower.of_algebraMap_eq fun a => rfl
  haveI t5 : IsScalarTower A (Localization.Away (Q.chartParameter h₁ h₂)) (Localization.Away (QB.chartParameter h₁B h₂B)) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Localization.Away (Q.chartParameter h₁ h₂)), hlift, hSRB, hgalg]
      rfl
  haveI hP : Algebra.IsPushout A (Localization.Away (Q.chartParameter h₁ h₂)) B (Localization.Away (QB.chartParameter h₁B h₂B)) :=
    (Algebra.IsPushout.comp_iff A Q.bigradedAlgebra B (S' := QB.bigradedAlgebra) (T := Localization.Away (Q.chartParameter h₁ h₂))
      (T' := Localization.Away (QB.chartParameter h₁B h₂B))).mpr hPL
  refine smoothOfDimension_pushout hfree hrank _ _ (fun p => ?_) h
  have hι : ∀ c : k, algebraMap (Localization.Away (Q.chartParameter h₁ h₂)) (Localization.Away (QB.chartParameter h₁B h₂B))
      (chartScalars k Q h₁ h₂ c) = chartScalars k QB h₁B h₂B c := by
    intro c
    rw [chartScalars_apply, chartScalars_apply, hlift, hSRB, hgalg, ← IsScalarTower.algebraMap_apply k A B]
  have hβu : IsUnit (algebraMap QB.bigradedAlgebra (Localization.Away (QB.chartParameter h₁B h₂B)) (QB.generator h₁B * QB.generator h₂B)) :=
    isUnit_generator_mul_generator QB h₁B h₂B
  have hT : algebraMap (Localization.Away (Q.chartParameter h₁ h₂)) (Localization.Away (QB.chartParameter h₁B h₂B))
      (chartCoordinate Q h₁ h₂) = chartCoordinate QB h₁B h₂B := by
    have e1 : algebraMap QB.bigradedAlgebra (Localization.Away (QB.chartParameter h₁B h₂B)) (QB.generator h₁B * QB.generator h₂B) =
        algebraMap (Localization.Away (Q.chartParameter h₁ h₂)) (Localization.Away (QB.chartParameter h₁B h₂B))
          (algebraMap Q.bigradedAlgebra _ (Q.generator h₁ * Q.generator h₂)) := by rw [hlift, hSRB, hgβ]
    have e2 : algebraMap QB.bigradedAlgebra (Localization.Away (QB.chartParameter h₁B h₂B)) (QB.generator (QB.piece_step 0 n' h₂B) * QB.generator h₁B) =
        algebraMap (Localization.Away (Q.chartParameter h₁ h₂)) (Localization.Away (QB.chartParameter h₁B h₂B))
          (algebraMap Q.bigradedAlgebra _ (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁)) := by rw [hlift, hSRB, hgα]
    apply hβu.mul_right_cancel
    rw [chartCoordinate_mul QB h₁B h₂B, e1, e2, ← map_mul, chartCoordinate_mul Q h₁ h₂]
  show Polynomial.eval₂ (chartScalars k QB h₁B h₂B) (chartCoordinate QB h₁B h₂B) p =
    algebraMap (Localization.Away (Q.chartParameter h₁ h₂)) _ (Polynomial.eval₂ (chartScalars k Q h₁ h₂) (chartCoordinate Q h₁ h₂) p)
  rw [Polynomial.hom_eval₂, hT]
  congr 1
  exact (RingHom.ext hι).symm

end

section

lemma algebraMap_away_comp {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (r : S) (x : R) :
    algebraMap R (Localization.Away r) x = algebraMap S (Localization.Away r) (algebraMap R S x) := rfl

lemma smoothOfDimension_polynomial_of_span {D : ℕ} {k S : Type u} [Field k] [CommRing S] (ι : k →+* S) (t : S) (s : Set S)
    (hs : Ideal.span s = ⊤)
    (h : ∀ r ∈ s, SmoothOfDimension D k[X] (Localization.Away r)
      (polynomialAlgebraOf ((algebraMap S (Localization.Away r)).comp ι) (algebraMap S (Localization.Away r) t))) :
    SmoothOfDimension D k[X] S (polynomialAlgebraOf ι t) := by
  letI := polynomialAlgebraOf ι t
  refine smoothOfDimension_of_span _ s hs fun r hr => ?_
  refine smoothOfDimension_of_ringEquiv (polynomialAlgebraOf ((algebraMap S (Localization.Away r)).comp ι) (algebraMap S (Localization.Away r) t))
    inferInstance (RingEquiv.refl _) (fun p => ?_) (h r hr)
  show Polynomial.eval₂ _ _ p = algebraMap S (Localization.Away r) (Polynomial.eval₂ ι t p)
  exact (Polynomial.hom_eval₂ p ι _ t).symm

variable {B K : Type u} [CommRing B] [CommRing K] [Algebra B K]

lemma smoothOfDimension_localization_piece {D : ℕ} {k R₀ RG RZ : Type u} [Field k] [CommRing R₀] [CommRing RG] [CommRing RZ]
    [Algebra R₀ RG] [Algebra R₀ RZ] (wG wZ : R₀) [IsLocalization.Away wG RG] [IsLocalization.Away wZ RZ]
    (ι₀ : k →+* R₀) (ιG : k →+* RG) (ιZ : k →+* RZ) (hιG : ∀ c, ιG c = algebraMap R₀ RG (ι₀ c))
    (hιZ : ∀ c, ιZ c = algebraMap R₀ RZ (ι₀ c)) (tG : RG) (tZ : RZ) (αG βG αZ βZ : R₀)
    (htG : tG * algebraMap R₀ RG βG = algebraMap R₀ RG αG) (htZ : tZ * algebraMap R₀ RZ βZ = algebraMap R₀ RZ αZ)
    (huG : IsUnit (algebraMap R₀ RG βG)) (huZ : IsUnit (algebraMap R₀ RZ βZ)) (hαβ : αG * βZ = αZ * βG)
    (h : SmoothOfDimension D k[X] RG (polynomialAlgebraOf ιG tG)) :
    SmoothOfDimension D k[X] (Localization.Away (algebraMap R₀ RZ wG))
      (polynomialAlgebraOf ((algebraMap RZ (Localization.Away (algebraMap R₀ RZ wG))).comp ιZ)
        (algebraMap RZ (Localization.Away (algebraMap R₀ RZ wG)) tZ)) := by
  have hB := smoothOfDimension_away ιG tG (algebraMap R₀ RG wZ) h
  haveI : IsLocalization.Away (wZ * wG) (Localization.Away (algebraMap R₀ RG wZ)) := by
    rw [mul_comm]; infer_instance
  refine smoothOfDimension_transfer (wZ * wG) ι₀ _ _ (fun c => ?_) (fun c => ?_) _ _ αG βG αZ βZ ?_ ?_ ?_ ?_ hαβ hB
  · rw [RingHom.comp_apply, hιG]; rfl
  · rw [RingHom.comp_apply, hιZ]; rfl
  · rw [algebraMap_away_comp (R := R₀) (S := RG), algebraMap_away_comp (R := R₀) (S := RG), ← map_mul, htG]
  · rw [algebraMap_away_comp (R := R₀) (S := RZ), algebraMap_away_comp (R := R₀) (S := RZ), ← map_mul, htZ]
  · rw [algebraMap_away_comp (R := R₀) (S := RG)]; exact huG.map _
  · rw [algebraMap_away_comp (R := R₀) (S := RZ)]; exact huZ.map _

lemma chart_cross_identity (Q : BigradedData B K) {n n' : ℕ} {m₁ m₂ g₁ g₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (k₁ : g₁ ∈ Q.piece (n + 1, 0)) (k₂ : g₂ ∈ Q.piece (0, n' + 1)) :
    (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) * (Q.generator k₁ * Q.generator k₂) =
      (Q.generator (Q.piece_step 0 n' k₂) * Q.generator k₁) * (Q.generator h₁ * Q.generator h₂) := by
  apply Subtype.ext
  simp only [MulMemClass.coe_mul, BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_mul_single]
  congr 1
  ring

lemma generator_zero (Q : BigradedData B K) {ν : ℕ × ℕ} (h : (0 : K) ∈ Q.piece ν) : Q.generator h = 0 := by
  apply Subtype.ext
  simp [BigradedData.generator, bigradedMonomial]

lemma generator_add (Q : BigradedData B K) {ν : ℕ × ℕ} {a b : K} (ha : a ∈ Q.piece ν) (hb : b ∈ Q.piece ν) (hab : a + b ∈ Q.piece ν) :
    Q.generator hab = Q.generator ha + Q.generator hb := by
  apply Subtype.ext
  simp [BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_add]

lemma generator_smul (Q : BigradedData B K) {ν : ℕ × ℕ} (c : B) {a : K} (ha : a ∈ Q.piece ν) (hca : c • a ∈ Q.piece ν) :
    Q.generator hca = algebraMap B Q.bigradedAlgebra c * Q.generator ha := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul]
  show AddMonoidAlgebra.single ν (c • a) = algebraMap B (AddMonoidAlgebra K (ℕ × ℕ)) c * AddMonoidAlgebra.single ν a
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.single_mul_single, zero_add,
    Algebra.smul_def]

lemma generator_span_induction (Q : BigradedData B K) {ν : ℕ × ℕ} {G : Set K} (hG : G ⊆ Q.piece ν)
    (P : ∀ y : K, y ∈ Q.piece ν → Prop) (hmem : ∀ g (hg : g ∈ G), P g (hG hg))
    (h0 : ∀ h, P 0 h) (hadd : ∀ a b ha hb hab, P a ha → P b hb → P (a + b) hab)
    (hsmul : ∀ (c : B) a ha hca, P a ha → P (c • a) hca) :
    ∀ y (hy : y ∈ Submodule.span B G) (hy' : y ∈ Q.piece ν), P y hy' := by
  have hle : Submodule.span B G ≤ Q.piece ν := Submodule.span_le.2 hG
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => intro hy'; exact hmem x hx
  | zero => intro hy'; exact h0 hy'
  | add x y hx hy ihx ihy =>
    intro hy'
    exact hadd x y (hle hx) (hle hy) hy' (ihx (hle hx)) (ihy (hle hy))
  | smul c x hx ih =>
    intro hy'
    exact hsmul c x (hle hx) hy' (ih (hle hx))

lemma smoothOfDimension_of_span_cover (k : Type u) [Field k] [Algebra k B] {D : ℕ} (Q : BigradedData B K) {n n' : ℕ} (G₁ G₂ : Set K)
    (hG₁ : G₁ ⊆ Q.piece (n + 1, 0)) (hG₂ : G₂ ⊆ Q.piece (0, n' + 1))
    {z₁ z₂ : K} (hz₁ : z₁ ∈ Q.piece (n + 1, 0)) (hz₂ : z₂ ∈ Q.piece (0, n' + 1))
    (hs₁ : z₁ ∈ Submodule.span B G₁) (hs₂ : z₂ ∈ Submodule.span B G₂)
    (hg : ∀ g₁ (k₁ : g₁ ∈ G₁) g₂ (k₂ : g₂ ∈ G₂),
      SmoothOfDimension D k[X] (Localization.Away (Q.chartParameter (hG₁ k₁) (hG₂ k₂)))
        (polynomialAlgebraOf (chartScalars k Q (hG₁ k₁) (hG₂ k₂)) (chartCoordinate Q (hG₁ k₁) (hG₂ k₂)))) :
    SmoothOfDimension D k[X] (Localization.Away (Q.chartParameter hz₁ hz₂)) (polynomialAlgebraOf (chartScalars k Q hz₁ hz₂) (chartCoordinate Q hz₁ hz₂)) := by
  haveI := isLocalization_away_chartElement Q hz₁ hz₂
  let S₀ : Set (Localization.Away (Q.chartParameter hz₁ hz₂)) := {r | ∃ g₁ g₂, ∃ (k₁ : g₁ ∈ G₁) (k₂ : g₂ ∈ G₂),
    r = algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter hz₁ hz₂)) (Q.generator (hG₁ k₁) * Q.generator (hG₂ k₂))}
  have hI : Ideal.span S₀ = ⊤ := by
    have key : ∀ y₁ (hy₁ : y₁ ∈ Submodule.span B G₁) (hy₁' : y₁ ∈ Q.piece (n + 1, 0)),
        ∀ y₂ (hy₂ : y₂ ∈ Submodule.span B G₂) (hy₂' : y₂ ∈ Q.piece (0, n' + 1)),
        algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter hz₁ hz₂)) (Q.generator hy₁' * Q.generator hy₂') ∈ Ideal.span S₀ := by
      refine generator_span_induction Q hG₁ (fun y₁ hy₁' => ∀ y₂ (hy₂ : y₂ ∈ Submodule.span B G₂)
        (hy₂' : y₂ ∈ Q.piece (0, n' + 1)), algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter hz₁ hz₂)) (Q.generator hy₁' * Q.generator hy₂') ∈ Ideal.span S₀) ?_ ?_ ?_ ?_
      · intro g₁ k₁
        refine generator_span_induction Q hG₂ (fun y₂ hy₂' => algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter hz₁ hz₂)) (Q.generator (hG₁ k₁) * Q.generator hy₂') ∈
          Ideal.span S₀) ?_ ?_ ?_ ?_
        · intro g₂ k₂
          exact Ideal.subset_span ⟨g₁, g₂, k₁, k₂, rfl⟩
        · intro h
          rw [generator_zero, mul_zero, RingHom.map_zero]; exact zero_mem _
        · intro a b ha hb hab iha ihb
          rw [generator_add Q ha hb hab, mul_add, RingHom.map_add]; exact add_mem iha ihb
        · intro c a ha hca iha
          rw [generator_smul Q c ha hca, mul_left_comm, RingHom.map_mul]; exact Ideal.mul_mem_left _ _ iha
      · intro h y₂ _ hy₂'
        rw [generator_zero, zero_mul, RingHom.map_zero]; exact zero_mem _
      · intro a b ha hb hab iha ihb y₂ hy₂ hy₂'
        rw [generator_add Q ha hb hab, add_mul, RingHom.map_add]; exact add_mem (iha y₂ hy₂ hy₂') (ihb y₂ hy₂ hy₂')
      · intro c a ha hca iha y₂ hy₂ hy₂'
        rw [generator_smul Q c ha hca, mul_assoc, RingHom.map_mul]; exact Ideal.mul_mem_left _ _ (iha y₂ hy₂ hy₂')
    exact Ideal.eq_top_of_isUnit_mem _ (key z₁ hs₁ hz₁ z₂ hs₂ hz₂) (isUnit_generator_mul_generator Q hz₁ hz₂)
  let s : Set (Localization.Away (Q.chartParameter hz₁ hz₂)) := {r | ∃ g₁ g₂, ∃ (k₁ : g₁ ∈ G₁) (k₂ : g₂ ∈ G₂), r = algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter hz₁ hz₂)) (chartElement Q (hG₁ k₁) (hG₂ k₂))}
  have hwg : ∀ g₁ (k₁ : g₁ ∈ G₁) g₂ (k₂ : g₂ ∈ G₂), algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter hz₁ hz₂)) (chartElement Q (hG₁ k₁) (hG₂ k₂)) =
      chartCoordinate Q hz₁ hz₂ * (algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter hz₁ hz₂)) (Q.generator (hG₁ k₁) * Q.generator (hG₂ k₂))) ^ 2 := by
    intro g₁ k₁ g₂ k₂
    have h1 : chartCoordinate Q hz₁ hz₂ * algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter hz₁ hz₂)) (Q.generator (hG₁ k₁) * Q.generator (hG₂ k₂)) =
        algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter hz₁ hz₂)) (Q.generator (Q.piece_step 0 n' (hG₂ k₂)) * Q.generator (hG₁ k₁)) :=
      mul_eq_of_mul_eq_of_isUnit (isUnit_generator_mul_generator Q hz₁ hz₂) (chartCoordinate_mul Q hz₁ hz₂)
        (by rw [← RingHom.map_mul, ← RingHom.map_mul, chart_cross_identity Q hz₁ hz₂ (hG₁ k₁) (hG₂ k₂)])
    rw [chartElement, RingHom.map_mul, ← h1]; ring
  have hs : Ideal.span s = ⊤ := by
    have hsq := Ideal.span_pow_eq_top S₀ hI 2
    rw [eq_top_iff, ← hsq, Ideal.span_le]
    rintro _ ⟨_, ⟨g₁, g₂, k₁, k₂, rfl⟩, rfl⟩
    have hmem : algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter hz₁ hz₂)) (chartElement Q (hG₁ k₁) (hG₂ k₂)) ∈ Ideal.span s :=
      Ideal.subset_span ⟨g₁, g₂, k₁, k₂, rfl⟩
    rw [hwg g₁ k₁ g₂ k₂] at hmem
    obtain ⟨u, hu⟩ := isUnit_chartCoordinate Q hz₁ hz₂
    have : (algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter hz₁ hz₂)) (Q.generator (hG₁ k₁) * Q.generator (hG₂ k₂))) ^ 2 =
        (↑u⁻¹ : (Localization.Away (Q.chartParameter hz₁ hz₂))) * (chartCoordinate Q hz₁ hz₂ * (algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter hz₁ hz₂)) (Q.generator (hG₁ k₁) * Q.generator (hG₂ k₂))) ^ 2) := by
      rw [← mul_assoc, ← hu, Units.inv_mul, one_mul]
    show (fun x => x ^ 2) (algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter hz₁ hz₂)) (Q.generator (hG₁ k₁) * Q.generator (hG₂ k₂))) ∈ Ideal.span s
    simp only
    rw [this]
    exact Ideal.mul_mem_left _ _ hmem
  refine smoothOfDimension_polynomial_of_span _ _ s hs ?_
  rintro _ ⟨g₁, g₂, k₁, k₂, rfl⟩
  haveI := isLocalization_away_chartElement Q (hG₁ k₁) (hG₂ k₂)
  exact smoothOfDimension_localization_piece (chartElement Q (hG₁ k₁) (hG₂ k₂)) (chartElement Q hz₁ hz₂) ((algebraMap B Q.bigradedAlgebra).comp (algebraMap k B))
    _ _ (chartScalars_apply k Q (hG₁ k₁) (hG₂ k₂)) (chartScalars_apply k Q hz₁ hz₂) _ _ _ _ _ _
    (chartCoordinate_mul Q (hG₁ k₁) (hG₂ k₂)) (chartCoordinate_mul Q hz₁ hz₂) (isUnit_generator_mul_generator Q (hG₁ k₁) (hG₂ k₂)) (isUnit_generator_mul_generator Q hz₁ hz₂)
    (chart_cross_identity Q (hG₁ k₁) (hG₂ k₂) hz₁ hz₂) (hg g₁ k₁ g₂ k₂)

end

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  [Algebra A B]

lemma coeff_mem_piece_of_isReesData {Q : BigradedData A K} {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) (s : Q.bigradedAlgebra) (ν : ℕ × ℕ) :
    (s : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν ∈ Q.piece ν :=
  mem_gradedPiece_of_isIntegral_single hQ (isIntegral_single_coeff_of_isIntegral Q (isIntegral_algebraMap (R := Q.bigradedAlgebra) (x := s)) ν)

lemma baseChangeEquiv_one_tmul (φK : K →+* KB) (hα : ∀ a, φK (algebraMap A K a) = algebraMap B KB (algebraMap A B a))
    (Q : BigradedData A K) (QB : BigradedData B KB) (hM : ∀ ν x, x ∈ Q.piece ν → φK x ∈ QB.piece ν)
    (Φ : TensorProduct A B Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra)
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
      ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap B KB b * φK x)) (s : Q.bigradedAlgebra) :
    Φ (1 ⊗ₜ s) = mapBigradedAlgebra Q QB (algebraMap A B) φK hα hM s := by
  obtain ⟨s, hs⟩ := s
  induction hs using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨ν, x, hx, rfl⟩ := hy
    have e1 : (⟨bigradedMonomial ν x, Algebra.subset_adjoin ⟨ν, x, hx, rfl⟩⟩ : Q.bigradedAlgebra) = Q.generator hx := rfl
    rw [e1, mapBigradedAlgebra_generator hx (hM _ _ hx)]
    apply Subtype.ext
    rw [hΦ ν x hx 1, map_one, one_mul]
    rfl
  | algebraMap a =>
    have e1 : (⟨algebraMap A _ a, Subalgebra.algebraMap_mem _ a⟩ : Q.bigradedAlgebra) = algebraMap A Q.bigradedAlgebra a := rfl
    rw [e1, mapBigradedAlgebra_algebraMap]
    show Φ (Algebra.TensorProduct.includeRight (algebraMap A Q.bigradedAlgebra a)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A B (TensorProduct A B Q.bigradedAlgebra), AlgEquiv.commutes]
  | add x y hx hy ihx ihy =>
    have e1 : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ : Q.bigradedAlgebra) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e1, TensorProduct.tmul_add, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have e1 : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ : Q.bigradedAlgebra) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e1, map_mul, ← ihx, ← ihy, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

lemma mem_span_image_piece_of_baseChange (φK : K →+* KB) (hα : ∀ a, φK (algebraMap A K a) = algebraMap B KB (algebraMap A B a))
    {Q : BigradedData A K} {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) (QB : BigradedData B KB)
    (hM : ∀ ν x, x ∈ Q.piece ν → φK x ∈ QB.piece ν) (Φ : TensorProduct A B Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra)
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
      ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap B KB b * φK x)) {ν : ℕ × ℕ} {z : KB} (hz : z ∈ QB.piece ν) :
    z ∈ Submodule.span B (φK '' (Q.piece ν : Set K)) := by
  have hc : ∀ t : TensorProduct A B Q.bigradedAlgebra, ((Φ t : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)).coeff ν ∈
      Submodule.span B (φK '' (Q.piece ν : Set K)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero]; exact zero_mem _
    | tmul b s =>
      have e1 : b ⊗ₜ[A] s = b • ((1 : B) ⊗ₜ[A] s) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e1, map_smul, baseChangeEquiv_one_tmul φK hα Q QB hM Φ hΦ s, Subalgebra.coe_smul, AddMonoidAlgebra.coeff_smul,
        coe_mapBigradedAlgebra, Finsupp.smul_apply, AddMonoidAlgebra.coeff_mapRingHom]
      exact Submodule.smul_mem _ b (Submodule.subset_span ⟨_, coeff_mem_piece_of_isReesData hQ s ν, rfl⟩)
    | add x y hx hy => rw [map_add, AddMemClass.coe_add, AddMonoidAlgebra.coeff_add]; exact add_mem hx hy
  obtain ⟨t, ht⟩ := Φ.surjective (QB.generator hz)
  have := hc t
  rw [ht] at this
  simpa [BigradedData.generator, bigradedMonomial] using this

end

section

theorem relativeDimensionCanonical : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimensionCanonical.{u} := by
  intro k _ _ A K B KB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l hfree hrank φK hφK 𝔞 IS a b _ _ _ Q QB hQ hQB D e he0 he
    hyp _ QBe hRB
  have hα : ∀ x, φK (algebraMap A K x) = algebraMap B KB (algebraMap A B x) := fun x => RingHom.congr_fun hφK x
  have hQB' : IsReesData QB ((𝔞 ^ a * IS ^ b).map (algebraMap A B)) (IS.map (algebraMap A B)) := by
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow]; exact hQB
  have hM : ∀ ν x, x ∈ Q.piece ν → φK x ∈ QB.piece ν := fun ν x hx => FittingBaseChange.map_mem_reesGradedPiece_baseChange φK hφK hQ hQB' hx
  obtain ⟨Φ, hΦ⟩ := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.rees_baseChange_smooth k A K B KB φK hφK (𝔞 ^ a * IS ^ b) IS Q QB hQ hQB'
  have he0' : φK e ∈ QB.piece 0 := hM 0 e he0
  have he' : IsIdempotentElem (φK e) := he.map φK
  rw [hasRelativeDimension_iff]
  intro n n' y₁ y₂ hy₁ hy₂
  obtain ⟨z₁, hz₁, rfl⟩ : ∃ z₁ ∈ QB.piece (n + 1, 0), algebraMap KB (Localization.Away (φK e)) z₁ = y₁ := by
    have : y₁ ∈ (QBe.piece (n + 1, 0) : Set _) := hy₁
    rw [hRB.2] at this
    exact this
  obtain ⟨z₂, hz₂, rfl⟩ : ∃ z₂ ∈ QB.piece (0, n' + 1), algebraMap KB (Localization.Away (φK e)) z₂ = y₂ := by
    have : y₂ ∈ (QBe.piece (0, n' + 1) : Set _) := hy₂
    rw [hRB.2] at this
    exact this
  refine (smoothOfDimension_restriction_iff k QB he0' he' QBe hRB hz₁ hz₂ hy₁ hy₂).mp ?_
  have hs : ∀ (ν : ℕ × ℕ) (z : KB), z ∈ QB.piece ν →
      z * φK e ∈ Submodule.span B ((fun x => φK (x * e)) '' (Q.piece ν : Set K)) := by
    intro ν z hz
    have h1 := mem_span_image_piece_of_baseChange φK hα hQ QB hM Φ hΦ hz
    have h2 : z * φK e ∈ Submodule.map (LinearMap.mulRight B (φK e)) (Submodule.span B (φK '' (Q.piece ν : Set K))) :=
      Submodule.mem_map_of_mem h1
    rw [← Submodule.span_image, Set.image_image] at h2
    have h3 : (fun x => (LinearMap.mulRight B (φK e)) (φK x)) = (fun x => φK (x * e)) := by
      funext x; rw [LinearMap.mulRight_apply, map_mul]
    rwa [h3] at h2
  have hG₁ : (fun x => φK (x * e)) '' (Q.piece (n + 1, 0) : Set K) ⊆ QB.piece (n + 1, 0) := by
    rintro _ ⟨x, hx, rfl⟩; exact hM _ _ (mul_idempotent_mem_piece Q hx he0)
  have hG₂ : (fun x => φK (x * e)) '' (Q.piece (0, n' + 1) : Set K) ⊆ QB.piece (0, n' + 1) := by
    rintro _ ⟨x, hx, rfl⟩; exact hM _ _ (mul_idempotent_mem_piece Q hx he0)
  refine smoothOfDimension_of_span_cover k QB _ _ hG₁ hG₂ (mul_idempotent_mem_piece QB hz₁ he0') (mul_idempotent_mem_piece QB hz₂ he0') (hs _ z₁ hz₁) (hs _ z₂ hz₂) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  have hR := restrictData_isRestriction Q e
  have hyx := restriction_maps_piece hR _ _ hx
  have hyx' := restriction_maps_piece hR _ _ hx'
  have hA := (smoothOfDimension_restriction_iff k Q he0 he (restrictData Q e) hR hx hx' hyx hyx').mpr
    ((hasRelativeDimension_iff k (restrictData Q e) D).mp (hyp _ hR) _ _ _ _ hyx hyx')
  exact smoothOfDimension_baseChange k hfree hrank φK hα Q QB hM Φ hΦ (mul_idempotent_mem_piece Q hx he0) (mul_idempotent_mem_piece Q hx' he0) hA

end

theorem restrictionExists : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RestrictionExists.{u} := by
  intro A K _ _ _ 𝔠 IS Q hQ e _ he
  exact ⟨restrictData Q e, restrictData_isRestriction Q e, restrictData_isReesData hQ he⟩

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

theorem restrictionExists_and_relativeDimensionCanonical : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RestrictionExists.{u} ∧ Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimensionCanonical.{u} :=
  ⟨ChartDimension.restrictionExists, ChartDimension.relativeDimensionCanonical⟩

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
