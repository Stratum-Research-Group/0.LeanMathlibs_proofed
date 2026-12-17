import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceExistence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SharpSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormInf
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.RestrictionToZariskiChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)

theorem mem_span_teichmuller_prime_iff (ϖ : O) (x : WittVector p O) :
    x ∈ Ideal.span ({WittVector.teichmuller p ϖ, (p : WittVector p O)} : Set (WittVector p O)) ↔
      WittVector.constantCoeff (p := p) (R := O) x ∈ Ideal.span {ϖ} :=
  ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt.constantCoeff_mem_span_of_mem_span_teichmuller_natCast ϖ x, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt.mem_span_teichmuller_natCast_of_constantCoeff_mem ϖ x⟩

theorem mem_span_teichmuller_of_isDistinguished {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {ϖ : O}
    (h : WittVector.constantCoeff (p := p) (R := O) ξ ∈ Ideal.span {ϖ}) {x : WittVector p O}
    (hx : WittVector.constantCoeff (p := p) (R := O) x ∈ Ideal.span {ϖ}) :
    x ∈ Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) := by
  obtain ⟨a, w, -, hw, hξw⟩ := hξ
  have ha : a = WittVector.constantCoeff (p := p) (R := O) ξ := by
    rw [hξw, map_add, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller, PowerSeriesReductionMap.constantCoeff_p_eq_zero, zero_mul, add_zero]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (ha ▸ h)
  obtain ⟨wi, hwi⟩ := hw.exists_left_inv
  obtain ⟨b, d, rfl⟩ := Ideal.mem_span_pair.1 ((mem_span_teichmuller_prime_iff ϖ x).2 hx)
  refine Ideal.mem_span_pair.2 ⟨b - d * wi * WittVector.teichmuller p c, d * wi, ?_⟩
  rw [hξw, ← hc, map_mul]; linear_combination (d * (p : WittVector p O)) * hwi

theorem exists_wittLift_of_coord_congr {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (τ : S →+* O) {ϖ : O} (h0 : ϖ ≠ 0)
    (h1 : V.v ϖ < 1) (a : Fin n → WittVector p O)
    (ha : ∀ i, WittVector.constantCoeff (p := p) (R := O) (a i) - τ (C.coord i) ∈ Ideal.span {ϖ}) :
    ∃ j : S →+* WittVector p O, (∀ i, j (C.coord i) = a i) ∧
      ∀ s, WittVector.constantCoeff (p := p) (R := O) (j s) - τ s ∈ Ideal.span {ϖ} := by
  have hp : IsDistinguished V (p : WittVector p O) := ⟨0, 1, by simp, isUnit_one, by simp⟩
  let F : WittVector p O ⧸ Ideal.span ({WittVector.teichmuller p ϖ, (p : WittVector p O)} : Set (WittVector p O))
      →+* O ⧸ Ideal.span {ϖ} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (WittVector.constantCoeff (p := p) (R := O)))
      fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 ((mem_span_teichmuller_prime_iff ϖ x).1 hx)
  have hF : Function.Bijective F := ⟨(injective_iff_map_eq_zero F).2 fun x hx => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((mem_span_teichmuller_prime_iff ϖ x).2 (Ideal.Quotient.eq_zero_iff_mem.1 hx)), fun y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ (WittVector.teichmuller p y),
      congrArg (Ideal.Quotient.mk _) (PowerSeriesReductionMap.constantCoeff_teichmuller y)⟩⟩
  let e := RingEquiv.ofBijective F hF
  obtain ⟨j, hj, hjt⟩ := formalEtaleLiftExists p S n _ C.fpair (WittVector p O) _ _
    (FormallyEtaleTargets.formalEtaleTarget_wittVector V hp ϖ ϖ h0 h1 (by rw [Set.pair_comm]))
    (e.symm.toRingHom.comp ((Ideal.Quotient.mk _).comp τ)) a fun i =>
      e.eq_symm_apply.2 (Ideal.Quotient.eq.2 (ha i))
  exact ⟨j, hjt, fun s => Ideal.Quotient.eq.1 (e.eq_symm_apply.1 (RingHom.congr_fun hj s))⟩

theorem isUnit_of_valuation_constantCoeff_eq_one {x : WittVector p O} (h : V.v (WittVector.constantCoeff (p := p) (R := O) x) = 1) :
    IsUnit x :=
  (UntiltLocalRing.isUnit_iff_isUnit_coeff_zero x).2 (isUnit_of_dvd_one (V.dvd_of_le 1 _ (by rw [map_one]; exact h.ge)))

theorem valuation_eq_one_of_sub_mem_span {a b ϖ : O} (h1 : V.v ϖ < 1) (hb : V.v b = 1) (h : a - b ∈ Ideal.span {ϖ}) : V.v a = 1 := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  have : V.v (c * ϖ) < V.v b := by
    rw [hb, map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (V.le_one _)) h1
  rw [show a = b + c * ϖ by rw [hc]; ring, Valuation.map_add_eq_of_lt_left _ this, hb]
end

section
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh]
  (ι : K →ₐ[Λ] Kh) (A : Subalgebra Λ K) {ν : Type} (v : ν → Kh)

def adjoinImageRange : Subalgebra Λ Kh := Algebra.adjoin Λ ((ι '' (A : Set K)) ∪ Set.range v)

noncomputable def evalHom : MvPolynomial ν A →+* Kh := MvPolynomial.eval₂Hom (ι.toRingHom.comp A.val.toRingHom) v

theorem evalHom_injective (hind : ∀ P : MvPolynomial ν K, MvPolynomial.eval₂ ι.toRingHom v P = 0 → P = 0) :
    Function.Injective (evalHom ι A v) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  have h1 : MvPolynomial.map A.val.toRingHom Q = 0 := hind _ (by
    rw [MvPolynomial.eval₂_map]; exact hQ)
  exact MvPolynomial.map_injective _ Subtype.val_injective (h1.trans (map_zero _).symm)

theorem embedding_mem_adjoinImageRange (a : A) : ι (a : K) ∈ adjoinImageRange ι A v := Algebra.subset_adjoin (Or.inl ⟨a, a.2, rfl⟩)

theorem generator_mem_adjoinImageRange (i : ν) : v i ∈ adjoinImageRange ι A v := Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem evalHom_mem_adjoinImageRange (Q : MvPolynomial ν A) : evalHom ι A v Q ∈ adjoinImageRange ι A v := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [evalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    exact embedding_mem_adjoinImageRange ι A v a
  | add Q R hQ hR => rw [map_add]; exact add_mem hQ hR
  | mul_X Q i hQ => rw [map_mul]; exact mul_mem hQ (by
      simp only [evalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]; exact generator_mem_adjoinImageRange ι A v i)

theorem exists_evalHom_eq_of_mem {y : Kh} (hy : y ∈ adjoinImageRange ι A v) : ∃ Q, evalHom ι A v Q = y := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    exacts [⟨MvPolynomial.C ⟨a, ha⟩, by simp [evalHom]⟩, ⟨MvPolynomial.X i, by simp [evalHom]⟩]
  | algebraMap c => exact ⟨MvPolynomial.C (algebraMap Λ A c), by simp [evalHom]⟩
  | add x y _ _ hx hy => obtain ⟨Q, rfl⟩ := hx; obtain ⟨Q', rfl⟩ := hy; exact ⟨Q + Q', map_add _ _ _⟩
  | mul x y _ _ hx hy => obtain ⟨Q, rfl⟩ := hx; obtain ⟨Q', rfl⟩ := hy; exact ⟨Q * Q', map_mul _ _ _⟩

variable (hind : ∀ P : MvPolynomial ν K, MvPolynomial.eval₂ ι.toRingHom v P = 0 → P = 0)

noncomputable def mvPolynomialEquivAdjoin : MvPolynomial ν A ≃+* adjoinImageRange ι A v :=
  RingEquiv.ofBijective ((evalHom ι A v).codRestrict (adjoinImageRange ι A v) (evalHom_mem_adjoinImageRange ι A v)) ⟨fun x y h =>
    evalHom_injective ι A v hind (congrArg Subtype.val h), fun y => by
      obtain ⟨Q, hQ⟩ := exists_evalHom_eq_of_mem ι A v y.2
      exact ⟨Q, Subtype.ext hQ⟩⟩

theorem mvPolynomialEquivAdjoin_apply (Q : MvPolynomial ν A) : ((mvPolynomialEquivAdjoin ι A v hind Q : adjoinImageRange ι A v) : Kh) = evalHom ι A v Q := rfl

variable {T : Type u} [CommRing T] (ηA : A →+* T) (cv : ν → T)

noncomputable def liftAdjoin : adjoinImageRange ι A v →+* T :=
  (MvPolynomial.eval₂Hom ηA cv).comp (mvPolynomialEquivAdjoin ι A v hind).symm.toRingHom

theorem liftAdjoin_evalHom (Q : MvPolynomial ν A) (h : evalHom ι A v Q ∈ adjoinImageRange ι A v) :
    liftAdjoin ι A v hind ηA cv ⟨evalHom ι A v Q, h⟩ = MvPolynomial.eval₂ ηA cv Q := by
  have e : (⟨evalHom ι A v Q, h⟩ : adjoinImageRange ι A v) = mvPolynomialEquivAdjoin ι A v hind Q := Subtype.ext rfl
  simp only [liftAdjoin, RingHom.comp_apply, e, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply, MvPolynomial.coe_eval₂Hom]

theorem liftAdjoin_embedding (a : A) (h : ι (a : K) ∈ adjoinImageRange ι A v) : liftAdjoin ι A v hind ηA cv ⟨ι (a : K), h⟩ = ηA a := by
  have e : ι (a : K) = evalHom ι A v (MvPolynomial.C a) := by simp [evalHom]
  have h' : evalHom ι A v (MvPolynomial.C a) ∈ adjoinImageRange ι A v := e ▸ h
  have e2 : (⟨ι (a : K), h⟩ : adjoinImageRange ι A v) = ⟨evalHom ι A v (MvPolynomial.C a), h'⟩ := Subtype.ext e
  rw [e2, liftAdjoin_evalHom, MvPolynomial.eval₂_C]

theorem liftAdjoin_generator (i : ν) (h : v i ∈ adjoinImageRange ι A v) : liftAdjoin ι A v hind ηA cv ⟨v i, h⟩ = cv i := by
  have e : v i = evalHom ι A v (MvPolynomial.X i) := by simp [evalHom]
  have h' : evalHom ι A v (MvPolynomial.X i) ∈ adjoinImageRange ι A v := e ▸ h
  have e2 : (⟨v i, h⟩ : adjoinImageRange ι A v) = ⟨evalHom ι A v (MvPolynomial.X i), h'⟩ := Subtype.ext e
  rw [e2, liftAdjoin_evalHom, MvPolynomial.eval₂_X]
end

section
variable {Λ Kh T : Type u} [CommRing Λ] [Field Kh] [Algebra Λ Kh] [Field T] {Rg : Subalgebra Λ Kh}
  (f : Rg →+* T)

instance instIsPrimeKer : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f

theorem isUnit_of_mem_primeCompl_ker : ∀ y : (RingHom.ker f).primeCompl, IsUnit (f y) := fun y =>
  isUnit_iff_ne_zero.2 (fun h => y.2 (RingHom.mem_ker.2 h))

noncomputable def liftLocalizationAtKer : localizationAt Rg (RingHom.ker f) →+* T :=
  letI := algebraLocalizationAt Rg (RingHom.ker f)
  haveI := isLocalization_localizationAt Rg (RingHom.ker f) (RingHom.ker_isPrime f)
  IsLocalization.lift (M := (RingHom.ker f).primeCompl) (isUnit_of_mem_primeCompl_ker f)

theorem liftLocalizationAtKer_coe (x : Rg) : liftLocalizationAtKer f ⟨x, le_localizationAt _ _ x.2⟩ = f x := by
  let _ := algebraLocalizationAt Rg (RingHom.ker f)
  have := isLocalization_localizationAt Rg (RingHom.ker f) (RingHom.ker_isPrime f)
  exact IsLocalization.lift_eq (M := (RingHom.ker f).primeCompl) (isUnit_of_mem_primeCompl_ker f) x

theorem liftLocalizationAtKer_eq_zero_iff (x : localizationAt Rg (RingHom.ker f)) :
    liftLocalizationAtKer f x = 0 ↔ ¬ IsUnitIn (localizationAt Rg (RingHom.ker f)) (x : Kh) := by
  have hq : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt Rg (RingHom.ker f) hq x x.2
  have hb0 := coe_ne_zero_of_notMem hb
  have e' : x * ⟨b, le_localizationAt _ _ b.2⟩ = ⟨a, le_localizationAt _ _ a.2⟩ := Subtype.ext e
  have he := congrArg (liftLocalizationAtKer f) e'
  rw [map_mul, liftLocalizationAtKer_coe, liftLocalizationAtKer_coe] at he
  have hgb : f b ≠ 0 := fun h => hb (RingHom.mem_ker.mpr h)
  have key : liftLocalizationAtKer f x = 0 ↔ a ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, ← he]
    constructor
    · intro h; rw [h, zero_mul]
    · intro h; exact (mul_eq_zero.mp h).resolve_right hgb
  rw [key]
  constructor
  · rintro ha ⟨_, hx0, hxi⟩
    have e1 : x * ⟨(x : Kh)⁻¹, hxi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
    have h3 := congrArg (liftLocalizationAtKer f) e1
    rw [map_mul, map_one, key.mpr ha, zero_mul] at h3
    exact zero_ne_one h3
  · intro hU
    by_contra ha
    apply hU
    have ha0 := coe_ne_zero_of_notMem ha
    have hx : (x : Kh) = a / b := by rw [eq_div_iff hb0, e]
    refine ⟨x.2, ?_, ?_⟩
    · rw [hx]; exact div_ne_zero ha0 hb0
    · rw [hx, inv_div, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (le_localizationAt _ _ b.2) (inv_mem_localizationAt _ _ ha)

end

theorem exists_pointExtension_of_algebraicIndependent {Λ K Kh T : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [Field T]
    (ι : K →ₐ[Λ] Kh) (R : Subalgebra Λ K) (η : R →+* T) (hker : ∀ x : R, η x = 0 ↔ ¬ IsUnitIn R (x : K)) {ν : Type}
    (v : ν → Kh) (hind : ∀ P : MvPolynomial ν K, MvPolynomial.eval₂ ι.toRingHom v P = 0 → P = 0) (cv : ν → T) :
    ∃ (R' : Subalgebra Λ Kh) (η' : R' →+* T), (∀ x : R', η' x = 0 ↔ ¬ IsUnitIn R' (x : Kh)) ∧ R = R'.comap ι ∧
      (∀ x (hx : x ∈ R) (hx' : ι x ∈ R'), η ⟨x, hx⟩ = η' ⟨ι x, hx'⟩) ∧
        ∀ i, ∃ h : v i ∈ R', η' ⟨v i, h⟩ = cv i := by
  let θ := liftAdjoin ι R v hind η cv
  refine ⟨_, liftLocalizationAtKer θ, liftLocalizationAtKer_eq_zero_iff θ,
    le_antisymm (fun x hx => le_localizationAt _ _ (embedding_mem_adjoinImageRange ι R v ⟨x, hx⟩)) fun x hx => ?_,
    fun x hx hx' => ((liftLocalizationAtKer_coe θ ⟨_, embedding_mem_adjoinImageRange ι R v ⟨x, hx⟩⟩).trans (liftAdjoin_embedding ι R v hind η cv ⟨x, hx⟩ _)).symm,
    fun i => ⟨le_localizationAt _ _ (generator_mem_adjoinImageRange ι R v i),
      (liftLocalizationAtKer_coe θ ⟨_, generator_mem_adjoinImageRange ι R v i⟩).trans (liftAdjoin_generator ι R v hind η cv i _)⟩⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hbk, e⟩ := exists_mul_eq_of_mem_localizationAt _ _ (RingHom.ker_isPrime θ) _ hx
  obtain ⟨Q', rfl⟩ := exists_evalHom_eq_of_mem ι R v ha
  obtain ⟨Q, rfl⟩ := exists_evalHom_eq_of_mem ι R v hb
  have h0 : MvPolynomial.C x * MvPolynomial.map R.val.toRingHom Q - MvPolynomial.map R.val.toRingHom Q' = 0 := by
    refine hind _ ?_
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_map,
      MvPolynomial.eval₂_map]
    exact sub_eq_zero.2 e
  obtain ⟨d, hd⟩ : ∃ d, η (Q.coeff d) ≠ 0 := by
    by_contra hn
    push Not at hn
    refine hbk (RingHom.mem_ker.2 ((liftAdjoin_evalHom ι R v hind η cv Q hb).trans ?_))
    rw [MvPolynomial.eval₂_eq]
    exact Finset.sum_eq_zero fun d _ => by rw [hn d, zero_mul]
  have hU : IsUnitIn R ((Q.coeff d : R) : K) := by
    by_contra hn; exact hd ((hker _).2 hn)
  have h1 := congrArg (MvPolynomial.coeff d) (sub_eq_zero.1 h0)
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map] at h1
  have : x = ((Q'.coeff d : R) : K) * ((Q.coeff d : R) : K)⁻¹ := (eq_mul_inv_iff_mul_eq₀ hU.2.1).2 h1
  rw [this]; exact R.mul_mem (Q'.coeff d).2 hU.2.2
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.RestrictionToZariskiChart
