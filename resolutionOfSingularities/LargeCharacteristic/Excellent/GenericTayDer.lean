import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.Excellent.DualDerivations
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.PBasis
import LargeCharacteristic.PBasisExistence

noncomputable section

universe u

namespace LargeCharacteristic

namespace Excellent

section GenericTayDerHelpers

open MvPolynomial IsLocalRing

section Frobenius

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] {s : ℕ} (b : Fin s → S)

def genericTayDerFrob :
    MvPolynomial (Fin s) S ⧸ Ideal.span (Set.range fun i => X i ^ p - C (b i)) →+* S :=
  Ideal.Quotient.lift _ (eval₂Hom (frobenius S p) b) (by
    intro f hf
    have h : Ideal.span (Set.range fun i => (X i ^ p - C (b i) : MvPolynomial (Fin s) S)) ≤
        RingHom.ker (eval₂Hom (frobenius S p) b) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [frobenius_def]
    exact h hf)

variable {p b}

theorem genericTayDerFrob_mk (f : MvPolynomial (Fin s) S) :
    genericTayDerFrob p b (Ideal.Quotient.mk _ f) = eval₂Hom (frobenius S p) b f := rfl

theorem genericTayDerFrob_algebraMap_eq (c : S) :
    (algebraMap S (MvPolynomial (Fin s) S ⧸ Ideal.span (Set.range fun i => X i ^ p - C (b i))) c) =
      Ideal.Quotient.mk _ (C c) := by
  rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]

theorem genericTayDerFrob_algebraMap (c : S) :
    genericTayDerFrob p b (algebraMap S _ c) = c ^ p := by
  rw [genericTayDerFrob_algebraMap_eq, genericTayDerFrob_mk]
  simp [frobenius_def]

theorem genericTayDerFrob_pow
    (q : MvPolynomial (Fin s) S ⧸ Ideal.span (Set.range fun i => X i ^ p - C (b i))) :
    q ^ p = algebraMap S _ (genericTayDerFrob p b q) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hmem : ∀ f : MvPolynomial (Fin s) S, f ^ p - C (eval₂Hom (frobenius S p) b f) ∈
      Ideal.span (Set.range fun i => (X i ^ p - C (b i) : MvPolynomial (Fin s) S)) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => simp [frobenius_def]
    | add f g hf hg =>
      have e : (f + g) ^ p - C (eval₂Hom (frobenius S p) b (f + g)) =
          (f ^ p - C (eval₂Hom (frobenius S p) b f)) +
            (g ^ p - C (eval₂Hom (frobenius S p) b g)) := by
        rw [add_pow_char, map_add, map_add]; ring
      rw [e]; exact Ideal.add_mem _ hf hg
    | mul_X f i hf =>
      have e : (f * X i) ^ p - C (eval₂Hom (frobenius S p) b (f * X i)) =
          (f ^ p - C (eval₂Hom (frobenius S p) b f)) * X i ^ p +
            C (eval₂Hom (frobenius S p) b f) * (X i ^ p - C (b i)) := by
        simp only [map_mul, eval₂Hom_X']; ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf)
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  rw [← map_pow, genericTayDerFrob_algebraMap_eq, genericTayDerFrob_mk, Ideal.Quotient.eq]
  exact hmem f

theorem genericTayDerFrob_isIntegral
    (q : MvPolynomial (Fin s) S ⧸ Ideal.span (Set.range fun i => X i ^ p - C (b i))) :
    IsIntegral S q :=
  ⟨Polynomial.X ^ p - Polynomial.C (genericTayDerFrob p b q),
    Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        ← genericTayDerFrob_pow, sub_self]⟩

theorem genericTayDerFrob_isUnit_iff
    (q : MvPolynomial (Fin s) S ⧸ Ideal.span (Set.range fun i => X i ^ p - C (b i))) :
    IsUnit q ↔ IsUnit (genericTayDerFrob p b q) := by
  refine ⟨fun h => h.map _, fun h => ?_⟩
  have h' : IsUnit (q ^ p) := by rw [genericTayDerFrob_pow]; exact h.map _
  exact (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp h'

theorem genericTayDerFrob_isLocalRing [IsLocalRing S] :
    IsLocalRing (MvPolynomial (Fin s) S ⧸ Ideal.span (Set.range fun i => X i ^ p - C (b i))) := by
  have : Nontrivial (MvPolynomial (Fin s) S ⧸
      Ideal.span (Set.range fun i => X i ^ p - C (b i))) :=
    RingHom.domain_nontrivial (genericTayDerFrob p b)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (genericTayDerFrob p b x) with h1 | h1
  · exact Or.inl ((genericTayDerFrob_isUnit_iff x).mpr h1)
  · refine Or.inr ((genericTayDerFrob_isUnit_iff _).mpr ?_)
    rwa [map_sub, map_one]

end Frobenius

section Injective

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] {s : ℕ} {b : Fin s → S}

theorem genericTayDer_exists_restricted (f : MvPolynomial (Fin s) S) :
    ∃ g : MvPolynomial (Fin s) S, (∀ μ ∈ g.support, PBasis.IsRestricted p μ) ∧
      Ideal.Quotient.mk (Ideal.span (Set.range fun i => X i ^ p - C (b i))) f =
        Ideal.Quotient.mk _ g := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction f using MvPolynomial.induction_on' with
  | monomial u c =>
    let κ : Fin s →₀ ℕ := Finsupp.mapRange (· / p) (Nat.zero_div p) u
    let ρ : Fin s →₀ ℕ := Finsupp.mapRange (· % p) (Nat.zero_mod p) u
    have hu : u = p • κ + ρ := by
      ext i
      simp [κ, ρ, Nat.div_add_mod]
    refine ⟨monomial ρ (PBasis.monomial b κ * c), fun μ hμ => ?_, ?_⟩
    · have := MvPolynomial.support_monomial_subset hμ
      rw [Finset.mem_singleton] at this
      subst this
      intro i
      simp [ρ, Nat.mod_lt _ hp]
    · have key : Ideal.Quotient.mk (Ideal.span (Set.range fun i => X i ^ p - C (b i)))
          (monomial κ (1 : S)) ^ p =
          Ideal.Quotient.mk (Ideal.span (Set.range fun i => X i ^ p - C (b i)))
            (C (PBasis.monomial b κ)) := by
        rw [genericTayDerFrob_pow, genericTayDerFrob_mk, genericTayDerFrob_algebraMap_eq]
        congr 2
        simp [eval₂Hom_monomial, PBasis.monomial, frobenius_def]
      have e1 : monomial u c = monomial κ (1 : S) ^ p * monomial ρ c := by
        rw [MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul, one_mul, ← hu]
      rw [e1, map_mul, map_pow, key, ← map_mul, MvPolynomial.C_mul_monomial]
  | add f g hf hg =>
    obtain ⟨f', hf', hff⟩ := hf
    obtain ⟨g', hg', hgg⟩ := hg
    refine ⟨f' + g', fun μ hμ => ?_, by rw [map_add, map_add, hff, hgg]⟩
    rcases Finset.mem_union.1 (MvPolynomial.support_add hμ) with h | h
    exacts [hf' μ h, hg' μ h]

theorem genericTayDerFrob_injective (hb : IsPIndependent p b) :
    Function.Injective (genericTayDerFrob p b) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨g, hg, hfg⟩ := genericTayDer_exists_restricted (p := p) (b := b) f
  rw [hfg] at hq ⊢
  have h0 : PBasis.combination p b (AddMonoidAlgebra.coeff g) = 0 := hq
  have h1 := hb _ (fun μ hμ => hg μ hμ) h0
  have : g = 0 := by
    rw [← AddMonoidAlgebra.ofCoeff_coeff g, h1, AddMonoidAlgebra.ofCoeff_zero]
  rw [this, map_zero]

theorem genericTayDer_isPIndependent_of_injective {S' : Type*} [CommRing S'] (f : S →+* S')
    (hf : Function.Injective f) {ι : Type*} {c : ι → S} (h : IsPIndependent p (f ∘ c)) :
    IsPIndependent p c := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro a hr h0
  have h1 : PBasis.combination p (f ∘ c) (a.mapRange f f.map_zero) = 0 := by
    have e : PBasis.combination p (f ∘ c) (a.mapRange f f.map_zero) =
        f (PBasis.combination p c a) := by
      unfold PBasis.combination
      rw [Finsupp.sum_mapRange_index (fun μ => by rw [zero_pow hp, zero_mul])]
      simp only [Finsupp.sum, map_sum, map_mul, map_pow, PBasis.monomial, Finsupp.prod, map_prod,
        Function.comp_apply]
    rw [e, h0, map_zero]
  have h2 := h _ (fun μ hμ => hr μ (Finsupp.support_mapRange hμ)) h1
  ext μ
  have h3 := congrArg (fun a => a μ) h2
  simp only [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] at h3
  simpa using hf (h3.trans f.map_zero.symm)

end Injective

theorem genericTayDer_charP_quotient {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    (y : Ideal R) [y.IsPrime] : CharP (R ⧸ y) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk y), CharP.cast_eq_zero, map_zero])

attribute [local instance] genericTayDer_charP_quotient

theorem genericTayDer_isRegularLocalRing_bot {B : Type*} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] : IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal B)) := by
  have hmax : maximalIdeal (Localization.AtPrime (⊥ : Ideal B)) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  rw [hmax, Submodule.spanFinrank_bot]
  exact ringKrullDim_nonneg_of_nontrivial

theorem genericTayDer_exists_regular {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]
    (hR : IsExcellentRing R) (y : Ideal R) [y.IsPrime] {s : ℕ} (b : Fin s → R ⧸ y)
    (hb : IsPIndependent p b) :
    ∃ a : R ⧸ y, a ≠ 0 ∧ ∀ (q : Ideal (R ⧸ y)) [q.IsPrime], a ∉ q →
      IsRegularLocalRing (Localization.AtPrime (Ideal.comap (genericTayDerFrob p b) q)) := by
  have hN : IsNoetherianRing R := hR.1
  have hinj := genericTayDerFrob_injective hb
  have : IsDomain (MvPolynomial (Fin s) (R ⧸ y) ⧸
      Ideal.span (Set.range fun i => X i ^ p - C (b i))) := hinj.isDomain _
  have hU := hR.2.2.1 (MvPolynomial (Fin s) (R ⧸ y) ⧸
      Ideal.span (Set.range fun i => X i ^ p - C (b i)))
  let pt : PrimeSpectrum (MvPolynomial (Fin s) (R ⧸ y) ⧸
      Ideal.span (Set.range fun i => X i ^ p - C (b i))) := ⟨⊥, Ideal.isPrime_bot⟩
  have hpt : pt ∈ {z : PrimeSpectrum (MvPolynomial (Fin s) (R ⧸ y) ⧸
      Ideal.span (Set.range fun i => X i ^ p - C (b i))) |
        IsRegularLocalRing (Localization.AtPrime z.asIdeal)} :=
    genericTayDer_isRegularLocalRing_bot
  obtain ⟨_, ⟨a', rfl⟩, hmem, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpt hU
  have ha' : a' ≠ 0 := by
    intro h
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hmem (by rw [h]; exact Ideal.zero_mem _)
  refine ⟨genericTayDerFrob p b a', fun h => ha' (hinj (h.trans (map_zero _).symm)), ?_⟩
  intro q _ hq
  exact hsub (a := ⟨Ideal.comap (genericTayDerFrob p b) q, inferInstance⟩)
    ((PrimeSpectrum.mem_basicOpen _ _).mpr fun h => hq (Ideal.mem_comap.mp h))

theorem genericTayDer_charP_of_ringHom {p : ℕ} [Fact p.Prime] {S S' : Type*} [CommRing S]
    [CommRing S'] [CharP S p] [Nontrivial S'] (f : S →+* S') : CharP S' p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast f, CharP.cast_eq_zero, map_zero])

theorem genericTayDer_regular_of_map {X Y : Type*} [CommRing X] [CommRing Y] [IsRegularLocalRing X]
    [IsLocalRing Y] [IsNoetherianRing Y] (Φ : X →+* Y)
    (hm : maximalIdeal Y = (maximalIdeal X).map Φ) (hdim : ringKrullDim X ≤ ringKrullDim Y) :
    IsRegularLocalRing Y := by
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  have h1 : ((maximalIdeal X).map Φ).spanFinrank ≤ (maximalIdeal X).spanFinrank :=
    Ideal.spanFinrank_map_le_of_fg Φ (maximalIdeal X).fg_of_isNoetherianRing
  have h2 : ((maximalIdeal X).spanFinrank : WithBot ℕ∞) = ringKrullDim X :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  rw [hm]
  calc (((maximalIdeal X).map Φ).spanFinrank : WithBot ℕ∞)
      ≤ ((maximalIdeal X).spanFinrank : WithBot ℕ∞) := by exact_mod_cast h1
    _ ≤ ringKrullDim Y := by rw [h2]; exact hdim

section Regular

variable {p : ℕ} [Fact p.Prime] {D : Type u} [CommRing D] [CharP D p] {s : ℕ} (b : Fin s → D)
  (q : Ideal D) [q.IsPrime]

theorem genericTayDer_comap_comap :
    Ideal.comap (algebraMap D (MvPolynomial (Fin s) D ⧸
      Ideal.span (Set.range fun i => X i ^ p - C (b i))))
      (Ideal.comap (genericTayDerFrob p b) q) = q := by
  ext c
  rw [Ideal.mem_comap, Ideal.mem_comap, genericTayDerFrob_algebraMap]
  exact ⟨fun h => ‹q.IsPrime›.mem_of_pow_mem _ h,
    fun h => Ideal.pow_mem_of_mem _ h _ (Fact.out : p.Prime).pos⟩

set_option maxHeartbeats 1000000 in
theorem genericTayDer_isRegularLocalRing [IsDomain D]
    [IsRegularLocalRing (Localization.AtPrime q)]
    [IsRegularLocalRing (Localization.AtPrime (Ideal.comap (genericTayDerFrob p b) q))] :
    IsRegularLocalRing (MvPolynomial (Fin s)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) ⧸
      Ideal.span (Set.range fun i => X i ^ p - C (algebraMap D
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) (b i)))) := by
  classical
  have hp := (Fact.out : p.Prime)
  set A := Localization.AtPrime q with hA
  set Ah := AdicCompletion (maximalIdeal A) A with hAh
  set B := MvPolynomial (Fin s) D ⧸ Ideal.span (Set.range fun i => X i ^ p - C (b i)) with hB
  set P := Ideal.comap (genericTayDerFrob p b) q with hP
  set BP := Localization.AtPrime P with hBP
  set bh : Fin s → Ah := fun i => algebraMap D Ah (b i) with hbh
  set E := MvPolynomial (Fin s) Ah ⧸ Ideal.span (Set.range fun i => X i ^ p - C (bh i)) with hE
  have hBPreg : IsRegularLocalRing BP :=
    ‹IsRegularLocalRing (Localization.AtPrime (Ideal.comap (genericTayDerFrob p b) q))›
  have hAreg : IsRegularLocalRing A := ‹IsRegularLocalRing (Localization.AtPrime q)›
  have : IsRegularLocalRing Ah := (completionFacts_isRegularLocalRing_iff A).mpr inferInstance
  have : IsDomain Ah := IsRegularLocalRing.isDomain Ah
  have : CharP A p := genericTayDer_charP_of_ringHom (algebraMap D A)
  have : CharP Ah p := genericTayDer_charP_of_ringHom (algebraMap D Ah)
  have : IsLocalRing E := genericTayDerFrob_isLocalRing
  have : IsNoetherianRing Ah := completionFacts_isNoetherianRing A
  have h5 : ringKrullDim Ah = ringKrullDim A := completionFacts_ringKrullDim A
  have hle : Ideal.span (Set.range fun i => (X i ^ p - C (b i) : MvPolynomial (Fin s) D)) ≤
      Ideal.comap (MvPolynomial.map (algebraMap D Ah))
        (Ideal.span (Set.range fun i => X i ^ p - C (bh i))) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.subset_span ⟨i, ?_⟩
    simp [bh]
  let Φ₀ : B →+* E := Ideal.quotientMap _ (MvPolynomial.map (algebraMap D Ah)) hle
  have hΦ₀mk : ∀ f, Φ₀ (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap D Ah) f) := fun f =>
    Ideal.quotientMap_mk
  have hfrob : ∀ g : B, genericTayDerFrob p bh (Φ₀ g) = algebraMap D Ah (genericTayDerFrob p b g) := by
    intro g
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective g
    rw [hΦ₀mk, genericTayDerFrob_mk, genericTayDerFrob_mk]
    induction f using MvPolynomial.induction_on with
    | C c => simp [frobenius_def]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf => simp only [map_mul, hf, map_X, eval₂Hom_X', bh]

  have hunit : ∀ g : P.primeCompl, IsUnit (Φ₀ g) := by
    rintro ⟨g, hg⟩
    rw [genericTayDerFrob_isUnit_iff, hfrob, IsScalarTower.algebraMap_apply D A Ah]
    exact (IsLocalization.map_units A (⟨genericTayDerFrob p b g, hg⟩ : q.primeCompl)).map _
  let Φ : BP →+* E := IsLocalization.lift (M := P.primeCompl) hunit
  have hΦ : ∀ g : B, Φ (algebraMap B BP g) = Φ₀ g := IsLocalization.lift_eq hunit
  have hcomap := genericTayDer_comap_comap (p := p) b q
  let lam : A →+* BP := Localization.localRingHom q P (algebraMap D B) hcomap.symm
  have hlam : ∀ d, lam (algebraMap D A d) = algebraMap B BP (algebraMap D B d) := fun d =>
    Localization.localRingHom_to_map _ _ _ _ _
  have hΦlam : ∀ a : A, Φ (lam a) = algebraMap Ah E (algebraMap A Ah a) := by
    have h : Φ.comp lam = (algebraMap Ah E).comp (algebraMap A Ah) := by
      refine IsLocalization.ringHom_ext q.primeCompl (RingHom.ext fun d => ?_)
      simp only [RingHom.comp_apply, hlam, hΦ]
      rw [genericTayDerFrob_algebraMap_eq (p := p) (b := b), hΦ₀mk, MvPolynomial.map_C,
        ← genericTayDerFrob_algebraMap_eq (p := p) (b := bh),
        IsScalarTower.algebraMap_apply D A Ah]
    exact fun a => congrArg (fun f => f a) h
  have hfrobBP : ∀ w : BP, ∃ a : A, w ^ p = lam a := by
    intro w
    obtain ⟨⟨g, h⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl w
    refine ⟨IsLocalization.mk' A (genericTayDerFrob p b g)
      (⟨genericTayDerFrob p b h, h.2⟩ : q.primeCompl), ?_⟩
    rw [Localization.localRingHom_mk', ← IsLocalization.mk'_pow]
    congr 1
    · exact genericTayDerFrob_pow g
    · ext
      exact genericTayDerFrob_pow (h : B)
  have hΦunit : ∀ w : BP, IsUnit (Φ w) → IsUnit w := by
    intro w hw
    obtain ⟨a, ha⟩ := hfrobBP w
    have h1 : IsUnit (Φ (w ^ p)) := by rw [map_pow]; exact hw.pow p
    rw [ha, hΦlam, genericTayDerFrob_isUnit_iff, genericTayDerFrob_algebraMap] at h1
    have h2 : IsUnit (algebraMap A Ah a) := (isUnit_pow_iff hp.ne_zero).mp h1
    have h3 : IsUnit a := isUnit_of_map_unit (algebraMap A Ah) a h2
    have h4 : IsUnit (w ^ p) := by rw [ha]; exact h3.map lam
    exact (isUnit_pow_iff hp.ne_zero).mp h4
  have hlaminj : Function.Injective lam := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨c, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
    rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hx
    obtain ⟨⟨m, hm⟩, hmc⟩ := hx
    have h1 := congrArg (genericTayDerFrob p b) hmc
    rw [map_mul, genericTayDerFrob_algebraMap, map_zero] at h1
    have hm0 : genericTayDerFrob p b m ≠ 0 := fun h =>
      hm (show genericTayDerFrob p b m ∈ q by rw [h]; exact q.zero_mem)
    have hc : c ^ p = 0 := (mul_eq_zero.mp h1).resolve_left hm0
    rw [pow_eq_zero_iff hp.ne_zero] at hc
    subst hc
    exact IsLocalization.mk'_zero _
  have h3 : ringKrullDim A = ringKrullDim BP := by
    let _ : Algebra A BP := lam.toAlgebra
    have : Algebra.IsIntegral A BP := ⟨fun w => by
      obtain ⟨a, ha⟩ := hfrobBP w
      refine ⟨Polynomial.X ^ p - Polynomial.C a, Polynomial.monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, ha]
      exact sub_self _⟩
    exact ringKrullDim_eq_of_isIntegral hlaminj
  have : Algebra.IsIntegral Ah E := ⟨genericTayDerFrob_isIntegral⟩
  have hιinj : Function.Injective (algebraMap Ah E) := by
    intro x y hxy
    have h := congrArg (genericTayDerFrob p bh) hxy
    rw [genericTayDerFrob_algebraMap, genericTayDerFrob_algebraMap] at h
    exact frobenius_inj Ah p h
  have hmA : (maximalIdeal A).map lam ≤ maximalIdeal BP :=
    Ideal.map_le_iff_le_comap.mpr fun a ha => (mem_maximalIdeal _).mpr fun hu =>
      (mem_maximalIdeal _).mp ha (isUnit_of_map_unit lam a hu)
  have hβ : ∀ β ∈ maximalIdeal Ah, algebraMap Ah E β ∈ (maximalIdeal BP).map Φ := by
    intro β hβ
    have hmAh : maximalIdeal Ah = (maximalIdeal A).map (algebraMap A Ah) :=
      AdicCompletion.maximalIdeal_eq_map
    rw [hmAh] at hβ
    have h1 : algebraMap Ah E β ∈
        ((maximalIdeal A).map (algebraMap A Ah)).map (algebraMap Ah E) := Ideal.mem_map_of_mem _ hβ
    rw [Ideal.map_map, show (algebraMap Ah E).comp (algebraMap A Ah) = Φ.comp lam from
      RingHom.ext fun a => (hΦlam a).symm, ← Ideal.map_map] at h1
    exact Ideal.map_mono hmA h1
  have hle1 : (maximalIdeal BP).map Φ ≤ maximalIdeal E := by
    rw [Ideal.map_le_iff_le_comap]
    intro w hw
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    exact fun h => (mem_maximalIdeal _).mp hw (hΦunit w h)
  have hkey : ∀ F : MvPolynomial (Fin s) Ah, ∃ w : BP,
      Ideal.Quotient.mk (Ideal.span (Set.range fun i => X i ^ p - C (bh i))) F - Φ w ∈
        (maximalIdeal BP).map Φ := by
    intro F
    induction F using MvPolynomial.induction_on' with
    | monomial ν α =>
      obtain ⟨a, ha⟩ : ∃ a : A, α - algebraMap A Ah a ∈ maximalIdeal Ah := by
        obtain ⟨r, hr⟩ := (AdicCompletion.residueField_map_bijective_of_fg
          (maximalIdeal A).fg_of_isNoetherianRing).2 (residue Ah α)
        obtain ⟨a, rfl⟩ := residue_surjective r
        refine ⟨a, ?_⟩
        rw [← residue_eq_zero_iff, map_sub, ← hr, ResidueField.map_residue, sub_self]
      refine ⟨lam a * algebraMap B BP (Ideal.Quotient.mk _ (monomial ν 1)), ?_⟩
      have hM : Ideal.Quotient.mk (Ideal.span (Set.range fun i => X i ^ p - C (bh i)))
          (monomial ν α) = algebraMap Ah E α * Ideal.Quotient.mk _ (monomial ν 1) := by
        rw [genericTayDerFrob_algebraMap_eq, ← map_mul, C_mul_monomial, mul_one]
      have hΦw : Φ (lam a * algebraMap B BP (Ideal.Quotient.mk _ (monomial ν 1))) =
          algebraMap Ah E (algebraMap A Ah a) *
            Ideal.Quotient.mk (Ideal.span (Set.range fun i => X i ^ p - C (bh i)))
              (monomial ν 1) := by
        rw [map_mul, hΦlam, hΦ, hΦ₀mk, MvPolynomial.map_monomial, map_one]
      rw [hM, hΦw, ← sub_mul, ← map_sub]
      exact Ideal.mul_mem_right _ _ (hβ _ ha)
    | add F G hF hG =>
      obtain ⟨w1, h1⟩ := hF
      obtain ⟨w2, h2⟩ := hG
      refine ⟨w1 + w2, ?_⟩
      convert Ideal.add_mem _ h1 h2 using 1
      rw [RingHom.map_add, RingHom.map_add]
      ring
  have hmE : maximalIdeal E = (maximalIdeal BP).map Φ := by
    refine le_antisymm ?_ hle1
    intro e he
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective e
    obtain ⟨w, hw⟩ := hkey F
    have hwm : w ∈ maximalIdeal BP := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have h1 : Φ w ∈ maximalIdeal E := by
        have h2 := Ideal.sub_mem _ he (hle1 hw)
        rwa [sub_sub_cancel] at h2
      exact (mem_maximalIdeal _).mp h1 (hu.map Φ)
    have h3 := Ideal.add_mem _ hw (Ideal.mem_map_of_mem Φ hwm)
    rwa [sub_add_cancel] at h3
  have : IsNoetherianRing (MvPolynomial (Fin s) Ah) := MvPolynomial.isNoetherianRing
  have : IsNoetherianRing E := Ideal.Quotient.isNoetherianRing _
  have h4 : ringKrullDim Ah = ringKrullDim E := ringKrullDim_eq_of_isIntegral hιinj
  exact genericTayDer_regular_of_map Φ hmE (by rw [← h3, ← h5, h4])

end Regular

theorem genericTayDer_leibniz_sq {O : Type*} [CommRing O] [IsLocalRing O] (d : O →+ ResidueField O)
    (hd : ∀ f g, d (f * g) = residue O f * d g + residue O g * d f) :
    ∀ r ∈ maximalIdeal O ^ 2, d r = 0 := by
  intro r hr
  rw [pow_two] at hr
  refine Submodule.mul_induction_on hr (fun a ha c hc => ?_) (fun u v hu hv => ?_)
  · rw [hd, (residue_eq_zero_iff a).mpr ha, (residue_eq_zero_iff c).mpr hc, zero_mul, zero_mul,
      add_zero]
  · rw [map_add, hu, hv, add_zero]

theorem genericTayDer_transport {O : Type*} [CommRing O] [IsLocalRing O] {σ : Type*}
    (ψ : O →+* MvPowerSeries σ (ResidueField O)) [IsLocalRing (MvPowerSeries σ (ResidueField O))]
    (hψ : LocalInvariant.IsLocalCompletion ψ) (d : O →+ ResidueField O)
    (hd : ∀ f g, d (f * g) = residue O f * d g + residue O g * d f) :
    ∃ L : MvPowerSeries σ (ResidueField O) →+ ResidueField O,
      (∀ F G, L (F * G) = MvPowerSeries.constantCoeff F * L G +
        MvPowerSeries.constantCoeff G * L F) ∧
      ∃ τ : ResidueField O →+* ResidueField O, ∀ r, L (ψ r) = τ (d r) := by
  classical
  set V := MvPowerSeries σ (ResidueField O) with hV
  have hsurj := hψ.surjective_mod_pow 2
  have hker : ∀ r₁ r₂ : O, Ideal.Quotient.mk (maximalIdeal V ^ 2) (ψ r₁) =
      Ideal.Quotient.mk (maximalIdeal V ^ 2) (ψ r₂) → d r₁ = d r₂ := by
    intro r₁ r₂ h
    rw [Ideal.Quotient.eq, ← map_sub] at h
    have h1 : r₁ - r₂ ∈ maximalIdeal O ^ 2 := by
      rw [← hψ.comap_pow 2]
      exact h
    have h2 := genericTayDer_leibniz_sq d hd _ h1
    rwa [map_sub, sub_eq_zero] at h2
  have hcc : ∀ v ∈ maximalIdeal V, MvPowerSeries.constantCoeff v = 0 := by
    intro v hv
    by_contra h
    exact (mem_maximalIdeal v).mp hv
      (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
  have hloc : IsLocalHom ((MvPowerSeries.constantCoeff (R := ResidueField O) (σ := σ)).comp ψ) := by
    refine ⟨fun r hr => ?_⟩
    by_contra hnu
    have h1 : r ∈ (maximalIdeal V ^ 1).comap ψ := by
      rw [hψ.comap_pow 1, pow_one]
      exact hnu
    rw [pow_one, Ideal.mem_comap] at h1
    exact (isUnit_iff_ne_zero.mp hr) (hcc _ h1)
  let τ : ResidueField O →+* ResidueField O :=
    ResidueField.lift ((MvPowerSeries.constantCoeff (R := ResidueField O) (σ := σ)).comp ψ)
  have hτ : ∀ r, τ (residue O r) = MvPowerSeries.constantCoeff (ψ r) := fun r =>
    ResidueField.lift_residue_apply _ r
  let lift : V → O := fun F => Function.surjInv hsurj (Ideal.Quotient.mk _ F)
  have hlift : ∀ F, Ideal.Quotient.mk (maximalIdeal V ^ 2) (ψ (lift F)) =
      Ideal.Quotient.mk _ F := fun F => Function.surjInv_eq hsurj _
  have hccl : ∀ F, MvPowerSeries.constantCoeff (ψ (lift F)) = MvPowerSeries.constantCoeff F := by
    intro F
    have h := hlift F
    rw [Ideal.Quotient.eq] at h
    have h2 := hcc _ (Ideal.pow_le_self two_ne_zero h)
    rwa [map_sub, sub_eq_zero] at h2
  let L0 : V → ResidueField O := fun F => τ (d (lift F))
  have hadd : ∀ F G, L0 (F + G) = L0 F + L0 G := by
    intro F G
    have h : d (lift (F + G)) = d (lift F + lift G) := hker _ _ (by
      rw [hlift, map_add, map_add, map_add, hlift, hlift])
    simp only [L0, h, map_add]
  refine ⟨⟨⟨L0, by
      have h : d (lift 0) = d 0 := hker _ _ (by rw [hlift, map_zero, map_zero, map_zero])
      simp only [L0, h, map_zero]⟩, hadd⟩, fun F G => ?_, τ, fun r => ?_⟩
  · show L0 (F * G) = MvPowerSeries.constantCoeff F * L0 G + MvPowerSeries.constantCoeff G * L0 F
    have h : d (lift (F * G)) = d (lift F * lift G) := hker _ _ (by
      rw [hlift, map_mul, map_mul, map_mul, hlift, hlift])
    simp only [L0, h, hd, map_add, map_mul, hτ, hccl]
  · show L0 (ψ r) = τ (d r)
    have h : d (lift (ψ r)) = d r := hker _ _ (hlift _)
    simp only [L0, h]

set_option maxHeartbeats 1000000 in
theorem genericTayDer_derivations_at {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]
    (y : Ideal R) [y.IsPrime] [IsRegularRing (R ⧸ y)] {s : ℕ} (b : Fin s → R)
    (x : Ideal R) [x.IsPrime] (q : Ideal (R ⧸ y)) [q.IsPrime]
    (hq : x = q.comap (Ideal.Quotient.mk y))
    [IsRegularLocalRing (Localization.AtPrime (Ideal.comap
      (genericTayDerFrob p (fun i => Ideal.Quotient.mk y (b i))) q))] :
    ∃ D : Fin s → (Localization.AtPrime x →+ x.ResidueField),
      (∀ t f g, D t (f * g) = residue _ f * D t g + residue _ g * D t f) ∧
      (∀ t z, z ∈ y → D t (algebraMap R _ z) = 0) ∧
      ∀ t t', D t (algebraMap R _ (b t')) = if t' = t then 1 else 0 := by
  classical
  have hp := (Fact.out : p.Prime)
  set bb : Fin s → R ⧸ y := fun i => Ideal.Quotient.mk y (b i) with hbb
  set A := Localization.AtPrime q with hA
  set Ah := AdicCompletion (maximalIdeal A) A with hAh
  have hAreg : IsRegularLocalRing A := inferInstance
  have : IsRegularLocalRing Ah := (completionFacts_isRegularLocalRing_iff A).mpr inferInstance
  have : CharP Ah p := genericTayDer_charP_of_ringHom (algebraMap (R ⧸ y) Ah)
  have hbij := AdicCompletion.residueField_map_bijective_of_fg
    (maximalIdeal A).fg_of_isNoetherianRing
  have hE := genericTayDer_isRegularLocalRing (p := p) bb q
  obtain ⟨D, hD⟩ := dualDerivations_residue (p := p) (S := Ah)
    (fun i => algebraMap (R ⧸ y) Ah (bb i))
  let θ : Localization.AtPrime x →+* A := Localization.localRingHom x q (Ideal.Quotient.mk y) hq
  have hθmap : ∀ r, θ (algebraMap R _ r) = algebraMap (R ⧸ y) A (Ideal.Quotient.mk y r) :=
    fun r => Localization.localRingHom_to_map _ _ _ _ _
  have hθsurj : Function.Surjective θ := by
    intro a
    obtain ⟨⟨c, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨t, ht⟩ := t
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective t
    have hr' : r' ∈ x.primeCompl := by
      intro h
      rw [hq] at h
      exact ht h
    refine ⟨IsLocalization.mk' (Localization.AtPrime x) r ⟨r', hr'⟩, ?_⟩
    rw [Localization.localRingHom_mk']
  let θ' : Localization.AtPrime x →+* Ah := (algebraMap A Ah).comp θ
  let ρ : x.ResidueField →+* ResidueField Ah := ResidueField.map θ'
  have hρ : Function.Bijective ρ := by
    refine ⟨ρ.injective, fun u => ?_⟩
    obtain ⟨α, rfl⟩ := residue_surjective u
    obtain ⟨r, hr⟩ := hbij.2 (residue Ah α)
    obtain ⟨a, rfl⟩ := residue_surjective r
    obtain ⟨f, rfl⟩ := hθsurj a
    refine ⟨residue _ f, ?_⟩
    rw [← hr, ResidueField.map_residue, ResidueField.map_residue]
    rfl
  let τ : ResidueField Ah ≃+* x.ResidueField := (RingEquiv.ofBijective ρ hρ).symm
  have hτ : ∀ f, τ (residue Ah (θ' f)) = residue _ f := by
    intro f
    rw [RingEquiv.symm_apply_eq]
    show residue Ah (θ' f) = ρ (residue _ f)
    rw [ResidueField.map_residue]
  refine ⟨fun t => AddMonoidHom.mk' (fun f => τ (D t (θ' f))) (fun f g => by
    simp only [map_add]), fun t f g => ?_, fun t z hz => ?_, fun t t' => ?_⟩
  · simp only [AddMonoidHom.mk'_apply, map_mul, Derivation.leibniz, Algebra.smul_def,
      ResidueField.algebraMap_eq, map_add, hτ]
  · simp only [AddMonoidHom.mk'_apply, θ', RingHom.comp_apply, hθmap,
      Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
  · simp only [AddMonoidHom.mk'_apply, θ', RingHom.comp_apply, hθmap]
    rw [← IsScalarTower.algebraMap_apply (R ⧸ y) A Ah, hD t t']
    split_ifs <;> simp

end GenericTayDerHelpers

attribute [local instance] genericTayDer_charP_quotient

open MvPowerSeries

theorem excGenericTay_derivations {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]
    [IsRegularRing R] (hR : IsExcellentRing R) (y : Ideal R) [y.IsPrime] {h : ℕ} (z : Fin h → R)
    (hyz : y = Ideal.span (Set.range z)) (hC : IsRegularRing (R ⧸ y)) {T : Type*} [Finite T] [DecidableEq T]
    (b : T → R) (hb : IsPIndependent p fun t => algebraMap R y.ResidueField (b t)) :
    ∃ a : R, a ∉ y ∧ ∀ (x : Ideal R) [x.IsPrime], y ≤ x → a ∉ x → ∀ {e : ℕ}
      (ψ : Localization.AtPrime x →+* MvPowerSeries (Fin h ⊕ Fin e) x.ResidueField),
      LocalInvariant.IsLocalCompletion ψ →
      (∀ j, ψ (algebraMap R (Localization.AtPrime x) (z j)) = X (Sum.inl j)) →
      ∃ L : T → (MvPowerSeries (Fin h ⊕ Fin e) x.ResidueField →+ x.ResidueField),
        (∀ t f g, L t (f * g) = constantCoeff f * L t g + constantCoeff g * L t f) ∧
        (∀ t j, L t (X (Sum.inl j)) = 0) ∧
        ∀ t t', L t (ψ (algebraMap R (Localization.AtPrime x) (b t'))) = if t' = t then 1 else 0 := by
  classical
  obtain ⟨s, ⟨eT⟩⟩ := Finite.exists_equiv_fin T
  have hb1 : IsPIndependent p (fun i => algebraMap R y.ResidueField (b (eT.symm i))) :=
    IsPIndependent.comp_equiv eT (by
      convert hb using 1
      ext t
      simp)
  have hb2 : IsPIndependent p (fun i => Ideal.Quotient.mk y (b (eT.symm i))) :=
    genericTayDer_isPIndependent_of_injective (algebraMap (R ⧸ y) y.ResidueField)
      (Ideal.injective_algebraMap_quotient_residueField y) hb1
  obtain ⟨c, hc0, hcreg⟩ := genericTayDer_exists_regular (p := p) hR y _ hb2
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨a, fun ha => hc0 (Ideal.Quotient.eq_zero_iff_mem.mpr ha), ?_⟩
  intro x _ hyx hax e ψ hψ hz
  have hqp : (x.map (Ideal.Quotient.mk y)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hyx)
  have hq : x = (x.map (Ideal.Quotient.mk y)).comap (Ideal.Quotient.mk y) :=
    (Ideal.comap_map_mk hyx).symm
  have haq : Ideal.Quotient.mk y a ∉ x.map (Ideal.Quotient.mk y) := by
    rw [Ideal.mem_quotient_iff_mem hyx]
    exact hax
  have := hcreg _ haq
  obtain ⟨D, hDl, hDz, hDb⟩ := genericTayDer_derivations_at (p := p) y
    (fun i => b (eT.symm i)) x _ hq
  choose L hL τ hτ using fun i => genericTayDer_transport ψ hψ (D i) (hDl i)
  refine ⟨fun t => L (eT t), fun t f g => hL _ f g, fun t j => ?_, fun t t' => ?_⟩
  · rw [← hz j, hτ, hDz _ _ (by rw [hyz]; exact Ideal.subset_span ⟨j, rfl⟩), map_zero]
  · have e1 : b t' = b (eT.symm (eT t')) := by rw [Equiv.symm_apply_apply]
    rw [e1, hτ, hDb]
    by_cases htt : t' = t
    · simp [htt]
    · simp [htt, eT.injective.eq_iff]

end Excellent

end LargeCharacteristic

end
