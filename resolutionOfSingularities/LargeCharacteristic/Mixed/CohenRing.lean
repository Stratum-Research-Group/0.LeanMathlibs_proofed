import Desingularization.MathlibCompat.RingHom
import Mathlib
import LargeCharacteristic.PBasis
import LargeCharacteristic.Foundations.PBasisFacts
import LargeCharacteristic.PBasisExistence

noncomputable section

universe u v

namespace LargeCharacteristic.Mixed

open IsLocalRing

structure IsCohenRing (p : ℕ) (C : Type*) [CommRing C] : Prop where
  isDomain : IsDomain C
  natCast_ne_zero : (p : C) ≠ 0
  mem_nonunits_iff : ∀ c : C, c ∈ nonunits C ↔ c ∈ Ideal.span {(p : C)}
  isAdicComplete : IsAdicComplete (Ideal.span {(p : C)}) C

theorem IsCohenRing.isLocalRing {p : ℕ} {C : Type*} [CommRing C] (h : IsCohenRing p C) :
    IsLocalRing C := by
  have := h.isDomain
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  rw [h.mem_nonunits_iff] at ha hb ⊢
  exact Ideal.add_mem _ ha hb

private theorem cohenRing_mem_pow_smul_top {C : Type*} [CommRing C] (a : C) (n : ℕ) (x : C) :
    x ∈ (Ideal.span {a} ^ n • ⊤ : Submodule C C) ↔ a ^ n ∣ x := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem IsCohenRing.isDiscreteValuationRing {p : ℕ} {C : Type*} [CommRing C] [IsDomain C]
    (h : IsCohenRing p C) : IsDiscreteValuationRing C := by
  have hnu : ∀ c : C, ¬ IsUnit c ↔ (p : C) ∣ c := fun c => by
    rw [← _root_.mem_nonunits_iff, h.mem_nonunits_iff, Ideal.mem_span_singleton]
  have hp0 := h.natCast_ne_zero
  have hpu : ¬ IsUnit (p : C) := (hnu _).2 dvd_rfl
  have hirr : Irreducible (p : C) := by
    refine ⟨hpu, fun a b hab => ?_⟩
    by_contra hcon
    obtain ⟨hca, hcb⟩ := not_or.1 hcon
    obtain ⟨a', rfl⟩ := (hnu a).1 hca
    obtain ⟨b', rfl⟩ := (hnu b).1 hcb
    apply hpu
    have h1 : (p : C) * 1 = (p : C) * ((p : C) * a' * b') := by
      rw [mul_one]; nth_rewrite 1 [hab]; ring
    exact isUnit_iff_exists_inv.2 ⟨a' * b', by rw [← mul_assoc]; exact (mul_left_cancel₀ hp0 h1).symm⟩
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨p, hirr, fun {x} hx => ?_⟩
  have hex : ∃ n, ¬ (p : C) ^ n ∣ x := by
    by_contra hcon
    rw [not_exists_not] at hcon
    exact hx (h.isAdicComplete.toIsHausdorff.haus' x fun n => by
      rw [SModEq.sub_mem, sub_zero, cohenRing_mem_pow_smul_top]; exact hcon n)
  classical
  have hspec := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := fun h0 => hspec (by rw [h0, pow_zero]; exact one_dvd x)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  obtain ⟨u, hu⟩ := not_not.1 (Nat.find_min hex (show m < Nat.find hex by omega))
  have hunit : IsUnit u := by
    by_contra hu'
    obtain ⟨w, rfl⟩ := (hnu u).1 hu'
    exact hspec ⟨w, by rw [hm, hu, pow_succ]; ring⟩
  exact ⟨m, hunit.unit, hu.symm⟩

section Construction

variable (ka : Type u) [Field ka]

def cohenAug : MvPolynomial ka ℤ →+* ka :=
  MvPolynomial.eval₂Hom (Int.castRingHom ka) id

def cohenKer : Ideal (MvPolynomial ka ℤ) :=
  RingHom.ker (cohenAug ka)

abbrev cohenTrunc (n : ℕ) : Type u :=
  MvPolynomial ka ℤ ⧸ cohenKer ka ^ (n + 1)

def cohenTransition (n : ℕ) : cohenTrunc ka (n + 1) →+* cohenTrunc ka n :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))

def cohenTruncResidue (n : ℕ) : cohenTrunc ka n →+* ka :=
  Ideal.Quotient.lift _ (cohenAug ka) fun _ ha =>
    (RingHom.mem_ker).1 (Ideal.pow_le_self (Nat.succ_ne_zero n) ha)

variable {ι : Type*}

def cohenLevel (b : ι → ka) (p n : ℕ) : Subring (cohenTrunc ka n) :=
  Subring.closure
    (Set.range (fun i => Ideal.Quotient.mk (cohenKer ka ^ (n + 1)) (MvPolynomial.X (b i))) ∪
      {c | ∃ (i : ℕ) (y : cohenTrunc ka n), i ≤ n ∧ c = (p : cohenTrunc ka n) ^ i * y ^ (p ^ (n - i))})

def cohenLimit (b : ι → ka) (p : ℕ) : Subring (∀ n : ℕ, cohenTrunc ka n) :=
  (⨅ n, (cohenLevel ka b p n).comap (Pi.evalRingHom (fun n => cohenTrunc ka n) n)) ⊓
    ⨅ n, RingHom.eqLocus
      ((cohenTransition ka n).comp (Pi.evalRingHom (fun n => cohenTrunc ka n) (n + 1)))
      (Pi.evalRingHom (fun n => cohenTrunc ka n) n)

def cohenLimitResidue (b : ι → ka) (p : ℕ) : cohenLimit ka b p →+* ka :=
  ((cohenTruncResidue ka 0).comp (Pi.evalRingHom (fun n => cohenTrunc ka n) 0)).comp
    (cohenLimit ka b p).subtype

theorem cohen_pow_sub_mem_pow {A : Type*} [CommRing A] (I : Ideal A) {p : ℕ} (hp : p.Prime)
    (hpI : (p : A) ∈ I) {x y : A} (h : x - y ∈ I) (j : ℕ) :
    x ^ (p ^ j) - y ^ (p ^ j) ∈ I ^ (j + 1) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ p j, pow_mul, pow_mul, ← geom_sum₂_mul, pow_succ' I (j + 1)]
    refine Ideal.mul_mem_mul ?_ ih
    have hxy : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y := Ideal.Quotient.eq.mpr h
    have hp0 : ((p : ℕ) : A ⧸ I) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]; exact hpI
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_geom_sum₂]
    simp only [map_pow]
    rw [hxy, geom_sum₂_self, hp0, zero_mul]

variable {ka} {b : ι → ka} {p : ℕ} [Fact p.Prime] [CharP ka p]

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenTruncResidue_mk (n : ℕ) (f : MvPolynomial ka ℤ) :
    cohenTruncResidue ka n (Ideal.Quotient.mk _ f) = cohenAug ka f :=
  Ideal.Quotient.lift_mk _ _ _

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenTransition_mk (n : ℕ) (f : MvPolynomial ka ℤ) :
    cohenTransition ka n (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ f :=
  Ideal.Quotient.factor_mk _ _

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenAug_X (a : ka) : cohenAug ka (MvPolynomial.X a) = a := by
  simp [cohenAug]

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenTruncResidue_surjective (n : ℕ) : Function.Surjective (cohenTruncResidue ka n) :=
  fun a => ⟨Ideal.Quotient.mk _ (MvPolynomial.X a), by rw [cohenTruncResidue_mk, cohenAug_X]⟩

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenTruncResidue_transition (n : ℕ) (x : cohenTrunc ka (n + 1)) :
    cohenTruncResidue ka n (cohenTransition ka n x) = cohenTruncResidue ka (n + 1) x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [cohenTransition_mk, cohenTruncResidue_mk, cohenTruncResidue_mk]

omit [Fact p.Prime] in
private theorem cohen_natCast_mem_ker : ((p : ℕ) : MvPolynomial ka ℤ) ∈ cohenKer ka := by
  rw [cohenKer, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]

omit [Fact p.Prime] in
private theorem cohenTrunc_pow_succ_eq_zero (n : ℕ) : (p : cohenTrunc ka n) ^ (n + 1) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (cohenKer ka ^ (n + 1))), ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow cohen_natCast_mem_ker _

private theorem cohenTrunc_pow_eq_of_residue_eq (n : ℕ) {y y' : cohenTrunc ka n}
    (h : cohenTruncResidue ka n y = cohenTruncResidue ka n y') : y ^ (p ^ n) = y' ^ (p ^ n) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨f', rfl⟩ := Ideal.Quotient.mk_surjective y'
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq]
  refine cohen_pow_sub_mem_pow _ Fact.out cohen_natCast_mem_ker ?_ n
  rw [cohenKer, RingHom.mem_ker, map_sub, sub_eq_zero]
  rwa [cohenTruncResidue_mk, cohenTruncResidue_mk] at h

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenLevel_X_mem (n : ℕ) (i : ι) :
    Ideal.Quotient.mk (cohenKer ka ^ (n + 1)) (MvPolynomial.X (b i)) ∈ cohenLevel ka b p n :=
  Subring.subset_closure (Or.inl ⟨i, rfl⟩)

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenLevel_gen_mem (n i : ℕ) (y : cohenTrunc ka n) (hi : i ≤ n) :
    (p : cohenTrunc ka n) ^ i * y ^ (p ^ (n - i)) ∈ cohenLevel ka b p n :=
  Subring.subset_closure (Or.inr ⟨i, y, hi, rfl⟩)

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenLevel_pow_mem (n : ℕ) (y : cohenTrunc ka n) :
    y ^ (p ^ n) ∈ cohenLevel ka b p n := by
  simpa using cohenLevel_gen_mem (b := b) n 0 y (Nat.zero_le n)

private theorem cohenRing_map_monomial {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {κ : Type*} (x : κ → R) (μ : κ →₀ ℕ) :
    f (PBasis.monomial x μ) = PBasis.monomial (fun i => f (x i)) μ := by
  unfold PBasis.monomial
  rw [map_finsuppProd]
  simp only [map_pow]

theorem cohenLevel_residue_surjective (hb : IsPBasis p b) (n : ℕ) :
    Function.Surjective ((cohenTruncResidue ka n).comp (cohenLevel ka b p n).subtype) := by
  intro a
  obtain ⟨c, -, hca⟩ := (hb.existsUnique_combination_pow n a).exists
  have hsurj := cohenTruncResidue_surjective (ka := ka) n
  let xb : ι → cohenLevel ka b p n := fun i => ⟨_, cohenLevel_X_mem n i⟩
  refine ⟨c.sum fun μ e => (⟨Function.surjInv hsurj e ^ (p ^ n), cohenLevel_pow_mem n _⟩ :
    cohenLevel ka b p n) * PBasis.monomial xb μ, ?_⟩
  rw [← hca, Finsupp.sum, RingHom.map_finsetSum]
  unfold PBasis.combination
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_mul, cohenRing_map_monomial]
  congr 1
  · show cohenTruncResidue ka n (Function.surjInv hsurj _ ^ (p ^ n)) = _
    rw [map_pow, Function.surjInv_eq hsurj]
  · congr 1
    funext i
    show cohenTruncResidue ka n (Ideal.Quotient.mk _ _) = _
    rw [cohenTruncResidue_mk, cohenAug_X]

theorem cohenTransition_mem_cohenLevel (n : ℕ) {x : cohenTrunc ka (n + 1)}
    (hx : x ∈ cohenLevel ka b p (n + 1)) : cohenTransition ka n x ∈ cohenLevel ka b p n := by
  have key : cohenLevel ka b p (n + 1) ≤ (cohenLevel ka b p n).comap (cohenTransition ka n) := by
    refine (Subring.closure_le).2 ?_
    intro c hc
    rw [SetLike.mem_coe, Subring.mem_comap]
    rcases hc with ⟨i, rfl⟩ | ⟨i, y, hi, rfl⟩
    · rw [cohenTransition_mk]
      exact cohenLevel_X_mem n i
    · rw [map_mul, map_pow, map_pow, map_natCast]
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · have e : p ^ (n + 1 - i) = p ^ (n - i) * p := by
          rw [← pow_succ]; congr 1; omega
        rw [e, pow_mul']
        exact cohenLevel_gen_mem n i _ (by omega)
      · have hi' : i = n + 1 := by omega
        subst hi'
        rw [cohenTrunc_pow_succ_eq_zero, zero_mul]
        exact zero_mem _
  exact key hx

omit [Fact p.Prime] [CharP ka p] in

private def cohenKerProp (b' : ι → ka) (p' n : ℕ) : Prop :=
  ∀ x ∈ cohenLevel ka b' p' n, cohenTruncResidue ka n x = 0 →
    ∃ c ∈ cohenLevel ka b' p' n, x = (p' : cohenTrunc ka n) * c

private def cohenProj {m n : ℕ} (h : m ≤ n) : cohenTrunc ka n →+* cohenTrunc ka m :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenProj_mk {m n : ℕ} (h : m ≤ n) (f : MvPolynomial ka ℤ) :
    cohenProj h (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ f :=
  Ideal.Quotient.factor_mk _ _

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenProj_self (n : ℕ) (x : cohenTrunc ka n) : cohenProj le_rfl x = x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [cohenProj_mk]

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenProj_transition {m n : ℕ} (h : m ≤ n) (h' : m ≤ n + 1)
    (x : cohenTrunc ka (n + 1)) : cohenProj h' x = cohenProj h (cohenTransition ka n x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [cohenTransition_mk, cohenProj_mk, cohenProj_mk]

private theorem cohen_transition_surj_of_ker (hb : IsPBasis p b) (n : ℕ)
    (hk : cohenKerProp b p n) {y : cohenTrunc ka n} (hy : y ∈ cohenLevel ka b p n) :
    ∃ x ∈ cohenLevel ka b p (n + 1), cohenTransition ka n x = y := by
  let E : Subring (cohenTrunc ka n) := (cohenLevel ka b p (n + 1)).map (cohenTransition ka n)
  have step : ∀ k : ℕ, ∀ y ∈ cohenLevel ka b p n, ∃ e ∈ E, ∃ c ∈ cohenLevel ka b p n,
      y = e + (p : cohenTrunc ka n) ^ k * c := by
    intro k
    induction k with
    | zero => intro y hy; exact ⟨0, zero_mem _, y, hy, by ring⟩
    | succ k ih =>
      intro y hy
      obtain ⟨e, he, c, hc, rfl⟩ := ih y hy
      obtain ⟨x, hxr⟩ := cohenLevel_residue_surjective hb (n + 1) (cohenTruncResidue ka n c)
      have hres : cohenTruncResidue ka n (c - cohenTransition ka n x) = 0 := by
        rw [RingHom.map_sub, cohenTruncResidue_transition]
        exact sub_eq_zero.2 hxr.symm
      obtain ⟨c', hc', hcc'⟩ := hk _ (sub_mem hc (cohenTransition_mem_cohenLevel n x.2)) hres
      refine ⟨e + (p : cohenTrunc ka n) ^ k * cohenTransition ka n x,
        add_mem he (mul_mem (pow_mem (natCast_mem _ _) _) (Subring.mem_map.2 ⟨x, x.2, rfl⟩)),
        c', hc', ?_⟩
      linear_combination (p : cohenTrunc ka n) ^ k * hcc'
  obtain ⟨e, he, c, -, hyc⟩ := step (n + 1) y hy
  rw [cohenTrunc_pow_succ_eq_zero, zero_mul, add_zero] at hyc
  obtain ⟨x, hx, rfl⟩ := Subring.mem_map.1 he
  exact ⟨x, hx, hyc.symm⟩

private theorem cohen_proj_surj (hb : IsPBasis p b) {m : ℕ} (n : ℕ) (h : m ≤ n)
    (hk : ∀ k, m ≤ k → k < n → cohenKerProp b p k) {y : cohenTrunc ka m}
    (hy : y ∈ cohenLevel ka b p m) : ∃ x ∈ cohenLevel ka b p n, cohenProj h x = y := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨y, hy, cohenProj_self m y⟩
  | succ n hmn ih =>
    obtain ⟨x, hx, hxy⟩ := ih (fun k h1 h2 => hk k h1 (by omega))
    obtain ⟨x', hx', hx'x⟩ := cohen_transition_surj_of_ker hb n (hk n hmn (by omega)) hx
    exact ⟨x', hx', by rw [cohenProj_transition hmn, hx'x, hxy]⟩

private theorem cohenRing_monomial_pow {R : Type*} [CommRing R] {κ : Type*} (x : κ → R)
    (σ : κ →₀ ℕ) (k : ℕ) :
    PBasis.monomial x σ ^ k = PBasis.monomial (fun i => x i ^ k) σ := by
  unfold PBasis.monomial
  rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm]

private theorem cohenRing_monomial_eq_pow_mul {R : Type*} [CommRing R] {κ : Type*} (q : ℕ)
    (x : κ → R) (μ : κ →₀ ℕ) :
    PBasis.monomial x μ = PBasis.monomial x (Finsupp.mapRange (· / q) (Nat.zero_div q) μ) ^ q *
      PBasis.monomial x (Finsupp.mapRange (· % q) (Nat.zero_mod q) μ) := by
  classical
  rw [cohenRing_monomial_pow]
  unfold PBasis.monomial
  rw [Finsupp.prod_of_support_subset _ Finsupp.support_mapRange _ (fun i _ => pow_zero _),
    Finsupp.prod_of_support_subset _ Finsupp.support_mapRange _ (fun i _ => pow_zero _),
    Finsupp.prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finsupp.mapRange_apply]
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

private theorem cohenRing_isRestricted_mod {κ : Type*} {q : ℕ} (hq : 0 < q) (μ : κ →₀ ℕ) :
    PBasis.IsRestricted q (Finsupp.mapRange (· % q) (Nat.zero_mod q) μ) :=
  fun i => by simpa using Nat.mod_lt _ hq

private theorem cohen_add_pow_sub {R : Type*} [CommRing R] (q : ℕ) (y z : R) :
    (y + z) ^ q - y ^ q - z ^ q = ∑ j ∈ Finset.range (q + 1),
      (y ^ j * z ^ (q - j) * (q.choose j : R) - (if j = q then y ^ q else 0) -
        (if j = 0 then z ^ q else 0)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← add_pow, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp [Finset.mem_range]

set_option maxHeartbeats 900000 in
private theorem cohen_ker_step (hb : IsPBasis p b) (n : ℕ) (ih : ∀ k < n, cohenKerProp b p k) :
    cohenKerProp b p n := by
  classical
  have hp : p.Prime := Fact.out
  let Cn := cohenLevel ka b p n
  let T : AddSubgroup (cohenTrunc ka n) :=
    { carrier := {d | ∃ c ∈ Cn, d = (p : cohenTrunc ka n) * c}
      add_mem' := by
        rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
        exact ⟨c + c', add_mem hc hc', by ring⟩
      zero_mem' := ⟨0, zero_mem _, by ring⟩
      neg_mem' := by
        rintro _ ⟨c, hc, rfl⟩
        exact ⟨-c, neg_mem hc, by ring⟩ }

  have hgen : ∀ i, 1 ≤ i → i ≤ n → ∀ w : cohenTrunc ka n,
      (p : cohenTrunc ka n) ^ i * w ^ (p ^ (n - i)) ∈ T := by
    intro i hi1 hin w
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hle : n - i ≤ n := Nat.sub_le n i
    have hmem : (cohenProj hle (Ideal.Quotient.mk _ f)) ^ (p ^ (n - i)) ∈ cohenLevel ka b p (n - i) :=
      cohenLevel_pow_mem (n - i) _
    obtain ⟨x, hx, hxw⟩ := cohen_proj_surj hb n hle (fun k _ hk => ih k hk) hmem
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨(p : cohenTrunc ka n) ^ (i - 1) * Ideal.Quotient.mk _ g,
      mul_mem (pow_mem (natCast_mem _ _) _) hx, ?_⟩
    rw [cohenProj_mk, cohenProj_mk, ← map_pow, Ideal.Quotient.eq] at hxw
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hi1, ← sub_eq_zero, ← mul_sub, ← map_pow,
      ← map_sub, ← map_natCast (Ideal.Quotient.mk (cohenKer ka ^ (n + 1))), ← map_pow, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    have hJ : ((p : ℕ) : MvPolynomial ka ℤ) ^ i * (g - f ^ (p ^ (n - i))) ∈ cohenKer ka ^ (n + 1) := by
      have h2 := Ideal.mul_mem_mul (Ideal.pow_mem_pow (cohen_natCast_mem_ker (ka := ka) (p := p)) i) hxw
      rwa [← pow_add, show i + (n - i + 1) = n + 1 by omega] at h2
    have e : ((p : ℕ) : MvPolynomial ka ℤ) ^ i * (f ^ (p ^ (n - i)) - g) =
        -(((p : ℕ) : MvPolynomial ka ℤ) ^ i * (g - f ^ (p ^ (n - i)))) := by ring
    rw [e]
    exact neg_mem hJ

  have hadd : ∀ y z : cohenTrunc ka n, (y + z) ^ (p ^ n) - y ^ (p ^ n) - z ^ (p ^ n) ∈ T := by
    intro y z
    have hq : p ^ n ≠ 0 := pow_ne_zero _ hp.ne_zero
    rw [cohen_add_pow_sub]
    refine AddSubgroup.sum_mem _ fun j hj => ?_
    have hjq : j ≤ p ^ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    by_cases h0 : j = 0
    · subst h0
      rw [if_neg (Ne.symm hq), if_pos rfl]
      simp
    by_cases hq' : j = p ^ n
    · subst hq'
      rw [if_pos rfl, if_neg h0]
      simp
    rw [if_neg hq', if_neg h0, sub_zero, sub_zero]
    set v := j.factorization p with hv
    have hvd : p ^ v ∣ j := Nat.ordProj_dvd j p
    have hvn : v < n := by
      by_contra hcon
      have : p ^ n ∣ j := (pow_dvd_pow p (not_lt.1 hcon)).trans hvd
      exact hq' (le_antisymm hjq (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) this))
    have hch : p ^ (n - v) ∣ (p ^ n).choose j := by
      have := Nat.ordProj_dvd ((p ^ n).choose j) p
      rwa [Nat.factorization_choose_prime_pow hp hjq h0] at this
    obtain ⟨c1, hc1⟩ := hch
    obtain ⟨j', hj'⟩ := hvd
    have hqj : p ^ n - j = p ^ v * (p ^ (n - v) - j') := by
      rw [Nat.mul_sub, ← pow_add, show v + (n - v) = n by omega, hj']
    have hw : y ^ j * z ^ (p ^ n - j) = (y ^ j' * z ^ (p ^ (n - v) - j')) ^ (p ^ (n - (n - v))) := by
      rw [show n - (n - v) = v by omega, mul_pow, ← pow_mul, ← pow_mul, hqj, hj', mul_comm j',
        mul_comm (p ^ (n - v) - j')]
    have h3 := T.nsmul_mem (hgen (n - v) (by omega) (by omega) (y ^ j' * z ^ (p ^ (n - v) - j'))) c1
    rw [nsmul_eq_mul] at h3
    convert h3 using 1
    rw [hw, hc1]
    push_cast
    ring

  let I : Ideal Cn := Ideal.span {(p : Cn)}
  have hTI : ∀ c : Cn, (c : cohenTrunc ka n) ∈ T → c ∈ I := by
    rintro c ⟨c', hc', hcc'⟩
    rw [Ideal.mem_span_singleton]
    exact ⟨⟨c', hc'⟩, Subtype.ext (by simpa using hcc')⟩
  let π := Ideal.Quotient.mk I
  have hsurj := cohenTruncResidue_surjective (ka := ka) n
  let σ := Function.surjInv hsurj
  let g0 : cohenTrunc ka n → Cn := fun y => ⟨y ^ (p ^ n), cohenLevel_pow_mem n y⟩
  have hσ : ∀ y, g0 (σ (cohenTruncResidue ka n y)) = g0 y := fun y =>
    Subtype.ext (cohenTrunc_pow_eq_of_residue_eq n (Function.surjInv_eq hsurj _))
  have hg0add : ∀ y z, π (g0 (y + z)) = π (g0 y) + π (g0 z) := by
    intro y z
    rw [← RingHom.map_add, Ideal.Quotient.eq]
    apply hTI
    have h4 := hadd y z
    rw [sub_sub] at h4
    exact h4
  have hg0mul : ∀ y z, g0 (y * z) = g0 y * g0 z := fun y z => Subtype.ext (mul_pow _ _ _)
  let φ : ka →+* Cn ⧸ I :=
    { toFun := fun a => π (g0 (σ a))
      map_one' := by
        show π (g0 (σ 1)) = 1
        rw [← map_one (cohenTruncResidue ka n), hσ,
          show g0 1 = 1 from Subtype.ext (one_pow _), map_one]
      map_mul' := fun a c => by
        show π (g0 (σ (a * c))) = π (g0 (σ a)) * π (g0 (σ c))
        rw [← Function.surjInv_eq hsurj a, ← Function.surjInv_eq hsurj c, ← map_mul, hσ, hσ, hσ,
          hg0mul, map_mul]
      map_zero' := by
        show π (g0 (σ 0)) = 0
        rw [← map_zero (cohenTruncResidue ka n), hσ,
          show g0 0 = 0 from Subtype.ext (zero_pow (pow_ne_zero _ hp.ne_zero)), map_zero]
      map_add' := fun a c => by
        show π (g0 (σ (a + c))) = π (g0 (σ a)) + π (g0 (σ c))
        rw [← Function.surjInv_eq hsurj a, ← Function.surjInv_eq hsurj c, ← RingHom.map_add, hσ, hσ, hσ,
          hg0add] }
  have hφ : ∀ y, φ (cohenTruncResidue ka n y) = π (g0 y) := fun y => by
    show π (g0 (σ _)) = _
    rw [hσ]
  let ψ : Cn ⧸ I →+* ka := Ideal.Quotient.lift I ((cohenTruncResidue ka n).comp Cn.subtype)
    (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
      rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul])
  have hψπ : ∀ c : Cn, ψ (π c) = cohenTruncResidue ka n c := fun c => Ideal.Quotient.lift_mk _ _ _
  have hψφ : ∀ a, ψ (φ a) = a ^ (p ^ n) := fun a => by
    show ψ (π (g0 (σ a))) = _
    rw [hψπ]
    show cohenTruncResidue ka n (σ a ^ (p ^ n)) = _
    rw [map_pow, Function.surjInv_eq hsurj]
  let _ : Algebra ka (Cn ⧸ I) := φ.toAlgebra
  let xR : ι → Cn ⧸ I := fun i => π ⟨_, cohenLevel_X_mem n i⟩
  have hψx : ∀ i, ψ (xR i) = b i := fun i => by
    rw [hψπ]
    show cohenTruncResidue ka n (Ideal.Quotient.mk _ _) = _
    rw [cohenTruncResidue_mk, cohenAug_X]
  have hxq : ∀ i, xR i ^ (p ^ n) = algebraMap ka (Cn ⧸ I) (b i) := fun i => by
    have hb' : b i = cohenTruncResidue ka n
        (Ideal.Quotient.mk (cohenKer ka ^ (n + 1)) (MvPolynomial.X (b i))) := by
      rw [cohenTruncResidue_mk, cohenAug_X]
    show _ = φ (b i)
    rw [hb', hφ]
    show π _ ^ _ = _
    rw [← map_pow]
    congr 1
  let V : {μ : ι →₀ ℕ // PBasis.IsRestricted (p ^ n) μ} → Cn ⧸ I := fun ν => PBasis.monomial xR ν.1
  have halg : ∀ a, algebraMap ka (Cn ⧸ I) a = φ a := fun a => rfl
  have hadj : ∀ c : Cn, π c ∈ Algebra.adjoin ka (Set.range xR) := by
    rintro ⟨c, hc⟩
    refine Subring.closure_induction
      (p := fun c hc => π ⟨c, hc⟩ ∈ Algebra.adjoin ka (Set.range xR)) ?_ ?_ ?_ ?_ ?_ ?_ hc
    · intro x hx
      rcases hx with ⟨i, rfl⟩ | ⟨i, y, hi, rfl⟩
      · exact Algebra.subset_adjoin ⟨i, rfl⟩
      · rcases Nat.eq_zero_or_pos i with h0 | hpos
        · subst h0
          have h5 : π (g0 y) ∈ Algebra.adjoin ka (Set.range xR) := by
            rw [← hφ, ← halg]
            exact Subalgebra.algebraMap_mem _ _
          convert h5 using 2
          exact Subtype.ext (by simp [g0])
        · convert (Algebra.adjoin ka (Set.range xR)).zero_mem using 1
          exact Ideal.Quotient.eq_zero_iff_mem.2 (hTI _ (hgen i hpos hi y))
    · convert (Algebra.adjoin ka (Set.range xR)).zero_mem using 1
      exact map_zero π
    · convert (Algebra.adjoin ka (Set.range xR)).one_mem using 1
      exact map_one π
    · intro x y hx hy ihx ihy
      convert add_mem ihx ihy using 1
      exact map_add π ⟨x, hx⟩ ⟨y, hy⟩
    · intro x hx ihx
      convert neg_mem ihx using 1
      exact map_neg π ⟨x, hx⟩
    · intro x y hx hy ihx ihy
      convert mul_mem ihx ihy using 1
      exact map_mul π ⟨x, hx⟩ ⟨y, hy⟩
  have hmono : ∀ μ : ι →₀ ℕ, PBasis.monomial xR μ ∈ Submodule.span ka (Set.range V) := by
    intro μ
    rw [cohenRing_monomial_eq_pow_mul (p ^ n) xR μ, cohenRing_monomial_pow,
      show (fun i => xR i ^ (p ^ n)) = fun i => algebraMap ka (Cn ⧸ I) (b i) from funext hxq,
      ← cohenRing_map_monomial (algebraMap ka (Cn ⧸ I)) b, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, cohenRing_isRestricted_mod (pow_pos hp.pos n) μ⟩, rfl⟩)
  have hall : ∀ r : Cn ⧸ I, r ∈ Submodule.span ka (Set.range V) := by
    intro r
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h7 := hadj c
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at h7
    refine Submodule.span_le.2 ?_ h7
    intro m hm
    obtain ⟨μ, rfl⟩ := Submonoid.mem_closure_range_iff.1 hm
    exact hmono μ
  have hinj : ∀ r : Cn ⧸ I, ψ r = 0 → r = 0 := by
    intro r hr
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hall r)
    let a : (ι →₀ ℕ) →₀ ka := Finsupp.embDomain (Function.Embedding.subtype _) c
    have ha : ∀ μ ∈ a.support, PBasis.IsRestricted (p ^ n) μ := by
      intro μ hμ
      rw [Finsupp.support_embDomain, Finset.mem_map] at hμ
      obtain ⟨ν, -, rfl⟩ := hμ
      exact ν.2
    have hcomb : PBasis.combination (p ^ n) b a = 0 := by
      rw [← hr, Finsupp.sum, RingHom.map_finsetSum]
      unfold PBasis.combination
      rw [Finsupp.sum_embDomain]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Algebra.smul_def, map_mul, halg, hψφ]
      show _ = _ * ψ (PBasis.monomial xR ν.1)
      rw [cohenRing_map_monomial]
      simp only [hψx, Function.Embedding.coe_subtype]
    have ha0 : a = 0 := (hb.existsUnique_combination_pow n 0).unique ⟨ha, hcomb⟩
      ⟨by simp, by simp [PBasis.combination]⟩
    rw [Finsupp.embDomain_eq_zero.1 ha0, Finsupp.sum_zero_index]
  intro x hx h0
  have h8 : π ⟨x, hx⟩ = 0 := hinj _ (by rw [hψπ]; exact h0)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h8
  obtain ⟨c, hc⟩ := h8
  exact ⟨c, c.2, by simpa using congrArg Subtype.val hc⟩

private theorem cohen_ker_all (hb : IsPBasis p b) (n : ℕ) : cohenKerProp b p n := by
  induction n using Nat.strong_induction_on with
  | _ n ih => exact cohen_ker_step hb n ih

theorem cohenLevel_transition_surjective (hb : IsPBasis p b) (n : ℕ) {y : cohenTrunc ka n}
    (hy : y ∈ cohenLevel ka b p n) :
    ∃ x ∈ cohenLevel ka b p (n + 1), cohenTransition ka n x = y := by
  exact cohen_transition_surj_of_ker hb n (cohen_ker_all hb n) hy

theorem cohenLevel_ker_residue (hb : IsPBasis p b) (n : ℕ) {x : cohenTrunc ka n}
    (hx : x ∈ cohenLevel ka b p n) (h0 : cohenTruncResidue ka n x = 0) :
    ∃ c ∈ cohenLevel ka b p n, x = (p : cohenTrunc ka n) * c := by
  exact cohen_ker_all hb n x hx h0

theorem cohenTrunc_pow_ne_zero (n : ℕ) : (p : cohenTrunc ka n) ^ n ≠ 0 := by
  intro h0
  let K := AlgebraicClosure ka
  let F : MvPolynomial ka ℤ →+* WittVector p K := MvPolynomial.eval₂Hom (Int.castRingHom _)
    (fun a => WittVector.teichmuller p (algebraMap ka K a))
  have hconst : (WittVector.constantCoeff).comp F = (algebraMap ka K).comp (cohenAug ka) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro a
      simp [F, cohenAug, WittVector.teichmuller_coeff_zero]
  have hM : ∀ f ∈ cohenKer ka, F f ∈ IsLocalRing.maximalIdeal (WittVector p K) := by
    intro f hf
    rw [IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff]
    intro hu
    have h1 := (WittVector.constantCoeff : WittVector p K →+* K).isUnit_map hu
    rw [← RingHom.comp_apply, hconst, RingHom.comp_apply, (RingHom.mem_ker).1 hf, map_zero] at h1
    exact not_isUnit_zero h1
  have hmax : IsLocalRing.maximalIdeal (WittVector p K) = Ideal.span {(p : WittVector p K)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (WittVector.irreducible p)
  have hmem : ((p : ℕ) : MvPolynomial ka ℤ) ^ n ∈ cohenKer ka ^ (n + 1) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_natCast]
    exact h0
  have h1 : F (((p : ℕ) : MvPolynomial ka ℤ) ^ n) ∈ (Ideal.span {(p : WittVector p K)}) ^ (n + 1) := by
    rw [← hmax]
    have h2 : (cohenKer ka ^ (n + 1)).map F ≤ (IsLocalRing.maximalIdeal (WittVector p K)) ^ (n + 1) := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hM) _
    exact h2 (Ideal.mem_map_of_mem F hmem)
  rw [map_pow, map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have hp0 : (p : WittVector p K) ≠ 0 := (WittVector.irreducible p).ne_zero
  have h3 : (p : WittVector p K) ^ n * (1 - p * c) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, ← hc, sub_self]
  rcases mul_eq_zero.1 h3 with h | h
  · exact pow_ne_zero _ hp0 h
  · exact (WittVector.irreducible p).not_isUnit
      (isUnit_iff_exists_inv.2 ⟨c, (sub_eq_zero.1 h).symm⟩)

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenLimit_mem_iff (x : ∀ n : ℕ, cohenTrunc ka n) :
    x ∈ cohenLimit ka b p ↔ (∀ n, x n ∈ cohenLevel ka b p n) ∧
      ∀ n, cohenTransition ka n (x (n + 1)) = x n := by
  simp only [cohenLimit, Subring.mem_inf, Subring.mem_iInf, Subring.mem_comap, RingHom.mem_eqLocus,
    RingHom.comp_apply, Pi.evalRingHom_apply]

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenLimit_level (x : cohenLimit ka b p) (n : ℕ) :
    x.1 n ∈ cohenLevel ka b p n :=
  ((cohenLimit_mem_iff x.1).1 x.2).1 n

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenLimit_transition (x : cohenLimit ka b p) (n : ℕ) :
    cohenTransition ka n (x.1 (n + 1)) = x.1 n :=
  ((cohenLimit_mem_iff x.1).1 x.2).2 n

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenLimit_res (x : cohenLimit ka b p) (n : ℕ) :
    cohenTruncResidue ka n (x.1 n) = cohenLimitResidue ka b p x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← cohenTruncResidue_transition, cohenLimit_transition, ih]

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenLimit_proj (x : cohenLimit ka b p) {k n : ℕ} (hle : k ≤ n) :
    cohenProj hle (x.1 n) = x.1 k := by
  induction n, hle using Nat.le_induction with
  | base => exact cohenProj_self k _
  | succ n hkn ih => rw [cohenProj_transition hkn, cohenLimit_transition, ih]

omit [Fact p.Prime] [CharP ka p] in
private theorem cohenLimit_apply_pow_mul (k : ℕ) (y : cohenLimit ka b p) (n : ℕ) :
    ((p : cohenLimit ka b p) ^ k * y).1 n = (p : cohenTrunc ka n) ^ k * y.1 n := by
  simp

private theorem cohenRing_inverse_eq {R : Type*} [CommRing R] {a y : R} (h : a * y = 1) :
    Ring.inverse a = y := by
  have hu : IsUnit a := isUnit_iff_exists_inv.2 ⟨y, h⟩
  calc Ring.inverse a = Ring.inverse a * (a * y) := by rw [h, mul_one]
    _ = y := by rw [← mul_assoc, Ring.inverse_mul_cancel a hu, one_mul]

private theorem cohenLevel_exists_inv (hb : IsPBasis p b) (n : ℕ) {x : cohenTrunc ka n}
    (hx : x ∈ cohenLevel ka b p n) (h0 : cohenTruncResidue ka n x ≠ 0) :
    ∃ y ∈ cohenLevel ka b p n, x * y = 1 := by
  obtain ⟨v, hv⟩ := cohenLevel_residue_surjective hb n (cohenTruncResidue ka n x)⁻¹
  have hv' : cohenTruncResidue ka n v = (cohenTruncResidue ka n x)⁻¹ := hv
  have hres : cohenTruncResidue ka n (1 - x * v) = 0 := by
    rw [RingHom.map_sub, map_one, map_mul, hv', mul_inv_cancel₀ h0, sub_self]
  obtain ⟨c, hc, hcx⟩ := cohenLevel_ker_residue hb n (sub_mem (one_mem _) (mul_mem hx v.2)) hres
  refine ⟨v * ∑ i ∈ Finset.range (n + 1), ((p : cohenTrunc ka n) * c) ^ i,
    mul_mem v.2 (sum_mem fun i _ => pow_mem (mul_mem (natCast_mem _ _) hc) _), ?_⟩
  have hxv : x * v = 1 - (p : cohenTrunc ka n) * c := by rw [← hcx]; ring
  rw [← mul_assoc, hxv, mul_neg_geom_sum, mul_pow, cohenTrunc_pow_succ_eq_zero, zero_mul, sub_zero]

private theorem cohenLevel_transition_eq_zero_of_mul (hb : IsPBasis p b) (m : ℕ)
    {x : cohenTrunc ka (m + 1)} (hx : x ∈ cohenLevel ka b p (m + 1))
    (h : (p : cohenTrunc ka (m + 1)) * x = 0) : cohenTransition ka m x = 0 := by
  have key : ∀ k ≤ m + 1, ∃ c ∈ cohenLevel ka b p (m + 1),
      x = (p : cohenTrunc ka (m + 1)) ^ k * c := by
    intro k
    induction k with
    | zero => intro _; exact ⟨x, hx, by ring⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, hc, rfl⟩ := ih (by omega)
      by_cases hc0 : cohenTruncResidue ka (m + 1) c = 0
      · obtain ⟨c', hc', rfl⟩ := cohenLevel_ker_residue hb (m + 1) hc hc0
        exact ⟨c', hc', by ring⟩
      · exfalso
        obtain ⟨y, -, hy⟩ := cohenLevel_exists_inv hb (m + 1) hc hc0
        apply cohenTrunc_pow_ne_zero (ka := ka) (p := p) (m + 1)
        have h2 : (p : cohenTrunc ka (m + 1)) ^ (k + 1) = 0 := by
          linear_combination y * h - (p : cohenTrunc ka (m + 1)) ^ (k + 1) * hy
        have e : (p : cohenTrunc ka (m + 1)) ^ (m + 1) =
            (p : cohenTrunc ka (m + 1)) ^ (k + 1) * (p : cohenTrunc ka (m + 1)) ^ (m - k) := by
          rw [← pow_add]; congr 1; omega
        rw [e, h2, zero_mul]
  obtain ⟨c, -, rfl⟩ := key (m + 1) le_rfl
  rw [map_mul, map_pow, map_natCast, cohenTrunc_pow_succ_eq_zero, zero_mul]

private theorem cohenLimit_isUnit (hb : IsPBasis p b) {x : cohenLimit ka b p}
    (hx : cohenLimitResidue ka b p x ≠ 0) : IsUnit x := by
  have hinv : ∀ n, ∃ y ∈ cohenLevel ka b p n, x.1 n * y = 1 := fun n =>
    cohenLevel_exists_inv hb n (cohenLimit_level x n) (by rw [cohenLimit_res]; exact hx)
  let y : ∀ n, cohenTrunc ka n := fun n => Ring.inverse (x.1 n)
  have hy : y ∈ cohenLimit ka b p := by
    rw [cohenLimit_mem_iff]
    refine ⟨fun n => ?_, fun n => ?_⟩
    · obtain ⟨z, hz, hxz⟩ := hinv n
      show Ring.inverse (x.1 n) ∈ _
      rw [cohenRing_inverse_eq hxz]
      exact hz
    · obtain ⟨z, hz, hxz⟩ := hinv (n + 1)
      show cohenTransition ka n (Ring.inverse (x.1 (n + 1))) = Ring.inverse (x.1 n)
      rw [cohenRing_inverse_eq hxz]
      symm
      apply cohenRing_inverse_eq
      rw [← cohenLimit_transition x n, ← map_mul, hxz, map_one]
  refine isUnit_iff_exists_inv.2 ⟨⟨y, hy⟩, Subtype.ext (funext fun n => ?_)⟩
  obtain ⟨z, hz, hxz⟩ := hinv n
  show x.1 n * Ring.inverse (x.1 n) = 1
  rw [cohenRing_inverse_eq hxz, hxz]

private theorem cohenLimit_dvd_of_res (hb : IsPBasis p b) {x : cohenLimit ka b p}
    (hx : cohenLimitResidue ka b p x = 0) :
    ∃ y : cohenLimit ka b p, x = (p : cohenLimit ka b p) * y := by
  have hc : ∀ n, ∃ c ∈ cohenLevel ka b p (n + 1),
      x.1 (n + 1) = (p : cohenTrunc ka (n + 1)) * c := fun n =>
    cohenLevel_ker_residue hb (n + 1) (cohenLimit_level x (n + 1)) (by rw [cohenLimit_res]; exact hx)
  choose c hcC hcx using hc
  let y : ∀ n, cohenTrunc ka n := fun n => cohenTransition ka n (c n)
  have hpy : ∀ n, (p : cohenTrunc ka n) * y n = x.1 n := fun n => by
    show _ * cohenTransition ka n (c n) = _
    rw [← cohenLimit_transition x n, hcx n, map_mul, map_natCast]
  have hy : y ∈ cohenLimit ka b p := by
    rw [cohenLimit_mem_iff]
    refine ⟨fun n => cohenTransition_mem_cohenLevel n (hcC n), fun n => ?_⟩
    have hd : cohenTransition ka n (y (n + 1) - c n) = 0 := by
      apply cohenLevel_transition_eq_zero_of_mul hb n
        (sub_mem (cohenTransition_mem_cohenLevel (n + 1) (hcC (n + 1))) (hcC n))
      rw [mul_sub, hpy (n + 1), hcx n, sub_self]
    rw [RingHom.map_sub, sub_eq_zero] at hd
    exact hd
  refine ⟨⟨y, hy⟩, Subtype.ext (funext fun n => ?_)⟩
  have e := cohenLimit_apply_pow_mul (ka := ka) (b := b) (p := p) 1 ⟨y, hy⟩ n
  rw [pow_one, pow_one] at e
  rw [e, hpy]

private theorem cohenLimit_pow_ne_zero (k : ℕ) : (p : cohenLimit ka b p) ^ k ≠ 0 := by
  intro h
  apply cohenTrunc_pow_ne_zero (ka := ka) (p := p) k
  have e := cohenLimit_apply_pow_mul (ka := ka) (b := b) (p := p) k 1 k
  have e0 : (0 : cohenLimit ka b p).1 k = 0 := rfl
  have e1 : (1 : cohenLimit ka b p).1 k = 1 := rfl
  rw [mul_one, h, e0, e1, mul_one] at e
  exact e.symm

private theorem cohenLimit_eq_pow_mul_unit (hb : IsPBasis p b) {x : cohenLimit ka b p}
    (hx : x ≠ 0) : ∃ k : ℕ, ∃ u : cohenLimit ka b p, IsUnit u ∧
      x = (p : cohenLimit ka b p) ^ k * u := by
  obtain ⟨N, hN⟩ : ∃ N, x.1 N ≠ 0 := by
    by_contra hcon
    rw [not_exists_not] at hcon
    exact hx (Subtype.ext (funext hcon))
  have key : ∀ k, (∃ j, ∃ u : cohenLimit ka b p, IsUnit u ∧ x = (p : cohenLimit ka b p) ^ j * u) ∨
      ∃ y, x = (p : cohenLimit ka b p) ^ k * y := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨x, by ring⟩
    | succ k ih =>
      rcases ih with h | ⟨y, hy⟩
      · exact Or.inl h
      · by_cases hy0 : cohenLimitResidue ka b p y = 0
        · obtain ⟨y', rfl⟩ := cohenLimit_dvd_of_res hb hy0
          exact Or.inr ⟨y', by rw [hy]; ring⟩
        · exact Or.inl ⟨k, y, cohenLimit_isUnit hb hy0, hy⟩
  rcases key (N + 1) with h | ⟨y, hy⟩
  · exact h
  · exfalso
    apply hN
    rw [hy, cohenLimit_apply_pow_mul, cohenTrunc_pow_succ_eq_zero, zero_mul]

private theorem cohenLimit_apply_eq_of_dvd {x y : cohenLimit ka b p} {m : ℕ}
    (h : ∃ z, x - y = (p : cohenLimit ka b p) ^ m * z) {k : ℕ} (hk : k < m) : x.1 k = y.1 k := by
  obtain ⟨z, hz⟩ := h
  have e := congrArg (fun w : cohenLimit ka b p => w.1 k) hz
  have e3 : (p : cohenTrunc ka k) ^ m =
      (p : cohenTrunc ka k) ^ (k + 1) * (p : cohenTrunc ka k) ^ (m - (k + 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [cohenLimit_apply_pow_mul, e3, cohenTrunc_pow_succ_eq_zero, zero_mul, zero_mul] at e
  have e2 : (x - y).1 k = x.1 k - y.1 k := rfl
  rw [e2, sub_eq_zero] at e
  exact e

private theorem cohenLimit_dvd_of_apply_eq_zero (hb : IsPBasis p b) :
    ∀ (n : ℕ) (z : cohenLimit ka b p), (∀ m < n, z.1 m = 0) → (p : cohenLimit ka b p) ^ n ∣ z := by
  intro n
  induction n with
  | zero => intro z _; rw [pow_zero]; exact one_dvd z
  | succ n ih =>
    intro z hz
    have h0 : cohenLimitResidue ka b p z = 0 := by
      rw [← cohenLimit_res z 0, hz 0 (Nat.succ_pos n), map_zero]
    obtain ⟨y, rfl⟩ := cohenLimit_dvd_of_res hb h0
    have hy : ∀ m < n, y.1 m = 0 := by
      intro m hm
      rw [← cohenLimit_transition y m]
      apply cohenLevel_transition_eq_zero_of_mul hb m (cohenLimit_level y (m + 1))
      have e := hz (m + 1) (by omega)
      have e2 := cohenLimit_apply_pow_mul (ka := ka) (b := b) (p := p) 1 y (m + 1)
      rw [pow_one, pow_one] at e2
      rw [← e2]
      exact e
    obtain ⟨w, rfl⟩ := ih y hy
    exact ⟨w, by ring⟩

theorem cohenLimit_isCohenRing (hb : IsPBasis p b) : IsCohenRing p (cohenLimit ka b p) := by
  have hp0 : (p : cohenLimit ka b p) ≠ 0 := by
    simpa using cohenLimit_pow_ne_zero (ka := ka) (b := b) (p := p) 1
  have hdvd : ∀ c : cohenLimit ka b p, c ∈ nonunits _ ↔ (p : cohenLimit ka b p) ∣ c := by
    intro c
    rw [_root_.mem_nonunits_iff]
    constructor
    · intro hc
      by_cases h0 : cohenLimitResidue ka b p c = 0
      · obtain ⟨y, rfl⟩ := cohenLimit_dvd_of_res hb h0
        exact dvd_mul_right _ _
      · exact absurd (cohenLimit_isUnit hb h0) hc
    · rintro ⟨y, rfl⟩ hu
      obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hu
      have e := congrArg (cohenLimitResidue ka b p) hz
      rw [map_mul, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, zero_mul, map_one] at e
      exact zero_ne_one e
  refine ⟨?_, hp0, fun c => by rw [Ideal.mem_span_singleton]; exact hdvd c, ?_⟩
  · have : Nontrivial (cohenLimit ka b p) := nontrivial_of_ne _ _ hp0
    have : NoZeroDivisors (cohenLimit ka b p) := ⟨fun {x y} hxy => by
      by_contra hcon
      obtain ⟨hx, hy⟩ := not_or.1 hcon
      obtain ⟨k, u, hu, rfl⟩ := cohenLimit_eq_pow_mul_unit hb hx
      obtain ⟨l, w, hw, rfl⟩ := cohenLimit_eq_pow_mul_unit hb hy
      have h2 : (p : cohenLimit ka b p) ^ (k + l) * (u * w) = 0 := by
        rw [← hxy]; ring
      exact cohenLimit_pow_ne_zero (k + l) ((hu.mul hw).mul_left_eq_zero.1 h2)⟩
    exact NoZeroDivisors.to_isDomain _
  · refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
    · refine Subtype.ext (funext fun m => ?_)
      have h1 := hx (m + 1)
      rw [SModEq.sub_mem, sub_zero, cohenRing_mem_pow_smul_top] at h1
      obtain ⟨z, hz⟩ := h1
      have e := cohenLimit_apply_eq_of_dvd (x := x) (y := 0) (m := m + 1) ⟨z, by rw [sub_zero, hz]⟩
        (Nat.lt_succ_self m)
      exact e
    · have hf' : ∀ {m n}, m ≤ n → ∃ z, f m - f n = (p : cohenLimit ka b p) ^ m * z := by
        intro m n h
        have h1 := hf h
        rw [SModEq.sub_mem, cohenRing_mem_pow_smul_top] at h1
        obtain ⟨z, hz⟩ := h1
        exact ⟨z, hz⟩
      let L : ∀ n, cohenTrunc ka n := fun n => (f (n + 1)).1 n
      have hL : L ∈ cohenLimit ka b p := by
        rw [cohenLimit_mem_iff]
        refine ⟨fun n => cohenLimit_level _ n, fun n => ?_⟩
        show cohenTransition ka n ((f (n + 2)).1 (n + 1)) = (f (n + 1)).1 n
        rw [cohenLimit_transition]
        exact (cohenLimit_apply_eq_of_dvd (hf' (Nat.le_succ (n + 1))) (Nat.lt_succ_self n)).symm
      refine ⟨⟨L, hL⟩, fun n => ?_⟩
      rw [SModEq.sub_mem, cohenRing_mem_pow_smul_top]
      refine cohenLimit_dvd_of_apply_eq_zero hb n _ fun m hm => ?_
      show (f n).1 m - (f (m + 1)).1 m = 0
      rw [sub_eq_zero]
      exact (cohenLimit_apply_eq_of_dvd (hf' (show m + 1 ≤ n by omega)) (Nat.lt_succ_self m)).symm

private theorem cohenLimit_exists_of_level_zero (hb : IsPBasis p b) {y : cohenTrunc ka 0}
    (hy : y ∈ cohenLevel ka b p 0) : ∃ x : cohenLimit ka b p, x.1 0 = y := by
  have hs : ∀ n (z : cohenLevel ka b p n), ∃ w ∈ cohenLevel ka b p (n + 1),
      cohenTransition ka n w = z := fun n z => cohenLevel_transition_surjective hb n z.2
  choose w hw hwz using hs
  let s : ∀ n, cohenLevel ka b p n := fun n =>
    Nat.rec (motive := fun n => cohenLevel ka b p n) ⟨y, hy⟩ (fun n z => ⟨w n z, hw n z⟩) n
  refine ⟨⟨fun n => (s n : cohenTrunc ka n), ?_⟩, rfl⟩
  rw [cohenLimit_mem_iff]
  exact ⟨fun n => (s n).2, fun n => hwz n (s n)⟩

theorem cohenLimitResidue_surjective (hb : IsPBasis p b) :
    Function.Surjective (cohenLimitResidue ka b p) := by
  intro a
  obtain ⟨y0, hy0⟩ := cohenLevel_residue_surjective hb 0 a
  obtain ⟨x, hx⟩ := cohenLimit_exists_of_level_zero hb y0.2
  refine ⟨x, ?_⟩
  rw [← cohenLimit_res x 0, hx]
  exact hy0

theorem cohenLimitResidue_ker (hb : IsPBasis p b) :
    RingHom.ker (cohenLimitResidue ka b p) = Ideal.span {(p : cohenLimit ka b p)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := cohenLimit_dvd_of_res hb hx
    exact dvd_mul_right _ _
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]

theorem cohenLimit_lift (hb : IsPBasis p b) {D : Type v} [CommRing D] [IsLocalRing D]
    [IsAdicComplete (maximalIdeal D) D] (r : ka →+* ResidueField D) :
    ∃ φ : cohenLimit ka b p →+* D, ∀ c, residue D (φ c) = r (cohenLimitResidue ka b p c) := by
  classical
  let m := maximalIdeal D
  let s : ka → D := fun a => (Ideal.Quotient.mk_surjective (r a)).choose
  have hs : ∀ a, residue D (s a) = r a := fun a => (Ideal.Quotient.mk_surjective (r a)).choose_spec
  let E : MvPolynomial ka ℤ →+* D := MvPolynomial.eval₂Hom (Int.castRingHom D) s
  have hE : (residue D).comp E = r.comp (cohenAug ka) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro a
      simp [E, cohenAug, hs]
  have hEf : ∀ f, residue D (E f) = r (cohenAug ka f) := fun f => by
    rw [← RingHom.comp_apply, hE, RingHom.comp_apply]
  have hJ : ∀ f ∈ cohenKer ka, E f ∈ m := by
    intro f hf
    rw [← IsLocalRing.residue_eq_zero_iff, hEf, (RingHom.mem_ker).1 hf, map_zero]
  have hJn : ∀ n, ∀ f ∈ cohenKer ka ^ (n + 1), E f ∈ m ^ n := by
    intro n f hf
    have h1 : (cohenKer ka ^ (n + 1)).map E ≤ m ^ (n + 1) := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hJ) _
    exact Ideal.pow_le_pow_right (Nat.le_succ n) (h1 (Ideal.mem_map_of_mem E hf))
  let χ : ∀ n, cohenTrunc ka n →+* D ⧸ m ^ n := fun n =>
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk (m ^ n)).comp E)
      (fun f hf => Ideal.Quotient.eq_zero_iff_mem.2 (hJn n f hf))
  have hχ : ∀ n f, χ n (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk (m ^ n) (E f) :=
    fun n f => Ideal.Quotient.lift_mk _ _ _
  let F : ∀ n, cohenLimit ka b p →+* D ⧸ m ^ n := fun n =>
    ((χ n).comp (Pi.evalRingHom (fun n => cohenTrunc ka n) n)).comp (cohenLimit ka b p).subtype
  have hFc : ∀ n c, F n c = χ n (c.1 n) := fun n c => rfl
  have hF : ∀ {k n : ℕ} (hle : k ≤ n), (Ideal.Quotient.factorPow m hle).comp (F n) = F k := by
    intro k n hle
    ext c
    rw [RingHom.comp_apply, hFc, hFc, ← cohenLimit_proj c hle]
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (c.1 n)
    rw [← hf, cohenProj_mk, hχ, hχ]
    exact Ideal.Quotient.factor_mk _ _
  refine ⟨IsAdicComplete.liftRingHom m F hF, fun c => ?_⟩
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (c.1 1)
  have h1 := IsAdicComplete.mk_liftRingHom m F hF 1 c
  rw [hFc, ← hf, hχ, Ideal.Quotient.eq, pow_one] at h1
  have h3 : residue D (IsAdicComplete.liftRingHom m F hF c) = residue D (E f) := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact h1
  rw [h3, hEf, ← cohenLimit_res c 1, ← hf, cohenTruncResidue_mk]

end Construction

theorem cohenRing_exists (p : ℕ) [Fact p.Prime] (ka : Type u) [Field ka] [CharP ka p] :
    ∃ (C : Type u) (_ : CommRing C) (ρ : C →+* ka), IsCohenRing p C ∧ Function.Surjective ρ ∧
      RingHom.ker ρ = Ideal.span {(p : C)} ∧
      ∀ (D : Type v) [CommRing D] [IsLocalRing D] [IsAdicComplete (maximalIdeal D) D]
        (r : ka →+* ResidueField D), ∃ φ : C →+* D, ∀ c, residue D (φ c) = r (ρ c) := by
  obtain ⟨B, hB⟩ := PBasis.exists_isPBasis (p := p) ka
  exact ⟨cohenLimit ka (Subtype.val : B → ka) p, inferInstance, cohenLimitResidue ka _ p,
    cohenLimit_isCohenRing hB, cohenLimitResidue_surjective hB, cohenLimitResidue_ker hB,
    fun D _ _ _ r => cohenLimit_lift hB r⟩

end LargeCharacteristic.Mixed

end
