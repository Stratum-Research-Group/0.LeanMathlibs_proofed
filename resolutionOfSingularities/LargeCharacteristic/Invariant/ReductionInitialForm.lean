import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Invariant.ReductionRootsClose
import LargeCharacteristic.LimitLemma.TauLemma

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open LimitLemma Polynomial
open scoped ENNReal NNReal

section Valuation

variable {F : Type*} [Field F] (ν : RealValuation F)

theorem reductionInit_le_prod (s : Multiset F) (t : ℝ) (hs : ∀ x ∈ s, (t : WithTop ℝ) ≤ ν x) :
    (((Multiset.card s : ℝ) * t : ℝ) : WithTop ℝ) ≤ ν s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp [AddValuation.map_one]
  | cons a s ih =>
    rw [Multiset.prod_cons, ν.map_mul, Multiset.card_cons]
    have h1 := hs a (Multiset.mem_cons_self a s)
    have h2 := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    calc ((((s.card + 1 : ℕ) : ℝ) * t : ℝ) : WithTop ℝ) =
          (t : WithTop ℝ) + (((s.card : ℝ) * t : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_add]
          congr 1
          push_cast
          ring
      _ ≤ ν a + ν s.prod := add_le_add h1 h2

theorem reductionInit_le_sum (s : Multiset F) (b : WithTop ℝ) (hs : ∀ x ∈ s, b ≤ ν x) :
    b ≤ ν s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [AddValuation.map_zero]
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact le_trans (le_min (hs a (Multiset.mem_cons_self a s))
      (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))) (ν.map_add _ _)

theorem reductionInit_le_coeff_prod (s : Multiset F) (t : ℝ)
    (hs : ∀ x ∈ s, (t : WithTop ℝ) ≤ ν x) {j : ℕ} (hj : j ≤ Multiset.card s) :
    ((((Multiset.card s - j : ℕ) : ℝ) * t : ℝ) : WithTop ℝ) ≤
      ν ((s.map fun x => Polynomial.X - Polynomial.C x).prod.coeff j) := by
  rw [Multiset.prod_X_sub_C_coeff s hj, ν.map_mul, ν.map_pow, ν.map_neg, ν.map_one, nsmul_zero,
    zero_add]
  unfold Multiset.esymm
  refine reductionInit_le_sum ν _ _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  rw [Multiset.mem_powersetCard] at hy
  have := reductionInit_le_prod ν y t fun z hz => hs z (Multiset.mem_of_le hy.1 hz)
  rwa [hy.2] at this

end Valuation

theorem reductionInit_coeff_sum_monomial {R : Type*} [Semiring R] (s : Finset ℕ) (f : ℕ → R)
    (i : ℕ) : (∑ n ∈ s, Polynomial.monomial n (f n)).coeff i = if i ∈ s then f i else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']

section WeightPart

variable {σ k : Type*} [Field k] [Fintype σ]

theorem reductionInit_coeff_weightPart (om : σ → ℝ) (t a : ℝ)
    (P : Polynomial (MvPowerSeries σ k)) (i : ℕ) :
    (tauDerivation_weightPart om t a P).coeff i = fun β =>
      if exponentWeight om β + i * t = a then MvPowerSeries.coeff β (P.coeff i) else 0 := by
  classical
  let wf : ℕ → MvPowerSeries σ k := fun n β =>
    if exponentWeight om β + n * t = a then MvPowerSeries.coeff β (P.coeff n) else 0
  have h : tauDerivation_weightPart om t a P =
      ∑ n ∈ P.support, Polynomial.monomial n (wf n) := by
    unfold tauDerivation_weightPart
    rfl
  rw [h, reductionInit_coeff_sum_monomial]
  split_ifs with hi
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hi]
    funext β
    simp only [map_zero, ite_self]
    rfl

theorem reductionInit_coeff_weightPart' (om : σ → ℝ) (t a : ℝ)
    (P : Polynomial (MvPowerSeries σ k)) (i : ℕ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β ((tauDerivation_weightPart om t a P).coeff i) =
      if exponentWeight om β + i * t = a then MvPowerSeries.coeff β (P.coeff i) else 0 := by
  rw [reductionInit_coeff_weightPart]
  rfl

theorem reductionInit_finite_weight_eq (om : σ → ℝ) (hom : ∀ s, 0 < om s) (c : ℝ) :
    {β : σ →₀ ℕ | exponentWeight om β = c}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun s => ⌈c / om s⌉₊)).subset ?_
  intro β hβ
  simp only [Set.mem_ofPred_eq] at hβ
  simp only [Set.mem_Iic]
  intro s
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  have h1 : (β s : ℝ) * om s ≤ c := by
    rw [← hβ, exponentWeight]
    exact Finset.single_le_sum (f := fun t => (β t : ℝ) * om t)
      (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hom t).le) (Finset.mem_univ s)
  have h2 : (β s : ℝ) ≤ c / om s := by
    rw [le_div_iff₀ (hom s)]
    exact h1
  exact_mod_cast h2.trans (Nat.le_ceil _)

theorem reductionInit_exists_weightPoly (om : σ → ℝ) (hom : ∀ s, 0 < om s) (t a : ℝ)
    (P : Polynomial (MvPowerSeries σ k)) :
    ∃ Q : Polynomial (MvPolynomial σ k),
      Q.map MvPolynomial.coeToMvPowerSeries.ringHom = tauDerivation_weightPart om t a P := by
  classical
  let q : ℕ → MvPolynomial σ k := fun i =>
    ∑ β ∈ (reductionInit_finite_weight_eq om hom (a - i * t)).toFinset,
      MvPolynomial.monomial β (MvPowerSeries.coeff β (P.coeff i))
  refine ⟨∑ i ∈ P.support, Polynomial.monomial i (q i), ?_⟩
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_map, reductionInit_coeff_weightPart, reductionInit_coeff_sum_monomial]
  split_ifs with hi
  · ext β
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe]
    change _ = (if exponentWeight om β + i * t = a then MvPowerSeries.coeff β (P.coeff i) else 0)
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    have hiff : β ∈ (reductionInit_finite_weight_eq om hom (a - i * t)).toFinset ↔
        exponentWeight om β + i * t = a := by
      rw [Set.Finite.mem_toFinset]
      change exponentWeight om β = a - i * t ↔ _
      constructor <;> intro h <;> linarith
    by_cases hβ : exponentWeight om β + i * t = a
    · rw [if_pos (hiff.2 hβ), if_pos hβ]
    · rw [if_neg (fun h => hβ (hiff.1 h)), if_neg hβ]
  · rw [map_zero, Polynomial.notMem_support_iff.1 hi]
    funext β
    simp only [map_zero, ite_self]
    rfl

end WeightPart

theorem reductionInit_hasseDeriv_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (r : ℕ)
    (P : Polynomial R) : Polynomial.hasseDeriv r (P.map f) = (Polynomial.hasseDeriv r P).map f := by
  ext n
  rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_map, Polynomial.coeff_map,
    Polynomial.hasseDeriv_coeff, map_mul, map_natCast]

theorem reductionInit_ev_eq {R Γ : Type*} [CommSemiring R] [CommSemiring Γ]
    (ev : Polynomial R →+* Γ) (P : Polynomial R) :
    ev P = (P.map (ev.comp Polynomial.C)).eval (ev Polynomial.X) := by
  have h : ev = Polynomial.eval₂RingHom (ev.comp Polynomial.C) (ev Polynomial.X) :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp)
  conv_lhs => rw [h]
  rw [Polynomial.eval_map]
  rfl

section Weights

variable {σ k : Type*} [Field k] [Fintype σ]

theorem reductionInit_weight_eq_zero (om : σ → ℝ) (hom : ∀ s, 0 < om s) {β : σ →₀ ℕ}
    (h : exponentWeight om β = 0) : β = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun s => (β s : ℝ) * om s)
    (fun s _ => mul_nonneg (Nat.cast_nonneg _) (hom s).le)).1 h
  ext s
  have h2 := h1 s (Finset.mem_univ s)
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact_mod_cast h3
  · exact absurd h3 (hom s).ne'

theorem reductionInit_weight_smul (om : σ → ℝ) (n : ℕ) (d : σ →₀ ℕ) :
    exponentWeight om (n • d) = n * exponentWeight om d := by
  simp [exponentWeight, Finset.mul_sum, mul_assoc]

theorem reductionInit_hasseDeriv_weightPart (om : σ → ℝ) (t W : ℝ)
    (P : Polynomial (MvPowerSeries σ k)) (r : ℕ) :
    Polynomial.hasseDeriv r (tauDerivation_weightPart om t W P) =
      tauDerivation_weightPart om t (W - r * t) (Polynomial.hasseDeriv r P) := by
  ext i β
  rw [Polynomial.hasseDeriv_coeff, ← map_natCast (MvPowerSeries.C (σ := σ) (R := k)),
    MvPowerSeries.coeff_C_mul, reductionInit_coeff_weightPart', reductionInit_coeff_weightPart',
    Polynomial.hasseDeriv_coeff]
  have hiff : exponentWeight om β + ((i + r : ℕ) : ℝ) * t = W ↔
      exponentWeight om β + (i : ℝ) * t = W - r * t := by
    push_cast
    constructor <;> intro h <;> linarith
  by_cases hc : exponentWeight om β + ((i + r : ℕ) : ℝ) * t = W
  · rw [if_pos hc, if_pos (hiff.1 hc), ← map_natCast (MvPowerSeries.C (σ := σ) (R := k)),
      MvPowerSeries.coeff_C_mul]
  · rw [if_neg hc, if_neg (fun h => hc (hiff.2 h)), mul_zero]

end Weights

theorem reductionInit_taylor_prod {K : Type*} [Field K] (r : K) (s : Multiset K) :
    Polynomial.taylor r ((s.map fun x => Polynomial.X - Polynomial.C x).prod) =
      ((s.map fun x => x - r).map fun x => Polynomial.X - Polynomial.C x).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.taylor_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.taylor_mul, ih, Multiset.map_cons,
      Multiset.map_cons, Multiset.prod_cons, map_sub, Polynomial.taylor_X, Polynomial.taylor_C,
      map_sub]
    ring

theorem reductionInit_smul_mem_support_pow {σ k : Type*} [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] (A : MvPolynomial σ k) (j : ℕ) {d : σ →₀ ℕ} (hd : d ∈ A.support) :
    (p ^ j) • d ∈ (A ^ (p ^ j)).support := by
  have : ExpChar k p := ExpChar.prime (Fact.out)
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  rw [← MvPolynomial.map_iterateFrobenius_expand p A j, MvPolynomial.coeff_map,
    MvPolynomial.coeff_expand_smul _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  exact (map_ne_zero_iff _ (iterateFrobenius k p j).injective).2 hd

section Binomial

variable {n : ℕ} {k : Type*} [Field k]

theorem reductionInit_binomial_gauss (C : Centre (Fin n) k)
    (φ : MvPowerSeries (Fin n) k ≃ₐ[k] MvPowerSeries (Fin n) k) (hφ : ∀ s, φ (C.Y s) = MvPowerSeries.X s)
    (ts : ℝ) (q : ℕ) (hq : 1 ≤ q) (A : MvPolynomial (Fin n) k)
    (hA : ∀ d ∈ A.support, exponentWeight C.w d = q * ts) :
    (((q : ℝ) * ts : ℝ) : WithTop ℝ) ≤ rootGaussValue (centreValuation C) 0 ts
      (Polynomial.X ^ q - Polynomial.C (φ.symm (A : MvPowerSeries (Fin n) k))) := by
  rw [le_rootGaussValue_iff]
  intro j
  rw [map_zero, add_zero, Polynomial.comp_X, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C]
  by_cases hjq : j = q
  · rw [hjq]
    rw [if_pos rfl, if_neg (by omega), sub_zero]
    refine le_trans ?_ (reductionRoots_centreValuation_nonneg C _)
    exact_mod_cast (by ring_nf; exact le_refl _ : (q : ℝ) * ts - q * ts ≤ 0)
  · rw [if_neg hjq]
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_pos rfl, zero_sub, AddValuation.map_neg]
      have h1 : ((q : ℝ) * ts : WithTop ℝ) ≤ centreValuation C (φ.symm (A : MvPowerSeries (Fin n) k)) := by
        refine reductionRoots_le_of_le_weight hφ fun b hb => ?_
        rw [AlgEquiv.apply_symm_apply, MvPolynomial.coeff_coe] at hb
        exact (hA b (MvPolynomial.mem_support_iff.2 hb)).ge
      refine le_trans ?_ h1
      exact_mod_cast (by simp : (q : ℝ) * ts - ((0 : ℕ) : ℝ) * ts ≤ q * ts)
    · rw [if_neg hj0, sub_zero, AddValuation.map_zero]
      exact le_top

theorem reductionInit_binomial_weightPart (C : Centre (Fin n) k)
    (φ : MvPowerSeries (Fin n) k ≃ₐ[k] MvPowerSeries (Fin n) k)
    (ts : ℝ) (q : ℕ) (hq : 1 ≤ q) (A : MvPolynomial (Fin n) k)
    (hA : ∀ d ∈ A.support, exponentWeight C.w d = q * ts) :
    (Polynomial.X ^ q - Polynomial.C A).map MvPolynomial.coeToMvPowerSeries.ringHom =
      tauDerivation_weightPart C.w ts (q * ts)
        ((Polynomial.X ^ q - Polynomial.C (φ.symm (A : MvPowerSeries (Fin n) k))).map
          φ.toRingHom) := by
  ext i β
  rw [reductionInit_coeff_weightPart', Polynomial.coeff_map, Polynomial.coeff_map,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  by_cases hiq : i = q
  · subst hiq
    have hi0 : i ≠ 0 := by omega
    simp only [if_true, hi0, if_false, sub_zero, map_one, MvPolynomial.coeff_one,
      MvPowerSeries.coeff_one]
    by_cases hβ : β = 0
    · subst hβ
      simp [exponentWeight]
    · rw [if_neg (Ne.symm hβ), if_neg hβ, ite_self]
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [hiq, if_false, if_true, zero_sub, map_neg, MvPolynomial.coeff_neg,
        show ∀ x, φ.toRingEquiv.toRingHom x = φ x from fun _ => rfl, AlgEquiv.apply_symm_apply]
      rw [MvPolynomial.coeff_coe]
      by_cases hβ : β ∈ A.support
      · rw [if_pos (by rw [hA β hβ]; simp)]
      · rw [MvPolynomial.notMem_support_iff.1 hβ]
        simp
    · simp [hiq, hi0]

end Binomial

variable {p : ℕ} [Fact p.Prime]

universe u

theorem reductionInit_maximal {m : ℕ} {ι : Type*} (S : LimitLemma.Setting.{u} p (m + 1))
    (F : MonicSystem S.Lam ι) (i : ι) (V : Centre (Fin (m + 1)) S.k)
    (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (Z : ℝ) (hZ : 0 ≤ Z)
    (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (hclose : ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
      ∀ θ' ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
        ((1 + Z : ℝ) : WithTop ℝ) ≤ ν (θ - θ'))
    (θ : RootClosure S.Ser)
    (hθ : θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots) (a : S.Ser)
    (ha0 : MvPowerSeries.constantCoeff a = 0) (ts : ℝ) (hts0 : 0 < ts) (hts : ts < 1 + Z)
    (hθa : ν (θ - algebraMap S.Ser (RootClosure S.Ser) a) = ts)
    (hmax : ∀ a' : S.Ser, MvPowerSeries.constantCoeff a' = 0 →
      ν (θ - algebraMap S.Ser (RootClosure S.Ser) a') ≤ ts)
    (φ : S.Ser ≃ₐ[S.k] S.Ser) (hφ : ∀ s, φ (V.Y s) = MvPowerSeries.X s) :
    ∃ e : ℕ, 1 ≤ e ∧ p ^ e ∣ F.deg ∧ ∃ A₁ : MvPolynomial (Fin (m + 1)) S.k,
      (∀ d ∈ A₁.support, exponentWeight (fun s => V.w s + Z) d = ((p ^ e : ℕ) : ℝ) * ts) ∧
      (∀ h : FractionRing (MvPolynomial (Fin (m + 1)) S.k),
        h ^ p ≠ algebraMap (MvPolynomial (Fin (m + 1)) S.k) _ A₁) ∧
      tauDerivation_weightPart (fun s => V.w s + Z) ts ((F.deg : ℝ) * ts)
          ((Polynomial.taylor a ((F.f i).map S.red)).map φ.toRingHom) =
        (Polynomial.X ^ (p ^ e) -
          Polynomial.C (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) ^ (F.deg / p ^ e) ∧
      ((((p ^ e : ℕ) : ℝ) * ts : ℝ) : WithTop ℝ) <
        ν ((θ - algebraMap S.Ser (RootClosure S.Ser) a) ^ (p ^ e) -
          algebraMap S.Ser (RootClosure S.Ser) (φ.symm (A₁ : MvPowerSeries (Fin (m + 1)) S.k))) := by
  classical
  set alg := algebraMap S.Ser (RootClosure S.Ser) with halg
  set C := reductionShift V Z hZ with hCdef
  have hC : ∀ s, 0 < C.w s := fun s => add_pos_of_pos_of_nonneg (hVw s).1 hZ
  have hφC : ∀ s, φ (C.Y s) = MvPowerSeries.X s := hφ
  set μ := F.deg with hμdef
  set f := (F.f i).map S.red with hfdef
  have hfm : f.Monic := (F.monic i).map _
  have hfdeg : f.natDegree = μ := by rw [hfdef, (F.monic i).natDegree_map, F.natDegree_eq i]
  set rts := (f.map alg).roots with hrts
  have hcard : Multiset.card rts = μ := by
    rw [hrts, IsAlgClosed.card_roots_eq_natDegree, hfm.natDegree_map, hfdeg]
  have hsplit : f.map alg = (rts.map fun x => Polynomial.X - Polynomial.C x).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hfm.map alg)
      IsAlgClosed.card_roots_eq_natDegree).symm
  set th' := θ - alg a with hth'

  have hroot_ts : ∀ x ∈ rts, (ts : WithTop ℝ) ≤ ν (x - alg a) := by
    intro x hx
    have h1 := hclose x hx θ hθ
    have h2 : x - alg a = (x - θ) + th' := by rw [hth']; ring
    rw [h2]
    refine le_trans (le_min ?_ hθa.ge) (ν.map_add _ _)
    exact le_trans (by exact_mod_cast hts.le) h1
  set g := Polynomial.taylor a f with hgdef
  have hgmap : g.map alg = ((rts.map fun x => x - alg a).map
      fun x => Polynomial.X - Polynomial.C x).prod := by
    rw [hgdef, Polynomial.map_taylor, hsplit, reductionInit_taylor_prod]
  have hgdeg : g.natDegree = μ := by rw [hgdef, Polynomial.natDegree_taylor, hfdeg]
  have hgmonic : g.Monic := by
    rw [Polynomial.Monic, hgdef, Polynomial.leadingCoeff_taylor]
    exact hfm

  have hgcoeff : ∀ j, j ≤ μ → ((((μ - j : ℕ) : ℝ) * ts : ℝ) : WithTop ℝ) ≤
      centreValuation C (g.coeff j) := by
    intro j hj
    rw [← hν, ← Polynomial.coeff_map, hgmap]
    have hc : Multiset.card (rts.map fun x => x - alg a) = μ := by rw [Multiset.card_map, hcard]
    have := reductionInit_le_coeff_prod ν (rts.map fun x => x - alg a) ts
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        exact hroot_ts y hy) (j := j) (by rw [hc]; exact hj)
    rwa [hc] at this
  have hgauss : ∀ r : ℕ, r ≤ μ → ((((μ : ℝ) - r) * ts : ℝ) : WithTop ℝ) ≤
      rootGaussValue (centreValuation C) 0 ts (Polynomial.hasseDeriv r g) := by
    intro r hr
    rw [le_rootGaussValue_iff]
    intro j
    rw [map_zero, add_zero, Polynomial.comp_X, Polynomial.hasseDeriv_coeff]
    by_cases hjr : j + r ≤ μ
    · have h1 := hgcoeff (j + r) hjr
      rw [AddValuation.map_mul]
      refine le_trans ?_ (le_add_of_nonneg_left (reductionRoots_centreValuation_nonneg C _))
      refine le_trans (le_of_eq ?_) h1
      congr 1
      rw [Nat.cast_sub hjr]
      push_cast
      ring
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, AddValuation.map_zero]
      exact le_top

  obtain ⟨Q0, hQ0⟩ := reductionInit_exists_weightPoly C.w hC ts ((μ : ℝ) * ts) (g.map φ.toRingHom)
  have hθint : IsIntegral S.Ser th' := by
    have hθr : Polynomial.eval₂ alg θ f = 0 := by
      have := (Polynomial.mem_roots (hfm.map alg).ne_zero).1 hθ
      rwa [Polynomial.IsRoot, Polynomial.eval_map] at this
    exact IsIntegral.sub ⟨f, hfm, hθr⟩ isIntegral_algebraMap
  obtain ⟨Γ, _, _, ev, hinj, hev⟩ := tauDerivation_exists_ev C hC φ hφC ν hν th' hθint ts hts0 hθa
  set evC := ev.comp Polynomial.C with hevC
  set ph := ev Polynomial.X with hph
  have hevP : ∀ P, ev P = (P.map evC).eval ph := fun P => reductionInit_ev_eq ev P

  have hder : ∀ r, r < μ → ev (Polynomial.hasseDeriv r Q0) = 0 := by
    intro r hr
    have hwp : (Polynomial.hasseDeriv r Q0).map MvPolynomial.coeToMvPowerSeries.ringHom =
        tauDerivation_weightPart C.w ts ((μ : ℝ) * ts - r * ts)
          ((Polynomial.hasseDeriv r g).map φ.toRingHom) := by
      rw [← reductionInit_hasseDeriv_map, hQ0, reductionInit_hasseDeriv_weightPart,
        reductionInit_hasseDeriv_map]
    have hga : (((μ : ℝ) * ts - r * ts : ℝ) : WithTop ℝ) ≤
        rootGaussValue (centreValuation C) 0 ts (Polynomial.hasseDeriv r g) := by
      refine le_trans (le_of_eq ?_) (hgauss r hr.le)
      congr 1
      ring
    have h1 := (hev _ _ _ hga hwp).2
    by_contra hne
    have h2 := h1.2 hne
    have h3 : (((μ : ℝ) * ts - r * ts : ℝ) : WithTop ℝ) <
        ν (Polynomial.aeval th' (Polynomial.hasseDeriv r g)) := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← reductionInit_hasseDeriv_map,
        ← Polynomial.taylor_coeff, hgmap, reductionInit_taylor_prod]
      have hc : Multiset.card ((rts.map fun x => x - alg a).map fun x => x - th') = μ := by
        rw [Multiset.card_map, Multiset.card_map, hcard]
      have h4 := reductionInit_le_coeff_prod ν ((rts.map fun x => x - alg a).map fun x => x - th')
        (1 + Z) (fun x hx => by
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
          have : y - alg a - th' = y - θ := by
            rw [hth']
            ring
          rw [this]
          exact hclose y hy θ hθ) (j := r) (by rw [hc]; exact hr.le)
      rw [hc] at h4
      refine lt_of_lt_of_le ?_ h4
      have h5 : (1 : ℝ) ≤ ((μ - r : ℕ) : ℝ) := by
        have : 1 ≤ μ - r := by omega
        exact_mod_cast this
      have h6 : (μ : ℝ) * ts - r * ts < ((μ - r : ℕ) : ℝ) * (1 + Z) := by
        rw [Nat.cast_sub hr.le]
        have h7 : (0 : ℝ) < (μ : ℝ) - r := by
          have : (r : ℝ) < μ := by exact_mod_cast hr
          linarith
        nlinarith
      exact_mod_cast h6
    rw [h2] at h3
    exact lt_irrefl _ h3

  have hQ0coe : ∀ j β, MvPolynomial.coeff β (Q0.coeff j) =
      if exponentWeight C.w β + j * ts = (μ : ℝ) * ts then
        MvPowerSeries.coeff β (φ (g.coeff j)) else 0 := by
    intro j β
    have h1 := congrArg (fun P => MvPowerSeries.coeff β (Polynomial.coeff P j)) hQ0
    simp only [Polynomial.coeff_map, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coeff_coe] at h1
    rw [h1, reductionInit_coeff_weightPart', Polynomial.coeff_map]
    rfl
  have hQ0top : Q0.coeff μ = 1 := by
    ext β
    rw [hQ0coe, ← hgdeg, hgmonic.coeff_natDegree, map_one, MvPowerSeries.coeff_one,
      MvPolynomial.coeff_one]
    by_cases hβ : β = 0
    · subst hβ
      simp [exponentWeight]
    · rw [if_neg hβ, if_neg (Ne.symm hβ), ite_self]
  have hQ0high : ∀ j, μ < j → Q0.coeff j = 0 := by
    intro j hj
    ext β
    rw [hQ0coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, map_zero,
      ite_self, MvPolynomial.coeff_zero_apply]
  have hQ0deg : Q0.natDegree = μ := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [hQ0top]; exact one_ne_zero)
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact hQ0high j (by exact_mod_cast hj)
  have hQ0monic : Q0.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ0deg, hQ0top]
  have hcharΓ : CharP Γ p := charP_of_injective_ringHom hinj p
  have hQ0ev : Q0.map evC = (Polynomial.X - Polynomial.C ph) ^ μ := by
    have hdeg' : (Q0.map evC).natDegree = μ := by
      rw [Polynomial.natDegree_map_eq_of_injective hinj, hQ0deg]
    have hmon' : (Q0.map evC).Monic := hQ0monic.map evC
    have htay : Polynomial.taylor ph (Q0.map evC) = Polynomial.X ^ μ := by
      ext n
      rw [Polynomial.coeff_X_pow]
      rcases lt_trichotomy n μ with hn | hn | hn
      · rw [if_neg hn.ne, Polynomial.taylor_coeff, reductionInit_hasseDeriv_map, ← hevP,
          hder n hn]
      · rw [hn, if_pos rfl]
        have h1 : (Polynomial.taylor ph (Q0.map evC)).natDegree = μ := by
          rw [Polynomial.natDegree_taylor, hdeg']
        have h2 := (Polynomial.leadingCoeff_taylor (r := ph) (f := Q0.map evC))
        rw [Polynomial.leadingCoeff, h1, hmon'.leadingCoeff] at h2
        exact h2
      · rw [if_neg hn.ne', Polynomial.coeff_eq_zero_of_natDegree_lt]
        rw [Polynomial.natDegree_taylor, hdeg']
        exact hn
    have h1 : Q0.map evC = Polynomial.taylor (-ph) (Polynomial.taylor ph (Q0.map evC)) := by
      rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
    rw [h1, htay, Polynomial.taylor_apply, Polynomial.X_pow_comp, map_neg, ← sub_eq_add_neg]

  have hpr : p.Prime := Fact.out

  have hbin : ∀ (e : ℕ) (A : MvPolynomial (Fin (m + 1)) S.k),
      (∀ d ∈ A.support, exponentWeight C.w d = ((p ^ e : ℕ) : ℝ) * ts) → evC A = ph ^ (p ^ e) →
      ((((p ^ e : ℕ) : ℝ) * ts : ℝ) : WithTop ℝ) <
        ν (th' ^ (p ^ e) - alg (φ.symm (A : MvPowerSeries (Fin (m + 1)) S.k))) := by
    intro e A hA hevA
    have hq : 1 ≤ p ^ e := Nat.one_le_pow _ _ hpr.pos
    have hg := reductionInit_binomial_gauss C φ hφC ts (p ^ e) hq A hA
    have hw := reductionInit_binomial_weightPart C φ ts (p ^ e) hq A hA
    have h := hev _ _ _ hg hw
    have hQ : ev (Polynomial.X ^ (p ^ e) - Polynomial.C A) = 0 := by
      rw [map_sub, map_pow, ← hph]
      change ph ^ (p ^ e) - evC A = 0
      rw [hevA, sub_self]
    have hval : Polynomial.aeval th' (Polynomial.X ^ (p ^ e) -
        Polynomial.C (φ.symm (A : MvPowerSeries (Fin (m + 1)) S.k))) =
        th' ^ (p ^ e) - alg (φ.symm (A : MvPowerSeries (Fin (m + 1)) S.k)) := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hval] at h
    refine lt_of_le_of_ne h.1 fun heq => ?_
    exact (h.2.1 heq.symm) hQ
  have hμ0 : μ ≠ 0 := F.deg_pos.ne'
  obtain ⟨v, u, hpu, hμvu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hμ0 p hpr.ne_one
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hμvu
    exact hμ0 hμvu
  have hexp : (Polynomial.X - Polynomial.C ph) ^ μ = Polynomial.expand Γ (p ^ v)
      ((Polynomial.X - Polynomial.C (ph ^ p ^ v)) ^ u) := by
    rw [hμvu, pow_mul, sub_pow_char_pow, map_pow (Polynomial.expand Γ (p ^ v)), map_sub,
      Polynomial.expand_X, Polynomial.expand_C, map_pow Polynomial.C]
  set j0 := (u - 1) * p ^ v with hj0
  have hcoef : evC (Q0.coeff j0) = -(ph ^ p ^ v) * (u : Γ) := by
    rw [← Polynomial.coeff_map, hQ0ev, hexp, hj0,
      Polynomial.coeff_expand_mul (Nat.pos_of_ne_zero (pow_ne_zero _ hpr.ne_zero)),
      sub_eq_add_neg, ← map_neg, Polynomial.coeff_X_add_C_pow,
      show u - (u - 1) = 1 by omega, pow_one,
      Nat.choose_symm (by omega : 1 ≤ u), Nat.choose_one_right]
  set c0 : S.k := (u : S.k) with hc0def
  have hc0 : c0 ≠ 0 := by
    rw [hc0def, Ne, CharP.cast_eq_zero_iff S.k p]
    exact hpu
  set Av := MvPolynomial.C (-c0⁻¹) * Q0.coeff j0 with hAvdef
  have hAv : evC Av = ph ^ (p ^ v) := by
    have hu : (u : Γ) = evC (MvPolynomial.C c0) := by
      rw [hc0def, map_natCast, map_natCast]
    have hCC : MvPolynomial.C (-c0⁻¹) * MvPolynomial.C c0 = (-1 : MvPolynomial (Fin (m + 1)) S.k) := by
      rw [← map_mul, neg_mul, inv_mul_cancel₀ hc0, map_neg, map_one]
    rw [hAvdef, map_mul, hcoef, hu]
    calc evC (MvPolynomial.C (-c0⁻¹)) * (-ph ^ p ^ v * evC (MvPolynomial.C c0)) =
        -ph ^ p ^ v * evC (MvPolynomial.C (-c0⁻¹) * MvPolynomial.C c0) := by
          rw [map_mul]
          ring
      _ = ph ^ (p ^ v) := by
          rw [hCC, map_neg, map_one]
          ring
  have hAvhom : ∀ d ∈ Av.support, exponentWeight C.w d = ((p ^ v : ℕ) : ℝ) * ts := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, hAvdef, MvPolynomial.coeff_C_mul] at hd
    have h1 : MvPolynomial.coeff d (Q0.coeff j0) ≠ 0 := right_ne_zero_of_mul hd
    rw [hQ0coe] at h1
    by_contra hne
    apply h1
    rw [if_neg]
    intro h2
    apply hne
    have h3 : (μ : ℝ) = ((p ^ v : ℕ) : ℝ) * u := by rw [hμvu]; push_cast; ring
    have h4 : (j0 : ℝ) = ((u : ℝ) - 1) * ((p ^ v : ℕ) : ℝ) := by
      rw [hj0, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ u)]
      push_cast
      ring
    rw [h4, h3] at h2
    linarith

  have hPv : ∃ e, ∃ A : MvPolynomial (Fin (m + 1)) S.k, evC A = ph ^ (p ^ e) := ⟨v, Av, hAv⟩
  set e₀ := Nat.find hPv with he₀def
  obtain ⟨A₁, hA₁⟩ := Nat.find_spec hPv
  rw [← he₀def] at hA₁
  have he₀v : e₀ ≤ v := Nat.find_min' hPv ⟨Av, hAv⟩
  have hA1pow : A₁ ^ (p ^ (v - e₀)) = Av := by
    apply hinj
    rw [map_pow, hA₁, hAv, ← pow_mul, ← pow_add, Nat.add_sub_cancel' he₀v]
  have hA1hom : ∀ d ∈ A₁.support, exponentWeight C.w d = ((p ^ e₀ : ℕ) : ℝ) * ts := by
    intro d hd
    have h1 := reductionInit_smul_mem_support_pow A₁ (v - e₀) hd
    rw [hA1pow] at h1
    have h2 := hAvhom _ h1
    rw [reductionInit_weight_smul] at h2
    have h3 : ((p ^ v : ℕ) : ℝ) = ((p ^ (v - e₀) : ℕ) : ℝ) * ((p ^ e₀ : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel he₀v]
    rw [h3, mul_assoc] at h2
    have h4 : (0 : ℝ) < ((p ^ (v - e₀) : ℕ) : ℝ) := by
      exact_mod_cast pow_pos hpr.pos _
    exact mul_left_cancel₀ h4.ne' h2
  have hA1const : MvPowerSeries.constantCoeff (φ.symm (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) = 0 := by
    have h1 : MvPolynomial.coeff 0 A₁ = 0 := by
      by_contra h
      have := hA1hom 0 (MvPolynomial.mem_support_iff.2 h)
      rw [exponentWeight_zero] at this
      have h5 : (0 : ℝ) < ((p ^ e₀ : ℕ) : ℝ) * ts :=
        mul_pos (by exact_mod_cast pow_pos hpr.pos _) hts0
      linarith
    have h2 : (A₁ : MvPowerSeries (Fin (m + 1)) S.k) ∈ seriesMaximalIdeal (Fin (m + 1)) S.k := by
      rw [mem_seriesMaximalIdeal, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPolynomial.coeff_coe, h1]
    have h3 := FormalInverseFunction.algEquiv_mem_pow φ.symm (n := 1) (by rw [pow_one]; exact h2)
    rw [pow_one, mem_seriesMaximalIdeal] at h3
    exact h3
  have he₀pos : 1 ≤ e₀ := by
    by_contra hlt
    have he0 : e₀ = 0 := by omega
    have h1 := hbin e₀ A₁ hA1hom hA₁
    rw [he0, pow_zero, pow_one] at h1
    have h2 := hmax (a + φ.symm (A₁ : MvPowerSeries (Fin (m + 1)) S.k))
      (by rw [map_add, ha0, hA1const, add_zero])
    have h3 : θ - alg (a + φ.symm (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) =
        th' - alg (φ.symm (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) := by
      rw [hth', map_add]
      ring
    rw [h3] at h2
    have h4 : (((1 : ℕ) : ℝ) * ts : ℝ) = ts := by simp
    rw [h4] at h1
    exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
  have hdvd : p ^ e₀ ∣ μ := by
    rw [hμvu]
    exact (pow_dvd_pow p he₀v).mul_right u
  have hQ0eq : Q0 = (Polynomial.X ^ (p ^ e₀) - Polynomial.C A₁) ^ (μ / p ^ e₀) := by
    apply Polynomial.map_injective evC hinj
    rw [hQ0ev, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, hA₁, map_pow Polynomial.C, ← sub_pow_char_pow, ← pow_mul,
      Nat.mul_div_cancel' hdvd]
  refine ⟨e₀, he₀pos, hdvd, A₁, hA1hom, ?_, ?_, hbin e₀ A₁ hA1hom hA₁⟩
  · intro h hh
    have hint : IsIntegral (MvPolynomial (Fin (m + 1)) S.k) h := by
      refine ⟨Polynomial.X ^ p - Polynomial.C A₁,
        Polynomial.monic_X_pow_sub_C _ hpr.ne_zero, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hh, sub_self]
    obtain ⟨h₀, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    have hh₀ : h₀ ^ p = A₁ := IsFractionRing.injective _ (FractionRing _) (by rw [map_pow]; exact hh)
    have hlt : e₀ - 1 < e₀ := by omega
    apply Nat.find_min hPv hlt
    refine ⟨h₀, ?_⟩
    have : ExpChar Γ p := ExpChar.prime hpr
    apply frobenius_inj Γ p
    rw [frobenius_def, frobenius_def, ← map_pow, hh₀, hA₁, ← pow_mul, ← pow_succ,
      Nat.sub_add_cancel he₀pos]
  · refine hQ0.symm.trans ?_
    rw [hQ0eq, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    rfl

end MonicSystem

end LargeCharacteristic

end
