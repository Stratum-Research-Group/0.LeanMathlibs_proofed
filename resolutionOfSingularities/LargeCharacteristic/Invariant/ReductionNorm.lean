import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Invariant.ReductionStepsDefs
import LargeCharacteristic.Invariant.ReductionLifts
import LargeCharacteristic.Invariant.Admissible
import LargeCharacteristic.Invariant.WeierstrassOrderOne
import LargeCharacteristic.LimitLemma.RootSplit
import LargeCharacteristic.LimitLemma.GaussValueFacts
import LargeCharacteristic.LimitLemma.SettingFacts
import LargeCharacteristic.PowerSeriesComplete
import LargeCharacteristic.Foundations.CentreIdeals
import LargeCharacteristic.CentreIdealFacts

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open LimitLemma MvPowerSeries
open scoped ENNReal NNReal

universe u

variable {p m : ℕ} {ι : Type*}

theorem reductionNorm_exists_eval {K : Type*} [Field K] {n : ℕ}
    (c0 : MvPowerSeries (Fin (n + 1)) K) (hc0 : constantCoeff c0 = 0)
    (W : Polynomial (MvPowerSeries (Fin (n + 1)) K)) (hW : IsWeierstrassPoly W)
    (θ : RootClosure (MvPowerSeries (Fin (n + 1)) K)) (hθ : Polynomial.aeval θ W = 0) :
    ∃ ev : MvPowerSeries (Fin (n + 2)) K →+* RootClosure (MvPowerSeries (Fin (n + 1)) K),
      (∀ u, ev (tailEmb K (n + 1) u) = algebraMap _ _ u) ∧
      ev (X 0 - tailEmb K (n + 1) c0) = θ ∧
      ∀ f, ∃ ρ : Polynomial (MvPowerSeries (Fin (n + 1)) K), ev f = Polynomial.aeval θ ρ := by
  classical
  have H : W.IsDistinguishedAt (IsLocalRing.maximalIdeal (MvPowerSeries (Fin (n + 1)) K)) :=
    ⟨⟨fun {i} hi => hW.2 i hi⟩, hW.1⟩
  set e := H.algEquivQuotient with he
  set g : Polynomial (MvPowerSeries (Fin (n + 1)) K) ⧸ Ideal.span {W} →ₐ[MvPowerSeries (Fin (n + 1)) K]
      RootClosure (MvPowerSeries (Fin (n + 1)) K) :=
    Ideal.Quotient.liftₐ _ (Polynomial.aeval θ) (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, hθ, mul_zero]) with hg
  set Φ := (rootShift c0).trans (MvPowerSeries.finSuccEquiv K (n + 1)) with hΦ
  have hgmk : ∀ ρ : Polynomial (MvPowerSeries (Fin (n + 1)) K),
      g (Ideal.Quotient.mk _ ρ) = Polynomial.aeval θ ρ := fun ρ => by
    rw [hg, Ideal.Quotient.liftₐ_apply]
    exact Ideal.Quotient.lift_mk _ _ _
  have hpoly : ∀ ρ : Polynomial (MvPowerSeries (Fin (n + 1)) K),
      e.symm (Ideal.Quotient.mk _ (ρ : PowerSeries (MvPowerSeries (Fin (n + 1)) K))) =
        Ideal.Quotient.mk _ ρ := fun ρ => by
    rw [AlgEquiv.symm_apply_eq, he]
    simp only [Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
    rw [Ideal.quotient_map_mkₐ]
    simp only [Ideal.Quotient.mkₐ_eq_mk, Polynomial.coeToPowerSeries.algHom_apply,
      Algebra.algebraMap_self, PowerSeries.map_id, id_eq]
  refine ⟨(g.toRingHom.comp e.symm.toRingEquiv.toRingHom).comp
    ((Ideal.Quotient.mk _).comp Φ.toRingEquiv.toRingHom), ?_, ?_, ?_⟩
  · intro u
    change g (e.symm (Ideal.Quotient.mk _ (Φ (tailEmb K (n + 1) u)))) = _
    have h1 : Φ (tailEmb K (n + 1) u) = ((Polynomial.C u : Polynomial (MvPowerSeries (Fin (n + 1)) K)) :
        PowerSeries (MvPowerSeries (Fin (n + 1)) K)) := by
      rw [hΦ, AlgEquiv.trans_apply, rootShift_tailEmb, rootSplit_finSuccEquiv_tailEmb,
        Polynomial.coe_C]
    rw [h1, hpoly, hgmk, Polynomial.aeval_C]
  · change g (e.symm (Ideal.Quotient.mk _ (Φ (X 0 - tailEmb K (n + 1) c0)))) = _
    have h1 : Φ (X 0 - tailEmb K (n + 1) c0) = ((Polynomial.X : Polynomial (MvPowerSeries (Fin (n + 1)) K)) :
        PowerSeries (MvPowerSeries (Fin (n + 1)) K)) := by
      rw [hΦ, AlgEquiv.trans_apply, rootShift_X_sub hc0, finSuccEquiv_X_zero, Polynomial.coe_X]
    rw [h1, hpoly, hgmk, Polynomial.aeval_X]
  · intro f
    obtain ⟨ρ, hρ⟩ := Ideal.Quotient.mk_surjective (e.symm (Ideal.Quotient.mk _ (Φ f)))
    refine ⟨ρ, ?_⟩
    change g (e.symm (Ideal.Quotient.mk _ (Φ f))) = _
    rw [← hρ, hgmk]

theorem reductionNorm_exists_div {k : Type*} [Field k] {n : ℕ}
    (f : Polynomial (MvPowerSeries (Fin (n + 1)) (PowerSeries k))) (hf : f.Monic)
    (hfW : ∀ j < f.natDegree, PowerSeries.constantCoeff (constantCoeff (f.coeff j)) = 0)
    (G : MvPowerSeries (Fin (n + 2)) (PowerSeries k)) :
    ∃ (r : Polynomial (MvPowerSeries (Fin (n + 1)) (PowerSeries k)))
      (h : MvPowerSeries (Fin (n + 2)) (PowerSeries k)),
      G = h * Polynomial.eval₂ (tailEmb (PowerSeries k) (n + 1)).toRingHom (X 0) f +
        Polynomial.eval₂ (tailEmb (PowerSeries k) (n + 1)).toRingHom (X 0) r := by
  classical
  have H : f.IsDistinguishedAt
      (IsLocalRing.maximalIdeal (MvPowerSeries (Fin (n + 1)) (PowerSeries k))) :=
    ⟨⟨fun {i} hi => (WeierstrassOrderOne.mem_maximalIdeal_iff _).2 (hfW i hi)⟩, hf⟩
  let Φ : MvPowerSeries (Fin (n + 2)) (PowerSeries k) ≃+*
      PowerSeries (MvPowerSeries (Fin (n + 1)) (PowerSeries k)) :=
    RingEquivClass.toRingEquiv (MvPowerSeries.finSuccEquiv (PowerSeries k) (n + 1))
  have hΦ : ∀ x, Φ x = MvPowerSeries.finSuccEquiv (PowerSeries k) (n + 1) x := fun _ => rfl
  have hcoe : ∀ q : Polynomial (MvPowerSeries (Fin (n + 1)) (PowerSeries k)),
      Φ (Polynomial.eval₂ (tailEmb (PowerSeries k) (n + 1)).toRingHom (X 0) q) =
        (q : PowerSeries (MvPowerSeries (Fin (n + 1)) (PowerSeries k))) := by
    intro q
    have h1 := Polynomial.hom_eval₂ q (tailEmb (PowerSeries k) (n + 1)).toRingHom
      Φ.toRingHom (X 0)
    have h2 : Φ.toRingHom.comp (tailEmb (PowerSeries k) (n + 1)).toRingHom = PowerSeries.C :=
      RingHom.ext fun a => by
        rw [RingHom.comp_apply]
        exact WeierstrassOrderOne.finSuccEquiv_tailEmb (n + 1) a
    change Φ.toRingHom _ = _
    rw [h1, h2]
    change Polynomial.eval₂ PowerSeries.C (Φ (X 0)) q = _
    rw [hΦ, finSuccEquiv_X_zero, Polynomial.eval₂_C_X_eq_coe]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (H.algEquivQuotient.symm (Ideal.Quotient.mk _ (Φ G)))
  have h3 : H.algEquivQuotient (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (Φ G) := by
    rw [hr, AlgEquiv.apply_symm_apply]
  simp only [Polynomial.IsDistinguishedAt.algEquivQuotient_apply] at h3
  rw [Ideal.quotient_map_mkₐ] at h3
  simp only [Ideal.Quotient.mkₐ_eq_mk, Polynomial.coeToPowerSeries.algHom_apply,
    Algebra.algebraMap_self, PowerSeries.map_id, id_eq] at h3
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h3.symm)
  refine ⟨r, Φ.symm a, Φ.injective ?_⟩
  rw [map_add, map_mul, RingEquiv.apply_symm_apply, hcoe, hcoe, ha]
  ring

theorem reductionNorm_le_of_mem_ideal {σ k E : Type*} [Fintype σ] [Field k] [Field E]
    (C : Centre σ k) (ν : RealValuation E) (ev : MvPowerSeries σ k →+* E)
    (hY : ∀ s, ((C.w s : ℝ) : WithTop ℝ) ≤ ν (ev (C.Y s))) (hnn : ∀ g, 0 ≤ ν (ev g))
    {a : ℝ} {G : MvPowerSeries σ k} (hG : G ∈ C.ideal a) : ((a : ℝ) : WithTop ℝ) ≤ ν (ev G) := by
  classical
  induction hG using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨b, hb, rfl⟩ := hg
    have key : ∀ t : Finset σ, ((∑ s ∈ t, (b s : ℝ) * C.w s : ℝ) : WithTop ℝ) ≤
        ν (ev (∏ s ∈ t, C.Y s ^ b s)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert s t hs ih =>
        rw [Finset.sum_insert hs, Finset.prod_insert hs, map_mul, AddValuation.map_mul, map_pow,
          AddValuation.map_pow, WithTop.coe_add]
        refine add_le_add ?_ ih
        rw [← nsmul_eq_mul, WithTop.coe_nsmul]
        exact nsmul_le_nsmul_right (hY s) _
    refine le_trans ?_ (key Finset.univ)
    exact WithTop.coe_le_coe.2 hb
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact le_trans (le_min hx hy) (AddValuation.map_add ν _ _)
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul, AddValuation.map_mul]
    calc ((a : ℝ) : WithTop ℝ) = 0 + ((a : ℝ) : WithTop ℝ) := (zero_add _).symm
      _ ≤ ν (ev c) + ν (ev x) := add_le_add (hnn c) hx

theorem reductionNorm_le_prod {E : Type*} [Field E] (ν : RealValuation E) {β : Type*}
    (t : Finset β) (g : β → E) (b : ℝ) (h : ∀ x ∈ t, ((b : ℝ) : WithTop ℝ) ≤ ν (g x)) :
    (((t.card : ℝ) * b : ℝ) : WithTop ℝ) ≤ ν (∏ x ∈ t, g x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, AddValuation.map_mul, Finset.card_insert_of_notMem hx]
    have e : (((t.card + 1 : ℕ) : ℝ) * b : ℝ) = b + (t.card : ℝ) * b := by push_cast; ring
    rw [e, WithTop.coe_add]
    exact add_le_add (h x (Finset.mem_insert_self x t))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem reductionNorm_prod_getElem {F M : Type*} [CommMonoid M] (l : List F) {r : ℕ}
    (hl : l.length = r) (g : F → M) :
    ∏ a : Fin r, g (l[(Fin.cast hl.symm a : ℕ)]) = (l.map g).prod := by
  rw [← Fin.prod_univ_fun_getElem l g]
  exact Fintype.prod_equiv (finCongr hl.symm) _ _ fun a => rfl

theorem reductionNorm_enum {F : Type*} [Field F] [IsAlgClosed F] (q : Polynomial F) (hq : q.Monic)
    {r : ℕ} (hr : q.natDegree = r) :
    ∃ θ : Fin r → F, q = ∏ a, (Polynomial.X - Polynomial.C (θ a)) ∧ (∀ a, θ a ∈ q.roots) ∧
      ∀ g : F → F, ∏ a, g (θ a) = (q.roots.map g).prod := by
  classical
  have hs : q.Splits := IsAlgClosed.splits q
  have hl : q.roots.toList.length = r := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, hr]
  have hml : ∀ {M : Type _} [CommMonoid M] (g : F → M),
      (q.roots.map g).prod = (q.roots.toList.map g).prod := by
    intro M _ g
    conv_lhs => rw [← Multiset.coe_toList q.roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
  refine ⟨fun a => q.roots.toList[(Fin.cast hl.symm a : ℕ)], ?_, ?_, fun g => ?_⟩
  · rw [reductionNorm_prod_getElem q.roots.toList hl (fun t => Polynomial.X - Polynomial.C t),
      ← hml]
    exact hs.eq_prod_roots_of_monic hq
  · intro a
    exact Multiset.mem_toList.1 (List.getElem_mem _)
  · rw [reductionNorm_prod_getElem q.roots.toList hl g, ← hml]

theorem reductionNorm_aeval_prod {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {r : ℕ}
    (θ : Fin r → A) (q : Polynomial R) :
    MvPolynomial.aeval θ (∏ a : Fin r, Polynomial.aeval (MvPolynomial.X a : MvPolynomial (Fin r) R) q) =
      ∏ a, Polynomial.aeval (θ a) q := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]

theorem reductionNorm_map_prod {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T) {r : ℕ}
    (q : Polynomial R) :
    MvPolynomial.map φ (∏ a : Fin r, Polynomial.aeval (MvPolynomial.X a : MvPolynomial (Fin r) R) q) =
      ∏ a : Fin r, Polynomial.aeval (MvPolynomial.X a : MvPolynomial (Fin r) T) (q.map φ) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.map_X,
    Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun x => by simp [MvPolynomial.algebraMap_eq]

theorem reductionNorm_isSymmetric {R : Type*} [CommRing R] {r : ℕ} (q : Polynomial R) :
    (∏ a : Fin r, Polynomial.aeval (MvPolynomial.X a : MvPolynomial (Fin r) R) q).IsSymmetric := by
  intro σ
  rw [map_prod]
  have e : ∀ a, MvPolynomial.rename σ (Polynomial.aeval (MvPolynomial.X a : MvPolynomial (Fin r) R) q) =
      Polynomial.aeval (MvPolynomial.X (σ a) : MvPolynomial (Fin r) R) q := fun a => by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.rename_X]
  simp_rw [e]
  exact Equiv.prod_comp σ (fun a => Polynomial.aeval (MvPolynomial.X a : MvPolynomial (Fin r) R) q)

theorem reductionNorm_nonneg_aeval {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    (ν : RealValuation E) (hA : ∀ a : A, 0 ≤ ν (algebraMap A E a)) {θ : E} (hθ : IsIntegral A θ)
    (ρ : Polynomial A) : 0 ≤ ν (Polynomial.aeval θ ρ) := by
  apply RealValuation.nonneg_of_isIntegral ν hA
  induction ρ using Polynomial.induction_on with
  | C a => simpa using isIntegral_algebraMap
  | add p q hp hq => simpa using hp.add hq
  | monomial n a _ => simpa using (isIntegral_algebraMap (x := a)).mul (hθ.pow (n + 1))

theorem reductionNorm_centreValuation_ne_top {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) {a : MvPowerSeries σ k} (ha : a ≠ 0) : centreValuation C a ≠ ⊤ := by
  rw [centreValuation_apply]
  have h := C.value_ne_top ha
  lift C.value a to ℝ≥0 using h with x
  rw [centreValuation_toWithTop_coe]
  exact WithTop.coe_ne_top

theorem reductionNorm_mem_ideal_of_value {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {g : MvPowerSeries σ k} {a : ℝ} (h : ENNReal.ofReal a ≤ C.value g) : g ∈ C.ideal a := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  rw [C.mem_ideal_iff hφ]
  intro b hb
  have hw : 0 ≤ exponentWeight C.w b :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (C.nonneg s)
  have h1 : C.value g ≤ ENNReal.ofReal (exponentWeight C.w b) := by
    rw [C.value_eq_iInf hφ]
    exact iInf₂_le b hb
  exact (ENNReal.ofReal_le_ofReal_iff hw).1 (h.trans h1)

theorem reductionNorm_mem_ideal_of_le {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {g : MvPowerSeries σ k} {a : ℝ} (h : (a : WithTop ℝ) ≤ centreValuation C g) : g ∈ C.ideal a := by
  apply reductionNorm_mem_ideal_of_value
  rw [centreValuation_apply] at h
  induction hv : C.value g using ENNReal.recTopCoe with
  | top => exact le_top
  | coe y =>
    rw [hv, centreValuation_toWithTop_coe, WithTop.coe_le_coe] at h
    rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
    exact h

theorem reductionNorm_le_centreValuation {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) {g : MvPowerSeries σ k} {a : ℝ} (ha0 : 0 ≤ a) (h : g ∈ C.ideal a) :
    ((a : ℝ) : WithTop ℝ) ≤ centreValuation C g := by
  have h1 := C.le_value (a := ⟨a, ha0⟩) h
  rw [centreValuation_apply]
  have h2 := centreValuation_toWithTop_monotone h1
  convert h2 using 1
  exact (centreValuation_toWithTop_coe ⟨a, ha0⟩).symm

theorem reductionNorm_red_eval₂ {k : Type*} [Field k] {n : ℕ}
    (f : Polynomial (MvPowerSeries (Fin n) (PowerSeries k))) :
    MvPowerSeries.map (PowerSeries.constantCoeff (R := k))
        (Polynomial.eval₂ (tailEmb (PowerSeries k) n).toRingHom (X 0) f) =
      Polynomial.eval₂ (tailEmb k n).toRingHom (X 0)
        (f.map (MvPowerSeries.map (PowerSeries.constantCoeff (R := k)))) := by
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPowerSeries.map_X]
  congr 1
  refine RingHom.ext fun g => ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tailEmb]
  exact (MvPowerSeries.rename_map _ _ g).symm

theorem reductionNorm_main [Fact p.Prime] (S : Setting.{u} p (m + 1)) (F : MonicSystem S.Lam ι)
    (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre)
    (i : ι) (hint : IsIntegral (PowerSeries S.k) (constantCoeff (c i)))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → constantCoeff (c i) * y ≠ 1)
    (ev : RootClosure S.Ser → (MvPowerSeries (Fin (m + 2)) S.k →+* RootClosure S.Ser))
    (hev1 : ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
      ∀ u, ev θ (tailEmb S.k (m + 1) u) = algebraMap _ _ u)
    (hev2 : ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
      ev θ (X 0) = θ)
    (Gt : MvPowerSeries (Fin (m + 2)) (PowerSeries S.k)) (aP : ℝ) (haP : 0 ≤ aP)
    (hGt : ENNReal.ofReal aP ≤ (plusSetting S (c i) hint hnu).nuK Gt) :
    ∃ Nm : S.Lam, ENNReal.ofReal (F.deg * aP) ≤ S.nuK Nm ∧
      algebraMap S.Ser (RootClosure S.Ser) (S.red Nm) =
        ((((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots.map
          fun θ => ev θ (MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) Gt)).prod := by
  classical
  set P := plusSetting S (c i) hint hnu with hP
  set E := RootClosure S.BB with hE
  set φ : S.BB →+* E := algebraMap S.BB E with hφ
  have hdegf : (F.f i).natDegree = F.deg := F.natDegree_eq i

  have hfW : ∀ j < (F.f i).natDegree,
      PowerSeries.constantCoeff (constantCoeff ((F.f i).coeff j)) = 0 := by
    intro j hj
    rw [hdegf] at hj
    have := congrArg (fun q => Polynomial.coeff q j) (hW i)
    simp only [MonicSystem.map_f, MonicSystem.map_deg, Polynomial.coeff_map,
      Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt hj)] at this
    rwa [Setting.red, MvPowerSeries.constantCoeff_map] at this
  obtain ⟨r, h, hdiv⟩ := reductionNorm_exists_div (F.f i) (F.monic i) hfW Gt

  obtain ⟨ν, hν⟩ := rootGaussValue_exists_extension (centreValuation S.centre)
    (fun a ha => reductionNorm_centreValuation_ne_top S.centre ha)
  have hA : ∀ u : S.BB, 0 ≤ ν (φ u) := fun u => by
    rw [hφ, hν]
    exact rootSplit_centreValuation_nonneg _ u
  have hνid : ∀ (g : S.BB) (a : ℝ), 0 ≤ a →
      (g ∈ S.centre.ideal a ↔ (a : WithTop ℝ) ≤ ν (algebraMap S.BB E g)) := by
    intro g a ha
    rw [hν]
    exact ⟨reductionNorm_le_centreValuation S.centre ha, reductionNorm_mem_ideal_of_le S.centre⟩
  set f' := (F.f i).map S.io with hf'
  have hroots1 : ∀ θ ∈ (f'.map φ).roots, (1 : WithTop ℝ) ≤ ν (θ - φ (c i)) :=
    (admissible_iff_roots (F.map S.io) c S.centre hadm.1 ν hνid).1 hadm i
  have hf'm : f'.Monic := (F.monic i).map _
  have hf'deg : f'.natDegree = F.deg := by rw [hf', (F.monic i).natDegree_map, hdegf]
  set Wp := Polynomial.taylor (c i) f' with hWp
  have hWP : IsWeierstrassPoly Wp := by
    refine ⟨?_, fun j hj => ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_taylor]
      exact hf'm
    · rw [hWp, Polynomial.natDegree_taylor, hf'deg] at hj
      have h1 : Wp.coeff (F.deg - (F.deg - j)) ∈ S.centre.ideal ((F.deg - j : ℕ) : ℝ) :=
        hadm.2 i (F.deg - j) (by omega) (Nat.sub_le F.deg j)
      rw [Nat.sub_sub_self hj.le] at h1
      have hpos : (0 : ℝ) < ((F.deg - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < F.deg - j)
      rw [← seriesMaximalIdeal_eq]
      exact S.centre.ideal_le_seriesMaximalIdeal hpos h1
  have hWroot : ∀ θ ∈ (f'.map φ).roots, Polynomial.aeval (θ - φ (c i)) Wp = 0 := by
    intro θ hθ
    have h0 := (Polynomial.mem_roots'.1 hθ).2
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hWp, Polynomial.map_taylor,
      Polynomial.taylor_eval, sub_add_cancel]
    exact h0
  set c0 : S.BB := c i - MvPowerSeries.C (constantCoeff (c i)) with hc0def
  have hc0 : constantCoeff c0 = 0 := by simp [hc0def]

  have hbound : ∀ θ ∈ (f'.map φ).roots,
      (aP : WithTop ℝ) ≤ ν (Polynomial.eval₂ (φ.comp S.io) θ r) := by
    intro θ hθ
    obtain ⟨e, he1, he2, he3⟩ := reductionNorm_exists_eval c0 hc0 Wp hWP _ (hWroot θ hθ)
    have hint' : IsIntegral S.BB (θ - φ (c i)) :=
      ⟨Wp, hWP.1, by rw [← Polynomial.aeval_def]; exact hWroot θ hθ⟩
    have hnn : ∀ g, 0 ≤ ν (e g) := fun g => by
      obtain ⟨ρ, hρ⟩ := he3 g
      rw [hρ]
      exact reductionNorm_nonneg_aeval ν hA hint' ρ
    have heT : ∀ u : S.BB, e (tailEmb S.K' (m + 1) u) = φ u := he1
    have heX : e (X 0) = θ - φ (c i) + φ c0 := by
      have e0 : (X 0 : MvPowerSeries (Fin (m + 2)) S.K') =
          (X 0 - tailEmb S.K' (m + 1) c0) + tailEmb S.K' (m + 1) c0 := by ring
      rw [e0, map_add, he2, heT]
    let Ev : MvPowerSeries (Fin (m + 2)) (PowerSeries S.k) →+* E :=
      e.comp (P.io : MvPowerSeries (Fin (m + 2)) (PowerSeries S.k) →+*
        MvPowerSeries (Fin (m + 2)) S.K')
    have hEvT : ∀ u : S.Lam, Ev (tailEmb (PowerSeries S.k) (m + 1) u) = φ (S.io u) := fun u => by
      show e (P.io (tailEmb (PowerSeries S.k) (m + 1) u)) = _
      rw [reductionLifts_io_tailEmb S (c i) hint hnu u, heT]
    have hEvX : Ev (X 0) = θ := by
      have h1 : @Eq (MvPowerSeries (Fin (m + 2)) S.K') (P.io (X 0))
          (MvPowerSeries.C (constantCoeff (c i)) + X 0) := by
        have := P.io_isExpansion.apply_X 0
        simp only [P, MonicSystem.plusSetting, Fin.cons_zero] at this
        exact this
      have hC : (MvPowerSeries.C (constantCoeff (c i)) : MvPowerSeries (Fin (m + 2)) S.K') =
          tailEmb S.K' (m + 1) (MvPowerSeries.C (constantCoeff (c i))) :=
        ((tailEmb S.K' (m + 1)).commutes _).symm
      show e (P.io (X 0)) = θ
      rw [h1, map_add, heX, hC, heT, hc0def, map_sub]
      ring
    have hEvq : ∀ q : Polynomial S.Lam,
        Ev (Polynomial.eval₂ (tailEmb (PowerSeries S.k) (m + 1)).toRingHom (X 0) q) =
          Polynomial.eval₂ (φ.comp S.io) θ q := by
      intro q
      have hc : Ev.comp (tailEmb (PowerSeries S.k) (m + 1)).toRingHom = φ.comp S.io :=
        RingHom.ext fun u => by
          simp only [RingHom.comp_apply]
          exact hEvT u
      rw [Polynomial.hom_eval₂, hc, hEvX]
    have hfz : Polynomial.eval₂ (φ.comp S.io) θ (F.f i) = 0 := by
      rw [Polynomial.eval₂_eq_eval_map, ← Polynomial.map_map]
      exact (Polynomial.mem_roots'.1 hθ).2
    have hmem : P.io Gt ∈ P.centre.ideal aP := reductionNorm_mem_ideal_of_value P.centre hGt
    have hY : ∀ s, ((P.centre.w s : ℝ) : WithTop ℝ) ≤ ν (e (P.centre.Y s)) := by
      intro s
      refine Fin.cases ?_ (fun j => ?_) s
      · have hw0 : P.centre.w 0 = 1 := by simp only [P, MonicSystem.plusSetting, Fin.cons_zero]
        have hY0 : @Eq (MvPowerSeries (Fin (m + 2)) S.K') (P.centre.Y 0)
            (X 0 - tailEmb S.K' (m + 1) c0) := by
          simp only [P, MonicSystem.plusSetting, Fin.cons_zero, hc0def]
        rw [hw0, hY0, he2]
        exact_mod_cast hroots1 θ hθ
      · have hwj : P.centre.w j.succ = S.centre.w j := by
          simp only [P, MonicSystem.plusSetting, Fin.cons_succ]
        have hYj : @Eq (MvPowerSeries (Fin (m + 2)) S.K') (P.centre.Y j.succ)
            (tailEmb S.K' (m + 1) (S.centre.Y j)) := by
          simp only [P, MonicSystem.plusSetting, Fin.cons_succ]
        rw [hwj, hYj, heT, hφ, hν]
        exact reductionNorm_le_centreValuation S.centre (S.centre.nonneg j) (S.centre.Y_mem_ideal j)
    have hbd : (aP : WithTop ℝ) ≤ ν (Ev Gt) := reductionNorm_le_of_mem_ideal P.centre ν e hY hnn hmem
    rw [hdiv, map_add, map_mul, hEvq, hEvq, hfz, mul_zero, zero_add] at hbd
    exact hbd

  obtain ⟨θ', hθ'eq, hθ'mem, -⟩ := reductionNorm_enum (f'.map φ) (hf'm.map φ)
    (by rw [hf'm.natDegree_map, hf'deg])
  set fS := ((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser)) with hfS
  have hfSm : fS.Monic := ((F.monic i).map _).map _
  obtain ⟨θ, hθeq, -, hθprod⟩ := reductionNorm_enum fS hfSm
    (by rw [hfS, ((F.monic i).map _).natDegree_map, (F.monic i).natDegree_map, hdegf])
  let _ : Algebra S.Lam E := (φ.comp S.io).toAlgebra
  have hθ'' : (F.f i).map (algebraMap S.Lam E) = ∏ a, (Polynomial.X - Polynomial.C (θ' a)) := by
    rw [← hθ'eq, hf', Polynomial.map_map]
    rfl
  obtain ⟨s, hs1, hs2⟩ := rootGaussValue_exists_symmetric_lift S.red (F.f i) (F.monic i) hdegf θ
    hθeq θ' hθ''
    (∏ a : Fin F.deg, Polynomial.aeval (MvPolynomial.X a : MvPolynomial (Fin F.deg) S.Lam) r)
    (reductionNorm_isSymmetric r)
  refine ⟨s, ?_, ?_⟩
  · rw [reductionNorm_aeval_prod] at hs2
    have h1 : (((F.deg : ℝ) * aP : ℝ) : WithTop ℝ) ≤ ν (φ (S.io s)) := by
      have e1 : φ (S.io s) = algebraMap S.Lam E s := rfl
      rw [e1, hs2]
      have := reductionNorm_le_prod ν Finset.univ (fun a => Polynomial.aeval (θ' a) r) aP
        (fun a _ => by
          rw [Polynomial.aeval_def]
          exact hbound (θ' a) (hθ'mem a))
      simpa using this
    rw [hφ, hν] at h1
    have h2 := reductionNorm_mem_ideal_of_le S.centre h1
    have hnn : 0 ≤ (F.deg : ℝ) * aP := mul_nonneg (Nat.cast_nonneg _) haP
    have h3 := S.centre.le_value (a := ⟨F.deg * aP, hnn⟩) h2
    rw [ENNReal.ofReal_eq_coe_nnreal hnn]
    exact h3
  · rw [hs1, reductionNorm_map_prod, reductionNorm_aeval_prod,
      hθprod (fun t => Polynomial.aeval t (r.map S.red))]
    congr 1
    refine Multiset.map_congr rfl fun t ht => ?_
    have hred : MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) Gt =
        MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k)) h *
          Polynomial.eval₂ (tailEmb S.k (m + 1)).toRingHom (X 0) ((F.f i).map S.red) +
        Polynomial.eval₂ (tailEmb S.k (m + 1)).toRingHom (X 0) (r.map S.red) := by
      rw [hdiv, map_add, map_mul, reductionNorm_red_eval₂, reductionNorm_red_eval₂]
      rfl
    have hroot : Polynomial.aeval t ((F.f i).map S.red) = 0 := by
      have := (Polynomial.mem_roots'.1 ht).2
      rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at this
    have hevq : ∀ q : Polynomial S.Ser,
        ev t (Polynomial.eval₂ (tailEmb S.k (m + 1)).toRingHom (X 0) q) = Polynomial.aeval t q := by
      intro q
      rw [Polynomial.hom_eval₂, Polynomial.aeval_def]
      congr 1
      · exact RingHom.ext fun u => by
          simp only [RingHom.comp_apply]
          exact hev1 t ht u
      · exact hev2 t ht
    rw [hred, map_add, map_mul, hevq, hevq, hroot, mul_zero, zero_add]

end MonicSystem

end LargeCharacteristic

end
