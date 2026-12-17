import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.FormalInverseFunction

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries

variable {σ k : Type*} [Field k]

private theorem substitution_eval₂_mem_pow [Fintype σ] {S : Type*} [CommRing S] (j : k →+* S)
    (I : Ideal S) (y : σ → S) (hy : ∀ s, y s ∈ I) {n : ℕ} (Q : MvPolynomial σ k)
    (hQ : ∀ x : σ →₀ ℕ, x.degree < n → MvPolynomial.coeff x Q = 0) :
    MvPolynomial.eval₂Hom j y Q ∈ I ^ n := by
  classical
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine Ideal.sum_mem _ fun d hd => Ideal.mul_mem_left _ _ ?_
  have hdeg : n ≤ d.degree := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 hd) (hQ d (not_le.1 h))
  refine Ideal.pow_le_pow_right hdeg ?_
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun s _ => Ideal.pow_mem_pow (hy s) _

private theorem substitution_mk_eq [Fintype σ] {S : Type*} [CommRing S] (j : k →+* S)
    (I : Ideal S) (y : σ → S) (hy : ∀ s, y s ∈ I) {n : ℕ} (F : MvPowerSeries σ k)
    (Q : MvPolynomial σ k)
    (h : ∀ x : σ →₀ ℕ, x.degree < n → MvPowerSeries.coeff x F = MvPolynomial.coeff x Q) :
    Ideal.Quotient.mk (I ^ n) (MvPolynomial.eval₂Hom j y (truncTotal n F)) =
      Ideal.Quotient.mk (I ^ n) (MvPolynomial.eval₂Hom j y Q) := by
  rw [Ideal.Quotient.eq, ← map_sub]
  refine substitution_eval₂_mem_pow j I y hy _ fun x hx => ?_
  rw [MvPolynomial.coeff_sub, coeff_truncTotal _ hx, h x hx, sub_self]

theorem substitution_existsUnique [Finite σ] {S : Type*} [CommRing S] (j : k →+* S)
    (I : Ideal S) [IsAdicComplete I S] (y : σ → S) (hy : ∀ s, y s ∈ I) :
    ∃! Φ : MvPowerSeries σ k →+* S, Φ.comp C = j ∧ (∀ s, Φ (X s) = y s) ∧
      ∀ N : ℕ, (seriesMaximalIdeal σ k ^ N).map Φ ≤ I ^ N := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  let ev : MvPolynomial σ k →+* S := MvPolynomial.eval₂Hom j y
  have hmk : ∀ n (F : MvPowerSeries σ k) (Q : MvPolynomial σ k),
      (∀ x : σ →₀ ℕ, x.degree < n → MvPowerSeries.coeff x F = MvPolynomial.coeff x Q) →
      Ideal.Quotient.mk (I ^ n) (ev (truncTotal n F)) = Ideal.Quotient.mk (I ^ n) (ev Q) :=
    fun n F Q h => substitution_mk_eq j I y hy F Q h
  let g : ∀ n : ℕ, MvPowerSeries σ k →+* S ⧸ I ^ n := fun n =>
    { toFun := fun F => Ideal.Quotient.mk (I ^ n) (ev (truncTotal n F))
      map_one' := by
        rw [hmk n 1 1 fun x _ => by rw [← MvPolynomial.coe_one, MvPolynomial.coeff_coe], map_one,
          map_one]
      map_mul' := fun F G => by
        rw [hmk n (F * G) (truncTotal n F * truncTotal n G) fun x hx =>
          (coeff_truncTotal_mul_truncTotal_eq_coeff_mul F G hx).symm, map_mul, map_mul]
      map_zero' := by simp
      map_add' := fun F G => by simp }
  have hg : ∀ n F, g n F = Ideal.Quotient.mk (I ^ n) (ev (truncTotal n F)) := fun n F => rfl
  have hf : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow I hle).comp (g n) = g m := by
    intro m n hle
    ext F
    rw [RingHom.comp_apply, hg, hg, Ideal.Quotient.factor_mk]
    exact (hmk m F (truncTotal n F) fun x hx => (coeff_truncTotal _ (by omega)).symm).symm
  let Φ : MvPowerSeries σ k →+* S := IsAdicComplete.liftRingHom I g hf
  have hΦ : ∀ n F, Ideal.Quotient.mk (I ^ n) (Φ F) = g n F := fun n F =>
    IsAdicComplete.mk_liftRingHom I g hf n F
  have hpoly : ∀ (Q : MvPolynomial σ k), Φ (Q : MvPowerSeries σ k) = ev Q := by
    intro Q
    rw [IsHausdorff.eq_iff_smodEq (I := I)]
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, hΦ, hg]
    exact hmk n _ Q fun x _ => MvPolynomial.coeff_coe Q x
  have hcont : ∀ (n : ℕ) (F : MvPowerSeries σ k),
      F ∈ seriesMaximalIdeal σ k ^ n → (Ideal.Quotient.mk (I ^ n)) (ev (truncTotal n F)) = 0 := by
    intro n F hF
    have hord := (le_seriesOrder_iff_mem_pow F n).2 hF
    rw [hmk n F 0 fun x hx => by
      rw [MvPolynomial.coeff_zero_apply]
      exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hx) hord), map_zero, map_zero]
  refine ⟨Φ, ⟨RingHom.ext fun c => ?_, fun s => ?_, fun N => ?_⟩, ?_⟩
  · rw [RingHom.comp_apply, ← MvPolynomial.coe_C, hpoly]
    exact MvPolynomial.eval₂Hom_C j y c
  · rw [← MvPolynomial.coe_X, hpoly]
    exact MvPolynomial.eval₂Hom_X' j y s
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, hΦ, hg]
    exact hcont N F hF
  · rintro Ψ ⟨hC, hX, hN⟩
    refine IsAdicComplete.eq_liftRingHom I g hf Ψ fun n => RingHom.ext fun F => ?_
    have hΨpoly : Ψ.comp MvPolynomial.coeToMvPowerSeries.ringHom = ev := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun s => ?_)
      · simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
          MvPolynomial.coe_C, ev, MvPolynomial.eval₂Hom_C]
        exact RingHom.congr_fun hC c
      · simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
          MvPolynomial.coe_X, ev, MvPolynomial.eval₂Hom_X', hX]
    have hmem : F - (truncTotal n F : MvPowerSeries σ k) ∈ seriesMaximalIdeal σ k ^ n := by
      rw [← le_seriesOrder_iff_mem_pow]
      refine nat_le_order fun x hx => ?_
      rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hx, sub_self]
    have h1 : Ψ (F - (truncTotal n F : MvPowerSeries σ k)) ∈ I ^ n :=
      hN n (Ideal.mem_map_of_mem Ψ hmem)
    rw [map_sub, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, ← RingHom.comp_apply, hΨpoly,
      ← Ideal.Quotient.eq] at h1
    rw [RingHom.comp_apply, h1, hg]

private theorem substitution_maximalIdeal_le_span [Fintype σ] :
    seriesMaximalIdeal σ k ≤ Ideal.span (Set.range (X : σ → MvPowerSeries σ k)) := by
  classical
  intro h hh
  have hU : ∀ b c : σ →₀ ℕ, b ∈ {b : σ →₀ ℕ | b ≠ 0} → b ≤ c → c ∈ {b : σ →₀ ℕ | b ≠ 0} := by
    intro b c hb hbc hc
    rw [hc] at hbc
    exact hb (nonpos_iff_eq_zero.1 hbc)
  have h1 : h ∈ Ideal.span ((fun b => (monomial b (1 : k) : MvPowerSeries σ k)) ''
      {b : σ →₀ ℕ | b ≠ 0}) := by
    refine (centreIdeal_mem_span_monomial_iff hU h).2 fun b hb hb0 => hb ?_
    rw [hb0, coeff_zero_eq_constantCoeff_apply]
    exact mem_seriesMaximalIdeal.1 hh
  refine (Ideal.span_le.2 ?_) h1
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hb
  have ht' : b t ≠ 0 := by simpa using ht
  have e : (monomial b (1 : k) : MvPowerSeries σ k) =
      X t * monomial (b - Finsupp.single t 1) 1 := by
    rw [← pow_one (X t), X_pow_eq, monomial_mul_monomial, one_mul,
      add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ht'))]
  show (monomial b (1 : k) : MvPowerSeries σ k) ∈ Ideal.span (Set.range X)
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨t, rfl⟩)

private theorem substitution_span_le [Fintype σ] :
    Ideal.span (Set.range (X : σ → MvPowerSeries σ k)) ≤ seriesMaximalIdeal σ k :=
  Ideal.span_le.2 (Set.range_subset_iff.2 X_mem_seriesMaximalIdeal)

private theorem substitution_sub_mem_pow [Fintype σ]
    (φ : MvPowerSeries σ k →+* MvPowerSeries σ k)
    (h0 : ∀ f, constantCoeff (φ f) = constantCoeff f)
    (hX : ∀ s, φ (X s) - X s ∈ seriesMaximalIdeal σ k ^ 2) :
    ∀ n, ∀ f ∈ seriesMaximalIdeal σ k ^ n, φ f - f ∈ seriesMaximalIdeal σ k ^ (n + 1) := by
  have hP0 : ∀ f, φ f - f ∈ seriesMaximalIdeal σ k := fun f =>
    mem_seriesMaximalIdeal.2 (by rw [map_sub, h0, sub_self])
  have hm : ∀ f ∈ seriesMaximalIdeal σ k, φ f ∈ seriesMaximalIdeal σ k := fun f hf =>
    mem_seriesMaximalIdeal.2 (by rw [h0]; exact mem_seriesMaximalIdeal.1 hf)
  have hprod : ∀ a c, φ (a * c) - a * c = (φ a - a) * φ c + a * (φ c - c) := fun a c => by
    rw [map_mul]; ring
  have hP1 : ∀ f ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ k)),
      φ f - f ∈ seriesMaximalIdeal σ k ^ 2 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact hX s
    | zero => simp
    | add x y _ _ hx hy =>
      have e : φ (x + y) - (x + y) = (φ x - x) + (φ y - y) := by rw [map_add]; ring
      rw [e]
      exact Ideal.add_mem _ hx hy
    | smul a x hxs hx =>
      rw [smul_eq_mul, hprod]
      refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hx)
      rw [pow_two]
      exact Ideal.mul_mem_mul (hP0 a) (hm x (substitution_span_le hxs))
  intro n
  induction n with
  | zero =>
    intro f _
    rw [zero_add, pow_one]
    exact hP0 f
  | succ n ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha c hc => ?_) (fun x y hx hy => ?_)
    · rw [hprod]
      refine Ideal.add_mem _ ?_ ?_
      · have h := Ideal.mul_mem_mul (ih a ha) (hm c hc)
        rwa [← pow_succ] at h
      · have h := Ideal.mul_mem_mul ha (hP1 c (substitution_maximalIdeal_le_span hc))
        rwa [← pow_add] at h
    · have e : φ (x + y) - (x + y) = (φ x - x) + (φ y - y) := by rw [map_add]; ring
      rw [e]
      exact Ideal.add_mem _ hx hy

private theorem substitution_exists_limit [Fintype σ] (f : ℕ → MvPowerSeries σ k)
    (hf : ∀ n, f (n + 1) - f n ∈ seriesMaximalIdeal σ k ^ n) :
    ∃ F : MvPowerSeries σ k, ∀ n, F - f n ∈ seriesMaximalIdeal σ k ^ n := by
  have hmono : ∀ i j, i ≤ j → f j - f i ∈ seriesMaximalIdeal σ k ^ i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have e : f (j + 1) - f i = (f (j + 1) - f j) + (f j - f i) := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.pow_le_pow_right hij (hf j)) ih
  let F : MvPowerSeries σ k := fun e => coeff e (f (e.degree + 1))
  refine ⟨F, fun n => ?_⟩
  rw [← le_seriesOrder_iff_mem_pow]
  refine nat_le_order fun e he => ?_
  have h1 := (le_seriesOrder_iff_mem_pow _ _).2 (hmono (e.degree + 1) n (by omega))
  have h2 := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self e.degree) h1)
  rw [map_sub, sub_eq_zero] at h2
  rw [map_sub, sub_eq_zero]
  exact h2.symm

private theorem substitution_bijective_of_near_id [Fintype σ]
    (φ : MvPowerSeries σ k →+* MvPowerSeries σ k)
    (h0 : ∀ f, constantCoeff (φ f) = constantCoeff f)
    (hX : ∀ s, φ (X s) - X s ∈ seriesMaximalIdeal σ k ^ 2) : Function.Bijective φ := by
  have key := substitution_sub_mem_pow φ h0 hX
  have hpow : ∀ n, ∀ f ∈ seriesMaximalIdeal σ k ^ n, φ f ∈ seriesMaximalIdeal σ k ^ n := by
    intro n f hf
    have e : φ f = (φ f - f) + f := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ n) (key n f hf)) hf
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    refine FormalInverseFunction.eq_zero_of_forall_mem_pow fun n => ?_
    induction n with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      have h := key n f ih
      rwa [hf, zero_sub, neg_mem_iff] at h
  · intro g
    let f : ℕ → MvPowerSeries σ k := fun n => Nat.rec 0 (fun _ F => F + (g - φ F)) n
    have hfs : ∀ n, f (n + 1) = f n + (g - φ (f n)) := fun n => rfl
    have hr : ∀ n, g - φ (f n) ∈ seriesMaximalIdeal σ k ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ n ih =>
        have e : g - φ (f (n + 1)) = -(φ (g - φ (f n)) - (g - φ (f n))) := by
          rw [hfs, map_add]; ring
        rw [e]
        exact neg_mem (key n _ ih)
    obtain ⟨F, hF⟩ := substitution_exists_limit f fun n => by
      rw [hfs, add_sub_cancel_left]; exact hr n
    refine ⟨F, eq_of_sub_eq_zero (FormalInverseFunction.eq_zero_of_forall_mem_pow fun n => ?_)⟩
    have e : φ F - g = φ (F - f n) - (g - φ (f n)) := by rw [map_sub]; ring
    rw [e]
    exact Ideal.sub_mem _ (hpow n _ (hF n)) (hr n)

private theorem substitution_constantCoeff_eq [Fintype σ]
    (φ : MvPowerSeries σ k →+* MvPowerSeries σ k)
    (hm : ∀ g ∈ seriesMaximalIdeal σ k, φ g ∈ seriesMaximalIdeal σ k) (f : MvPowerSeries σ k) :
    constantCoeff (φ f) = constantCoeff (φ (C (constantCoeff f))) := by
  have h : f - C (constantCoeff f) ∈ seriesMaximalIdeal σ k :=
    mem_seriesMaximalIdeal.2 (by rw [map_sub, constantCoeff_C, sub_self])
  have h2 := mem_seriesMaximalIdeal.1 (hm _ h)
  rwa [map_sub, map_sub, sub_eq_zero] at h2

private theorem substitution_linearPart_mul [Fintype σ] (F G : MvPowerSeries σ k)
    (hG : constantCoeff G = 0) : linearPart (F * G) = constantCoeff F • linearPart G := by
  have hF' : F - C (constantCoeff F) ∈ seriesMaximalIdeal σ k :=
    mem_seriesMaximalIdeal.2 (by rw [map_sub, constantCoeff_C, sub_self])
  have hsq : (F - C (constantCoeff F)) * G ∈ seriesMaximalIdeal σ k ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hF' (mem_seriesMaximalIdeal.2 hG)
  have ho := (le_seriesOrder_iff_mem_pow _ 2).2 hsq
  have e : F * G = C (constantCoeff F) * G + (F - C (constantCoeff F)) * G := by ring
  funext u
  have hz : coeff (Finsupp.single u 1) ((F - C (constantCoeff F)) * G) = 0 :=
    coeff_of_lt_order (lt_of_lt_of_le (by simp) ho)
  show coeff (Finsupp.single u 1) (F * G) = constantCoeff F * coeff (Finsupp.single u 1) G
  rw [e, map_add, hz, add_zero, coeff_C_mul]

theorem substitution_bijective_of_linearIndependent [Fintype σ]
    (ψ : MvPowerSeries σ k →+* MvPowerSeries σ k)
    (hm : ∀ g ∈ seriesMaximalIdeal σ k, ψ g ∈ seriesMaximalIdeal σ k)
    (hk : Function.Bijective fun c : k => constantCoeff (ψ (C c)))
    (hlin : LinearIndependent k fun s => linearPart (ψ (X s))) :
    Function.Bijective ψ := by
  classical
  let θ : k →+* k := constantCoeff.comp (ψ.comp C)
  let θe : k ≃+* k := RingEquiv.ofBijective θ hk
  have hθ : ∀ c, constantCoeff (ψ (C (θe.symm c))) = c := fun c => θe.apply_symm_apply c
  let Θ : MvPowerSeries σ k →+* MvPowerSeries σ k := MvPowerSeries.map (θe.symm : k →+* k)
  have hΘ : Function.Bijective Θ := by
    refine ⟨fun f g h => ?_, fun g => ⟨MvPowerSeries.map (θe : k →+* k) g, ?_⟩⟩
    · ext e
      have := congrArg (coeff e) h
      simp only [Θ, coeff_map] at this
      exact θe.symm.injective this
    · ext e
      simp [Θ]
  let A : Matrix σ σ k := Matrix.of fun s t => linearPart (ψ (X s)) t
  have hA : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.1 hlin
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  let B : Matrix σ σ k := A⁻¹
  have hBA : B * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hdet
  let L : MvPowerSeries σ k →ₐ[k] MvPowerSeries σ k :=
    substAlgHom (FormalInverseFunction.hasSubst_linearFamily B)
  have hLbij : Function.Bijective L := by
    rw [coe_substAlgHom]
    refine ⟨Function.LeftInverse.injective
        (g := subst (FormalInverseFunction.linearFamily A)) fun f => ?_,
      Function.RightInverse.surjective
        (g := subst (FormalInverseFunction.linearFamily A)) fun f => ?_⟩
    · exact FormalInverseFunction.subst_linearFamily_subst_linearFamily A B hBA f
    · exact FormalInverseFunction.subst_linearFamily_subst_linearFamily B A hAB f
  let Le : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k := AlgEquiv.ofBijective L hLbij
  have hLm : ∀ g ∈ seriesMaximalIdeal σ k, L g ∈ seriesMaximalIdeal σ k := fun g hg => by
    have h := FormalInverseFunction.algEquiv_mem_pow Le (n := 1) (by rwa [pow_one])
    rwa [pow_one, AlgEquiv.ofBijective_apply] at h
  have hLC : ∀ c, L (C c) = C c := fun c => by
    rw [MvPowerSeries.c_eq_algebraMap, AlgHom.commutes]
  have hLc : ∀ f, constantCoeff (L f) = constantCoeff f := by
    intro f
    refine (substitution_constantCoeff_eq (L : MvPowerSeries σ k →+* MvPowerSeries σ k) hLm f).trans ?_
    show constantCoeff (L (C (constantCoeff f))) = _
    rw [hLC, constantCoeff_C]
  let M : MvPowerSeries σ k →+* MvPowerSeries σ k :=
    Θ.comp (L : MvPowerSeries σ k →+* MvPowerSeries σ k)
  have hM : Function.Bijective M := hΘ.comp hLbij
  let ψ₁ : MvPowerSeries σ k →+* MvPowerSeries σ k := ψ.comp M
  have h0 : ∀ f, constantCoeff (ψ₁ f) = constantCoeff f := by
    intro f
    show constantCoeff (ψ (Θ (L f))) = _
    rw [substitution_constantCoeff_eq ψ hm, constantCoeff_map, hLc]
    exact hθ _
  have hY : ∀ t, constantCoeff (ψ (X t)) = 0 := fun t =>
    mem_seriesMaximalIdeal.1 (hm _ (X_mem_seriesMaximalIdeal t))
  have hψ1X : ∀ s, ψ₁ (X s) = ∑ t, ψ (C (θe.symm (B s t))) * ψ (X t) := by
    intro s
    show ψ (Θ (L (X s))) = _
    rw [substAlgHom_X]
    simp [FormalInverseFunction.linearFamily, map_sum, smul_eq_C_mul, Θ]
  have hX : ∀ s, ψ₁ (X s) - X s ∈ seriesMaximalIdeal σ k ^ 2 := by
    intro s
    refine FormalInverseFunction.mem_sq_of_linearPart_eq_zero
      (mem_seriesMaximalIdeal.2 (by rw [map_sub, h0, sub_self])) ?_
    have hlp : linearPart (ψ₁ (X s)) = fun u => ∑ t, B s t * A t u := by
      rw [hψ1X, ← linearPartMap_apply, map_sum]
      funext u
      simp only [linearPartMap_apply, substitution_linearPart_mul _ _ (hY _), Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hθ, A, Matrix.of_apply]
    have e : linearPart (ψ₁ (X s) - X s) = linearPart (ψ₁ (X s)) - linearPart (X s) :=
      map_sub (linearPartMap σ k) _ _
    rw [e, hlp, linearPart_X]
    funext u
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [← Matrix.mul_apply, hBA, Matrix.one_apply, Pi.single_apply]
    by_cases hsu : s = u
    · subst hsu; simp
    · simp [hsu, Ne.symm hsu]
  have hψ₁ : Function.Bijective ψ₁ := substitution_bijective_of_near_id ψ₁ h0 hX
  let E := Equiv.ofBijective M hM
  have hψ : ⇑ψ = ψ₁ ∘ E.symm := by
    funext x
    show ψ x = ψ (M (E.symm x))
    rw [show M (E.symm x) = x from Equiv.ofBijective_apply_symm_apply M hM x]
  rw [hψ]
  exact hψ₁.comp E.symm.bijective

end LargeCharacteristic

end
