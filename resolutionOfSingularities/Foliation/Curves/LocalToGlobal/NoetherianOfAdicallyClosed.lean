import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

universe u

namespace Foliation.Curves.LocalToGlobal

open MvPolynomial IsLocalRing

variable {R : Type u} [CommRing R] {σ : Type u}

lemma homogeneousComponent_mul (Q G : MvPolynomial σ R) (n : ℕ) :
    homogeneousComponent n (Q * G) =
      ∑ a ∈ Finset.range (n + 1), homogeneousComponent a Q * homogeneousComponent (n - a) G := by
  classical
  ext d
  simp only [coeff_homogeneousComponent, coeff_sum, coeff_mul]
  conv_rhs => rw [Finset.sum_comm]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hdeg : p.1.degree + p.2.degree = n := by
      rw [← hd, ← hp, map_add]
    rw [Finset.sum_eq_single p.1.degree]
    · have h2 : p.2.degree = n - p.1.degree := by omega
      simp [h2]
    · intro b _ hb
      rw [if_neg (Ne.symm hb), zero_mul]
    · intro hb
      exact absurd (Finset.mem_range.2 (by omega)) hb
  · symm
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have ha' := Finset.mem_range.1 ha
    have hdeg : p.1.degree + p.2.degree = d.degree := by rw [← hp, map_add]
    split_ifs with h1 h2 <;> first | simp | omega

lemma finsupp_prod_pow_mem_pow_degree (x : σ → R) (m : Ideal R) (hx : ∀ i, x i ∈ m) (d : σ →₀ ℕ) :
    d.prod (fun i e => x i ^ e) ∈ m ^ d.degree := by
  classical
  have h : ∏ i ∈ d.support, x i ^ d i ∈ ∏ i ∈ d.support, m ^ d i :=
    Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hx i) _
  rw [Finset.prod_pow_eq_pow_sum] at h
  have e : d.degree = ∑ i ∈ d.support, d i := rfl
  rw [e]
  simpa [Finsupp.prod] using h

lemma eval_homogeneousComponent_mem_mul_pow (x : σ → R) (m a : Ideal R) (hx : ∀ i, x i ∈ m) (F : MvPolynomial σ R)
    (hF : ∀ d, coeff d F ∈ a) (n : ℕ) :
    eval x (homogeneousComponent n F) ∈ a * m ^ n := by
  classical
  rw [homogeneousComponent_apply, map_sum]
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [Finset.mem_filter] at hd
  rw [eval_monomial]
  refine Ideal.mul_mem_mul (hF d) ?_
  rw [← hd.2]
  exact finsupp_prod_pow_mem_pow_degree x m hx d

lemma eval_homogeneousComponent_mem_pow (x : σ → R) (m : Ideal R) (hx : ∀ i, x i ∈ m) (F : MvPolynomial σ R)
    (n : ℕ) : eval x (homogeneousComponent n F) ∈ m ^ n := by
  simpa using eval_homogeneousComponent_mem_mul_pow x m ⊤ hx F (fun _ => Submodule.mem_top) n

lemma exists_isHomogeneous_eval_eq_of_mem_span_pow (x : σ → R) (n : ℕ) (y : R)
    (hy : y ∈ Ideal.span (Set.range x) ^ n) :
    ∃ H : MvPolynomial σ R, H.IsHomogeneous n ∧ eval x H = y := by
  induction n generalizing y with
  | zero => exact ⟨C y, isHomogeneous_C _ _, by simp⟩
  | succ n ih =>
    rw [pow_succ] at hy
    let S : Submodule R R := (homogeneousSubmodule σ R (n + 1)).map (aeval x).toLinearMap
    suffices h : Ideal.span (Set.range x) ^ n * Ideal.span (Set.range x) ≤ S by
      obtain ⟨H, hH, hHy⟩ := Submodule.mem_map.1 (h hy)
      exact ⟨H, (mem_homogeneousSubmodule _ _).1 hH, by simpa [coe_aeval_eq_eval] using hHy⟩
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨H, hH, rfl⟩ := ih a ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      refine Submodule.mem_map.2 ⟨H * X i, (mem_homogeneousSubmodule _ _).2
        (hH.mul (isHomogeneous_X R i)), ?_⟩
      simp
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact S.add_mem hb hc
    | smul r b _ hb =>
      rw [smul_eq_mul, mul_left_comm]
      exact S.smul_mem r hb

variable [IsLocalRing R]

def approximableIdeal (x : σ → R) (hx : ∀ i, x i ∈ maximalIdeal R) (I : Ideal R) : Ideal (MvPolynomial σ R) where
  carrier := {F | ∀ n : ℕ, eval x (homogeneousComponent n F) ∈ I ⊔ maximalIdeal R ^ (n + 1)}
  add_mem' := by
    intro F G hF hG n
    simp only [Set.mem_ofPred_eq, map_add] at hF hG ⊢
    exact add_mem (hF n) (hG n)
  zero_mem' := by intro n; simp
  smul_mem' := by
    intro c F hF n
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hF ⊢
    rw [homogeneousComponent_mul, map_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    rw [map_mul]
    have h1 := eval_homogeneousComponent_mem_pow x _ hx c a
    have h2 := hF (n - a)
    have hle : maximalIdeal R ^ a * (I ⊔ maximalIdeal R ^ (n - a + 1)) ≤
        I ⊔ maximalIdeal R ^ (n + 1) := by
      rw [Ideal.mul_sup]
      refine sup_le_sup (Ideal.mul_le_inf.trans inf_le_right) ?_
      rw [← pow_add]
      exact Ideal.pow_le_pow_right (by omega)
    exact hle (Ideal.mul_mem_mul h1 h2)

lemma mem_approximableIdeal {x : σ → R} {hx : ∀ i, x i ∈ maximalIdeal R} {I : Ideal R} {F : MvPolynomial σ R} :
    F ∈ approximableIdeal x hx I ↔ ∀ n : ℕ, eval x (homogeneousComponent n F) ∈ I ⊔ maximalIdeal R ^ (n + 1) :=
  Iff.rfl

noncomputable def degreeApproximant (x : σ → R) (I : Ideal R) (G : MvPolynomial σ R) (b : ℕ) : R :=
  open Classical in
  if h : ∃ y ∈ I, eval x (homogeneousComponent b G) - y ∈ maximalIdeal R ^ (b + 1) then
    h.choose else 0

lemma degreeApproximant_mem (x : σ → R) (I : Ideal R) (G : MvPolynomial σ R) (b : ℕ) :
    degreeApproximant x I G b ∈ I := by
  unfold degreeApproximant
  split_ifs with h
  · exact h.choose_spec.1
  · exact zero_mem _

lemma eval_homogeneousComponent_sub_degreeApproximant_mem {x : σ → R} {hx : ∀ i, x i ∈ maximalIdeal R} {I : Ideal R}
    {G : MvPolynomial σ R} (hG : G ∈ approximableIdeal x hx I) (b : ℕ) :
    eval x (homogeneousComponent b G) - degreeApproximant x I G b ∈ maximalIdeal R ^ (b + 1) := by
  have h : ∃ y ∈ I, eval x (homogeneousComponent b G) - y ∈ maximalIdeal R ^ (b + 1) := by
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hG b)
    exact ⟨y, hy, by rw [← hyz]; simpa using hz⟩
  unfold degreeApproximant
  rw [dif_pos h]
  exact h.choose_spec.2

theorem isNoetherianRing_of_fg_ideals_adicClosed (hfg : (maximalIdeal R).FG)
    (hcl : ∀ J : Ideal R, J.FG → ∀ r : R, (∀ n : ℕ, r ∈ J ⊔ maximalIdeal R ^ n) → r ∈ J) :
    IsNoetherianRing R := by
  classical
  obtain ⟨s, hs⟩ := hfg
  let x : s → R := Subtype.val
  have hxspan : Ideal.span (Set.range x) = maximalIdeal R := by
    simpa [x] using hs
  have hx : ∀ i, x i ∈ maximalIdeal R := fun i => hxspan ▸ Ideal.subset_span ⟨i, rfl⟩
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  let π : MvPolynomial s R →+* MvPolynomial s (ResidueField R) := MvPolynomial.map (residue R)
  have hπ : Function.Surjective π := MvPolynomial.map_surjective _ residue_surjective
  obtain ⟨T0, hT0⟩ : ((approximableIdeal x hx I).map π).FG := IsNoetherian.noetherian _
  have hlift : ∀ f ∈ T0, ∃ G ∈ approximableIdeal x hx I, π G = f := fun f hf =>
    (Ideal.mem_map_iff_of_surjective π hπ).1 (hT0 ▸ Submodule.subset_span hf)
  choose! Lf hLf using hlift
  let D := T0.sup fun f => (Lf f).totalDegree
  let J : Ideal R := Ideal.span ↑((T0 ×ˢ Finset.range (D + 1)).image
    fun p => degreeApproximant x I (Lf p.1) p.2)
  have hJfg : J.FG := ⟨_, rfl⟩
  have hJI : J ≤ I := by
    refine Ideal.span_le.2 fun y hy => ?_
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
    exact degreeApproximant_mem x I _ _

  have key : ∀ n : ℕ, ∀ i ∈ I, i ∈ maximalIdeal R ^ n → i ∈ J ⊔ maximalIdeal R ^ (n + 1) := by
    intro n i hiI him
    obtain ⟨H, hH, rfl⟩ := exists_isHomogeneous_eval_eq_of_mem_span_pow x n i (hxspan ▸ him)
    have hHmem : H ∈ homogeneousSubmodule s R n := (mem_homogeneousSubmodule _ _).2 hH
    have hHA : H ∈ approximableIdeal x hx I := by
      intro n'
      rw [homogeneousComponent_of_mem hHmem]
      split_ifs with h
      · exact Ideal.mem_sup_left hiI
      · simp
    have hπH : π H ∈ Ideal.span (↑T0 : Set _) := by
      rw [hT0]; exact Ideal.mem_map_of_mem π hHA
    obtain ⟨c, hc⟩ := Submodule.mem_span_finset.1 hπH
    let Q : MvPolynomial s (ResidueField R) → MvPolynomial s R := fun f => Function.surjInv hπ (c f)
    have hQ : ∀ f, π (Q f) = c f := fun f => Function.surjInv_eq hπ _
    let K := H - ∑ f ∈ T0, Q f * Lf f
    have hπK : π K = 0 := by
      have : π (∑ f ∈ T0, Q f * Lf f) = ∑ f ∈ T0, c f • f := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun f hf => ?_
        rw [map_mul, hQ, (hLf f hf).2, smul_eq_mul]
      rw [map_sub, this, hc.2, sub_self]
    have hK : ∀ d, coeff d K ∈ maximalIdeal R := by
      intro d
      have h := congrArg (coeff d) hπK
      rw [coeff_map, MvPolynomial.coeff_zero_apply] at h
      exact (residue_eq_zero_iff _).1 h
    have hdec : H = ∑ f ∈ T0, Q f * Lf f + K := by simp [K]
    have hself : eval x (homogeneousComponent n H) = eval x H := by
      rw [homogeneousComponent_eq_self hH]
    rw [← hself, hdec, map_add, map_add, map_sum, map_sum]
    refine add_mem (Ideal.sum_mem _ fun f hf => ?_) ?_
    · rw [homogeneousComponent_mul, map_sum]
      refine Ideal.sum_mem _ fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      rw [map_mul]
      have h1 := eval_homogeneousComponent_mem_pow x _ hx (Q f) a
      obtain ⟨j, hjJ, hj⟩ : ∃ j ∈ J, eval x (homogeneousComponent (n - a) (Lf f)) - j ∈
          maximalIdeal R ^ (n - a + 1) := by
        by_cases hb : n - a ≤ (Lf f).totalDegree
        · refine ⟨degreeApproximant x I (Lf f) (n - a), Ideal.subset_span ?_, eval_homogeneousComponent_sub_degreeApproximant_mem (hLf f hf).1 _⟩
          have hD : (Lf f).totalDegree ≤ D := Finset.le_sup (f := fun f => (Lf f).totalDegree) hf
          exact Finset.mem_image.2 ⟨(f, n - a), Finset.mem_product.2
            ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩
        · refine ⟨0, zero_mem _, ?_⟩
          rw [homogeneousComponent_eq_zero _ _ (by omega)]
          simp
      have hsplit : eval x (homogeneousComponent (n - a) (Lf f)) =
          j + (eval x (homogeneousComponent (n - a) (Lf f)) - j) := by ring
      rw [hsplit, mul_add]
      refine add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hjJ)) (Ideal.mem_sup_right ?_)
      have h3 := Ideal.mul_mem_mul h1 hj
      rw [← pow_add] at h3
      exact Ideal.pow_le_pow_right (by omega) h3
    · refine Ideal.mem_sup_right ?_
      have := eval_homogeneousComponent_mem_mul_pow x _ _ hx K hK n
      rwa [← pow_succ'] at this
  have hiter : ∀ n : ℕ, ∀ i ∈ I, i ∈ J ⊔ (I ⊓ maximalIdeal R ^ n) := by
    intro n
    induction n with
    | zero => intro i hi; exact Ideal.mem_sup_right ⟨hi, by simp⟩
    | succ n ih =>
      intro i hi
      obtain ⟨j, hj, i', hi', rfl⟩ := Submodule.mem_sup.1 (ih i hi)
      obtain ⟨j', hj', z, hz, hz'⟩ := Submodule.mem_sup.1 (key n i' hi'.1 hi'.2)
      have hzI : z ∈ I := by
        have : z = i' - j' := by rw [← hz']; ring
        rw [this]; exact sub_mem hi'.1 (hJI hj')
      rw [← hz', ← add_assoc]
      exact add_mem (Ideal.mem_sup_left (add_mem hj hj')) (Ideal.mem_sup_right ⟨hzI, hz⟩)
  have hIJ : I = J := by
    refine le_antisymm (fun i hi => hcl J hJfg i fun n => ?_) hJI
    have hle : J ⊔ (I ⊓ maximalIdeal R ^ n) ≤ J ⊔ maximalIdeal R ^ n :=
      sup_le_sup_left inf_le_right J
    exact hle (hiter n i hi)
  exact hIJ ▸ hJfg

end Foliation.Curves.LocalToGlobal
