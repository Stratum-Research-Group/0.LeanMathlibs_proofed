import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.OrthonormalFrames.GenericIntegralPoint
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.RestrictedSubrings

section
variable {κ₀ κ : Type u} [Field κ₀] [Field κ] (ι : κ₀ →+* κ) {m : ℕ}

def IsGenericPoint (w : Fin m → κ) : Prop :=
  ∀ G : MvPolynomial (Fin m) κ₀, G ≠ 0 → eval w (map ι G) ≠ 0

lemma bind₁_sub_C_bind₁_add_C {R : Type u} [CommRing R] (c : Fin m → R) (G : MvPolynomial (Fin m) R) :
    bind₁ (fun l => X l - C (c l)) (bind₁ (fun l => X l + C (c l)) G) = G := by
  rw [bind₁_bind₁]
  have : (fun l => bind₁ (fun l => X l - C (c l)) (X l + C (c l) : MvPolynomial (Fin m) R)) = X := by
    funext l; simp [bind₁_X_right]
  rw [this, bind₁_X_left]; rfl

lemma eval_bind₁ {R : Type u} [CommRing R] (w : Fin m → R) (f : Fin m → MvPolynomial (Fin m) R)
    (G : MvPolynomial (Fin m) R) : eval w (bind₁ f G) = eval (fun l => eval w (f l)) G := by
  have := eval₂Hom_bind₁ (RingHom.id R) w f G
  show eval₂ (RingHom.id R) w _ = eval₂ (RingHom.id R) (fun l => eval₂ (RingHom.id R) w (f l)) G
  simpa only [coe_eval₂Hom] using this

lemma isGenericPoint_add_map {w : Fin m → κ} (hw : IsGenericPoint ι w) (c : Fin m → κ₀) :
    IsGenericPoint ι (fun l => w l + ι (c l)) := by
  intro G hG
  set G' := bind₁ (fun l => X l + C (c l)) G
  have hG' : G' ≠ 0 := by
    intro h0; apply hG
    rw [← bind₁_sub_C_bind₁_add_C c G]; simp only [G'] at h0; rw [h0, map_zero]
  have : eval (fun l => w l + ι (c l)) (map ι G) = eval w (map ι G') := by
    rw [eval_map, eval_map]
    have := eval₂Hom_bind₁ ι w (fun l => X l + C (c l)) G
    simp only [coe_eval₂Hom] at this
    rw [this]; congr 1; funext l; simp
  rw [this]; exact hw G' hG'

theorem eq_C_of_eval_isGenericPoint_eq [Infinite κ₀] {t : Fin m → κ} (ht : IsGenericPoint ι t) (F : MvPolynomial (Fin m) κ)
    (hF : ∀ w, IsGenericPoint ι w → eval w F = eval 0 F) : F = C (eval 0 F) := by
  classical
  set H := bind₁ (fun l => C (t l) + X l) F - C (eval 0 F)
  have hH : ∀ c : Fin m → κ₀, eval (fun l => ι (c l)) H = 0 := by
    intro c
    have h1 := hF _ (isGenericPoint_add_map ι ht c)
    simp only [H, map_sub, eval_C, eval_bind₁]
    rw [sub_eq_zero, ← h1]; congr 2; funext l; simp
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq κ₀ (H.totalDegree + 1)
  have hH0 : H = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => S.map ⟨ι, ι.injective⟩)
      (fun i => ?_) (fun x hx => ?_)
    · rw [Finset.card_map, hS]; exact Nat.lt_succ_of_le (degreeOf_le_totalDegree H i)
    · have : ∀ i, ∃ c ∈ S, ι c = x i := fun i => by
        simpa using hx i
      choose c _ hc using this
      have := hH c
      simp only [hc] at this; exact this
  have h2 : bind₁ (fun l => C (t l) + X l) F = C (eval 0 F) := sub_eq_zero.1 hH0
  have h3 := bind₁_sub_C_bind₁_add_C t F
  have h4 : (fun l => X l + C (t l)) = fun l => (C (t l) + X l : MvPolynomial (Fin m) κ) := by
    funext l; ring
  rw [h4, h2] at h3
  rw [← h3]; simp

end

section
variable {κ₀ κ : Type u} [Field κ₀] [Field κ] (ι : κ₀ →+* κ)

theorem exists_isGenericPoint [Infinite κ₀] (hcard : Cardinal.mk κ₀ < Cardinal.mk κ) (m : ℕ) :
    ∃ t : Fin m → κ, IsGenericPoint ι t := by
  classical
  letI := ι.toAlgebra
  haveI : FaithfulSMul κ₀ κ := (faithfulSMul_iff_algebraMap_injective κ₀ κ).2 ι.injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ₀ κ
  have hinf : s.Infinite := by
    intro hfin
    haveI := hs.isAlgebraic
    have h1 := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin κ₀ (Set.range ((↑) : s → κ))) κ
    have h2 : Cardinal.mk (Algebra.adjoin κ₀ (Set.range ((↑) : s → κ))) ≤ Cardinal.mk κ₀ := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      refine (Cardinal.mk_range_le).trans ((MvPolynomial.cardinalMk_le_max).trans ?_)
      haveI : Finite s := hfin.to_subtype
      have hs' : Cardinal.mk (↥s) ≤ Cardinal.mk κ₀ :=
        (Cardinal.mk_le_aleph0).trans (Cardinal.aleph0_le_mk κ₀)
      exact max_le (max_le le_rfl hs') (Cardinal.aleph0_le_mk κ₀)
    have := h1.trans (max_le h2 (Cardinal.aleph0_le_mk κ₀))
    exact absurd hcard (not_lt.2 this)
  let e : ℕ ↪ s := hinf.natEmbedding
  refine ⟨fun l => (e l : κ), fun G hG => ?_⟩
  let f : Fin m → s := fun l => e l
  have hf : Function.Injective f := fun a b h => Fin.ext (e.injective h)
  have hind : AlgebraicIndependent κ₀ (fun l : Fin m => (e l : κ)) := hs.1.comp f hf
  intro h0
  apply hG
  apply hind.eq_zero_of_aeval_eq_zero
  rw [aeval_def]
  rw [eval_map] at h0
  exact h0

end

section
variable {κ₀ κ : Type u} [Field κ₀] [Field κ] (ι : κ₀ →+* κ) {σ : Type}
  (ρ : κ → κ₀) (hadd : ∀ a b, ρ (a + b) = ρ a + ρ b) (hmul : ∀ a b, ρ (a * ι b) = ρ a * b)
  (hone : ∀ b, ρ (ι b) = b)

noncomputable def mapCoeffsRetraction (F : MvPolynomial σ κ) : MvPolynomial σ κ₀ :=
  ∑ I ∈ F.support, monomial I (ρ (F.coeff I))

include hadd in
lemma retraction_apply_zero : ρ 0 = 0 := by
  have h := hadd 0 0; rw [add_zero] at h; linear_combination -h

include hadd in
lemma coeff_mapCoeffsRetraction (F : MvPolynomial σ κ) (I : σ →₀ ℕ) : (mapCoeffsRetraction ρ F).coeff I = ρ (F.coeff I) := by
  classical
  simp only [mapCoeffsRetraction, coeff_sum, coeff_monomial]
  by_cases hI : I ∈ F.support
  · rw [Finset.sum_eq_single I (fun b _ hb => if_neg hb) (fun h => absurd hI h), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (by intro h; subst h; exact hI hb)),
      notMem_support_iff.1 hI, retraction_apply_zero ρ hadd]

include hadd in
lemma mapCoeffsRetraction_add (F G : MvPolynomial σ κ) : mapCoeffsRetraction ρ (F + G) = mapCoeffsRetraction ρ F + mapCoeffsRetraction ρ G := by
  ext I; rw [MvPolynomial.coeff_add_apply, coeff_mapCoeffsRetraction ρ hadd, coeff_mapCoeffsRetraction ρ hadd, coeff_mapCoeffsRetraction ρ hadd, MvPolynomial.coeff_add_apply, hadd]

include hadd in
lemma mapCoeffsRetraction_zero : mapCoeffsRetraction ρ (0 : MvPolynomial σ κ) = 0 := by
  ext I; rw [coeff_mapCoeffsRetraction ρ hadd, MvPolynomial.coeff_zero_apply, MvPolynomial.coeff_zero_apply, retraction_apply_zero ρ hadd]

include hadd in
lemma mapCoeffsRetraction_sum {ι' : Type*} (s : Finset ι') (F : ι' → MvPolynomial σ κ) :
    mapCoeffsRetraction ρ (∑ i ∈ s, F i) = ∑ i ∈ s, mapCoeffsRetraction ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mapCoeffsRetraction_zero ρ hadd]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mapCoeffsRetraction_add ρ hadd, ih]

include hadd hmul in
lemma mapCoeffsRetraction_C_mul_map (a : κ) (F : MvPolynomial σ κ₀) : mapCoeffsRetraction ρ (C a * map ι F) = C (ρ a) * F := by
  ext I; rw [coeff_mapCoeffsRetraction ρ hadd, coeff_C_mul, coeff_C_mul, coeff_map, hmul]

include hadd hmul hone in
lemma mapCoeffsRetraction_aeval_mul_map {M : ℕ} (q : MvPolynomial (Fin M) κ) (x : Fin M → MvPolynomial σ κ₀)
    (F : MvPolynomial σ κ₀) :
    mapCoeffsRetraction ρ (aeval (fun a => map ι (x a)) q * map ι F) = aeval x (mapCoeffsRetraction ρ q) * F := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum, Finset.sum_mul, mapCoeffsRetraction_sum ρ hadd,
    show mapCoeffsRetraction ρ q = ∑ J ∈ q.support, monomial J (ρ (q.coeff J)) from rfl, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, aeval_monomial, algebraMap_eq, algebraMap_eq, mul_assoc, mul_assoc]
  have : (J.prod fun a k => (map ι (x a)) ^ k) * map ι F = map ι ((J.prod fun a k => x a ^ k) * F) := by
    simp only [Finsupp.prod, map_mul, map_prod, map_pow]
  rw [this, mapCoeffsRetraction_C_mul_map ι ρ hadd hmul]

include hadd hone in
lemma mapCoeffsRetraction_map (F : MvPolynomial σ κ₀) : mapCoeffsRetraction ρ (map ι F) = F := by
  ext I; rw [coeff_mapCoeffsRetraction ρ hadd, coeff_map, hone]

include hadd hmul hone in
theorem isIntegral_of_isIntegral_map_adjoin {M : ℕ} (x : Fin M → MvPolynomial σ κ₀) (y : MvPolynomial σ κ₀)
    (h : IsIntegral (Algebra.adjoin κ (Set.range fun a => map ι (x a))) (map ι y)) :
    IsIntegral (Algebra.adjoin κ₀ (Set.range x)) y := by
  classical
  obtain ⟨p, hp, h0⟩ := h
  set d := p.natDegree
  have hq : ∀ i, ∃ q : MvPolynomial (Fin M) κ, aeval (fun a => map ι (x a)) q = (p.coeff i : MvPolynomial σ κ) := by
    intro i
    have h1 : ((p.coeff i : _) : MvPolynomial σ κ) ∈ (aeval (R := κ) fun a => map ι (x a)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (p.coeff i).2
    obtain ⟨q, hq⟩ := h1; exact ⟨q, hq⟩
  choose q hq using hq
  rw [Polynomial.eval₂_eq_sum_range] at h0
  have hR : ∑ i ∈ Finset.range (d + 1), aeval (fun a => map ι (x a)) (q i) * map ι (y ^ i) = 0 := by
    rw [← h0]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq, map_pow]; rfl
  have hR' : ∑ i ∈ Finset.range (d + 1), aeval x (mapCoeffsRetraction ρ (q i)) * y ^ i = 0 := by
    have := congrArg (mapCoeffsRetraction ρ) hR
    rw [mapCoeffsRetraction_sum ρ hadd, mapCoeffsRetraction_zero ρ hadd] at this
    rw [← this]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [mapCoeffsRetraction_aeval_mul_map ι ρ hadd hmul hone]
  have hmem : ∀ i, aeval x (mapCoeffsRetraction ρ (q i)) ∈ Algebra.adjoin κ₀ (Set.range x) := by
    intro i; rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
  have hd : aeval x (mapCoeffsRetraction ρ (q d)) = 1 := by
    have h1 : aeval (fun a => map ι (x a)) (q d) = 1 := by
      rw [hq]; rw [hp.coeff_natDegree]; rfl
    have := mapCoeffsRetraction_aeval_mul_map ι ρ hadd hmul hone (q d) x 1
    rw [h1, one_mul, mapCoeffsRetraction_map ι ρ hadd hone, mul_one] at this
    exact this.symm
  let p' : Polynomial (Algebra.adjoin κ₀ (Set.range x)) :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i ⟨_, hmem i⟩
  have hcoeff : ∀ n, p'.coeff n = if n < d + 1 then ⟨_, hmem n⟩ else 0 := by
    intro n
    simp only [p', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    split_ifs with hn
    · rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun h => absurd (Finset.mem_range.2 hn) h),
        if_pos rfl]
    · exact Finset.sum_eq_zero fun b hb => if_neg (by intro h; subst h; exact hn (Finset.mem_range.1 hb))
  refine ⟨p', ?_, ?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
      rw [hcoeff, if_neg (by omega)]
    · rw [hcoeff, if_pos (by omega)]; exact Subtype.ext hd
  · rw [Polynomial.eval₂_finsetSum, ← hR']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_monomial]; rfl

end

section
variable {κ₀ : Type u} [Field κ₀] {m M : ℕ}

theorem exists_finite_generators_of_isIntegral_X (x : Fin M → MvPolynomial (Fin m) κ₀)
    (h : ∀ l, IsIntegral (Algebra.adjoin κ₀ (Set.range x)) (X l : MvPolynomial (Fin m) κ₀)) :
    ∃ (s : ℕ) (b : Fin s → MvPolynomial (Fin m) κ₀), ∀ G : MvPolynomial (Fin m) κ₀,
      ∃ q : Fin s → MvPolynomial (Fin M) κ₀, G = ∑ i, aeval x (q i) * b i := by
  classical
  set A₀ := Algebra.adjoin κ₀ (Set.range x)
  haveI : Algebra.IsIntegral A₀ (MvPolynomial (Fin m) κ₀) := by
    constructor
    intro G
    induction G using MvPolynomial.induction_on with
    | C a =>
      have : (C a : MvPolynomial (Fin m) κ₀) = algebraMap A₀ _ ⟨C a, A₀.algebraMap_mem a⟩ := rfl
      rw [this]; exact isIntegral_algebraMap
    | add p q hp hq => exact hp.add hq
    | mul_X p l hp => exact hp.mul (h l)
  haveI : Algebra.FiniteType A₀ (MvPolynomial (Fin m) κ₀) :=
    Algebra.FiniteType.of_restrictScalars_finiteType κ₀ A₀ _
  haveI : Module.Finite A₀ (MvPolynomial (Fin m) κ₀) := Algebra.IsIntegral.finite
  obtain ⟨s, b, hb⟩ := Module.Finite.exists_fin (R := A₀) (M := MvPolynomial (Fin m) κ₀)
  refine ⟨s, b, fun G => ?_⟩
  have hG : G ∈ Submodule.span A₀ (Set.range b) := by rw [hb]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A₀).1 hG
  have : ∀ i, ∃ q : MvPolynomial (Fin M) κ₀, aeval x q = (c i : MvPolynomial (Fin m) κ₀) := by
    intro i
    have h1 : ((c i : _) : MvPolynomial (Fin m) κ₀) ∈ (aeval (R := κ₀) x).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (c i).2
    obtain ⟨q, hq⟩ := h1; exact ⟨q, hq⟩
  choose q hq using this
  refine ⟨q, ?_⟩
  rw [← hc]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq]; rfl

end

end Desingularization.SemistableReduction.AffinoidFrames.RestrictedSubrings
