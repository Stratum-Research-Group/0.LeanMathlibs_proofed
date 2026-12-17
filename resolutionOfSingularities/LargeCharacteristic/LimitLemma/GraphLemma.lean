import LargeCharacteristic.LimitLemma.GaussValueFacts

noncomputable section

namespace LargeCharacteristic

open Polynomial

namespace RootSetting

variable {A AO AK : Type*} [CommRing A] [IsDomain A] [CommRing AO] [CommRing AK] [IsDomain AK]
  (S : RootSetting A AO AK)

private theorem symmetricDifferences_exists_enum {K : Type*} (s : Multiset K) (r : ℕ)
    (h : Multiset.card s = r) : ∃ θ : Fin r → K, Finset.univ.val.map θ = s := by
  have hl : s.toList.length = r := by rw [Multiset.length_toList]; exact h
  subst hl
  refine ⟨s.toList.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

theorem vb_ge_of_symmetric_differences {F : Type*} [Field F] [Algebra A F]
    {r : ℕ} (Wt : AO[X]) (hWt : Wt.Monic)
    (hWdeg : Wt.natDegree = r) (th : Fin r → F)
    (hth : (S.redPoly Wt).map (algebraMap A F) = ∏ a, (X - C (th a)))
    (aW : ℝ) (haW : (aW : WithTop ℝ) ≤ S.nuKO Wt)
    {ι : Type*} [Fintype ι] (P : ι → List (Fin r × Fin r)) (Om Kd : ℕ)
    (hlen : ∀ i, (P i).length = Om)
    (hcount : ∀ i a, ((P i).filter fun q => q.1 = a ∨ q.2 = a).length ≤ Kd)
    (hsym : (∑ i, ((P i).map fun q =>
      (MvPolynomial.X q.1 - MvPolynomial.X q.2 : MvPolynomial (Fin r) ℤ)).prod).IsSymmetric) :
    ∃ e : A, algebraMap A F e = ∑ i, ((P i).map fun q => th q.1 - th q.2).prod ∧
      ((S.R * Om - Kd * (r * S.R - aW) : ℝ) : WithTop ℝ) ≤ S.vb e := by
  classical
  obtain ⟨w, hw⟩ := rootGaussValue_exists_extension S.nuLow S.nuLow_ne_top
  let φ : AO →+* RootClosure AK := (algebraMap AK (RootClosure AK)).comp S.incl
  let _ : Algebra AO (RootClosure AK) := φ.toAlgebra
  have hsplit : (Wt.map φ).Splits := IsAlgClosed.splits _
  have hmon : (Wt.map φ).Monic := hWt.map φ
  have hcard : Multiset.card (Wt.map φ).roots = r := by
    rw [← hsplit.natDegree_eq_card_roots, hWt.natDegree_map, hWdeg]
  obtain ⟨θ', hθ'⟩ := symmetricDifferences_exists_enum _ r hcard
  have hfac : Wt.map (algebraMap AO (RootClosure AK)) = ∏ a, (X - C (θ' a)) := by
    change Wt.map φ = _
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic hmon]
    rw [← hθ', Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  let Φ : MvPolynomial (Fin r) ℤ := ∑ i, ((P i).map fun q =>
      (MvPolynomial.X q.1 - MvPolynomial.X q.2 : MvPolynomial (Fin r) ℤ)).prod
  obtain ⟨s, hs1, hs2⟩ := rootGaussValue_exists_symmetric_lift S.red Wt hWt hWdeg th hth θ' hfac
    (Φ.map (Int.castRingHom AO)) (hsym.map _)
  refine ⟨S.red s, ?_, ?_⟩
  · rw [hs1]
    simp [Φ, map_list_prod, List.map_map, Function.comp_def]
  set c' := algebraMap AK (RootClosure AK) S.centre with hc'
  have hG : S.nuKO Wt = ∑ a, min (w (θ' a - c')) ((S.R : ℝ) : WithTop ℝ) := by
    unfold nuKO nuK
    rw [← rootGaussValue_map (algebraMap AK (RootClosure AK)) S.nuLow w hw, Polynomial.map_map]
    rw [show (algebraMap AK (RootClosure AK)).comp S.incl = algebraMap AO (RootClosure AK) from rfl,
      hfac, rootGaussValue_prod_X_sub_C]
  have hm : ∀ a, ∃ y : ℝ, y ≤ S.R ∧
      min (w (θ' a - c')) ((S.R : ℝ) : WithTop ℝ) = (y : WithTop ℝ) := by
    intro a
    generalize w (θ' a - c') = x
    induction x using WithTop.recTopCoe with
    | top => exact ⟨S.R, le_rfl, by simp⟩
    | coe y => exact ⟨min y S.R, min_le_right _ _, by rw [WithTop.coe_min]⟩
  choose mr hmrR hmr using hm
  have haW' : aW ≤ ∑ a, mr a := by
    rw [hG] at haW
    simp_rw [hmr] at haW
    rw [← WithTop.coe_sum] at haW
    exact WithTop.coe_le_coe.1 haW
  let d : Fin r → ℝ := fun a => S.R - mr a
  have hd0 : ∀ a, 0 ≤ d a := fun a => by simp only [d]; linarith [hmrR a]
  have hdsum : ∑ a, d a ≤ r * S.R - aW := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith
  have hpair : ∀ a b : Fin r,
      ((S.R - ∑ c, (if a = c ∨ b = c then d c else 0) : ℝ) : WithTop ℝ) ≤ w (θ' a - θ' b) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp
    have hsum : ∑ c, (if a = c ∨ b = c then d c else 0) = d a + d b := by
      rw [← Finset.sum_filter]
      rw [show Finset.univ.filter (fun c => a = c ∨ b = c) = {a, b} by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor <;> rintro (h | h) <;> simp [h]]
      exact Finset.sum_pair hab
    rw [hsum]
    have h1 : ((mr a : ℝ) : WithTop ℝ) ≤ w (θ' a - c') := by rw [← hmr]; exact min_le_left _ _
    have h2 : ((mr b : ℝ) : WithTop ℝ) ≤ w (θ' b - c') := by rw [← hmr]; exact min_le_left _ _
    have h3 : min (w (θ' a - c')) (w (θ' b - c')) ≤ w (θ' a - θ' b) := by
      have := w.map_sub (θ' a - c') (θ' b - c')
      rwa [sub_sub_sub_cancel_right] at this
    refine le_trans ?_ h3
    refine le_min (le_trans ?_ h1) (le_trans ?_ h2) <;>
      exact WithTop.coe_le_coe.2 (by simp only [d]; linarith [hmrR a, hmrR b])
  have hlist : ∀ l : List (Fin r × Fin r),
      ((S.R * l.length - ∑ c, d c * ((l.filter fun q => q.1 = c ∨ q.2 = c).length : ℝ) : ℝ) :
        WithTop ℝ) ≤ w ((l.map fun q => θ' q.1 - θ' q.2).prod) := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      have hl : ∀ c, ((((q :: l).filter fun q => q.1 = c ∨ q.2 = c).length : ℕ) : ℝ) =
          (((l.filter fun q => q.1 = c ∨ q.2 = c).length : ℕ) : ℝ) +
            (if q.1 = c ∨ q.2 = c then 1 else 0) := by
        intro c
        by_cases h : q.1 = c ∨ q.2 = c <;> simp [h]
      have heq : S.R * ((q :: l).length : ℝ) -
          ∑ c, d c * ((((q :: l).filter fun q => q.1 = c ∨ q.2 = c).length : ℕ) : ℝ) =
          (S.R - ∑ c, (if q.1 = c ∨ q.2 = c then d c else 0)) +
          (S.R * (l.length : ℝ) -
            ∑ c, d c * (((l.filter fun q => q.1 = c ∨ q.2 = c).length : ℕ) : ℝ)) := by
        simp only [hl, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
          List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
      rw [heq, WithTop.coe_add, List.map_cons, List.prod_cons, AddValuation.map_mul]
      exact add_le_add (hpair q.1 q.2) ih
  have hB : ((S.R * Om - Kd * (r * S.R - aW) : ℝ) : WithTop ℝ) ≤
      w (∑ i, ((P i).map fun q => θ' q.1 - θ' q.2).prod) := by
    refine AddValuation.map_le_sum w fun i _ => le_trans ?_ (hlist (P i))
    refine WithTop.coe_le_coe.2 ?_
    have hc : ∑ c, d c * (((P i).filter fun q => q.1 = c ∨ q.2 = c).length : ℝ) ≤
        ∑ c, d c * (Kd : ℝ) :=
      Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcount i c) (hd0 c)
    rw [← Finset.sum_mul] at hc
    rw [hlen i]
    have hK : (0 : ℝ) ≤ Kd := Nat.cast_nonneg _
    nlinarith
  have hval : w (algebraMap AO (RootClosure AK) s) =
      w (∑ i, ((P i).map fun q => θ' q.1 - θ' q.2).prod) := by
    rw [hs2]
    simp [Φ, map_list_prod, List.map_map, Function.comp_def]
  calc ((S.R * Om - Kd * (r * S.R - aW) : ℝ) : WithTop ℝ)
      ≤ w (algebraMap AO (RootClosure AK) s) := hval ▸ hB
    _ = S.nuLow (S.incl s) := hw (S.incl s)
    _ ≤ S.vb (S.red s) := S.nuLow_le_vb s

private theorem le_val_prod {K : Type*} [CommRing K] (w : RealValuation K) {ι : Type*} (s : Finset ι)
    (f : ι → K) (β : ι → ℝ) (h : ∀ i ∈ s, ((β i : ℝ) : WithTop ℝ) ≤ w (f i)) :
    ((∑ i ∈ s, β i : ℝ) : WithTop ℝ) ≤ w (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddValuation.map_mul, WithTop.coe_add]
    exact add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem val_prod_le {K : Type*} [CommRing K] (w : RealValuation K) {ι : Type*} (s : Finset ι)
    (f : ι → K) (β : ι → ℝ) (h : ∀ i ∈ s, w (f i) ≤ ((β i : ℝ) : WithTop ℝ)) :
    w (∏ i ∈ s, f i) ≤ ((∑ i ∈ s, β i : ℝ) : WithTop ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddValuation.map_mul, WithTop.coe_add]
    exact add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem le_val_pow {K : Type*} [CommRing K] (w : RealValuation K) (x : K) (n : ℕ) (β : ℝ)
    (h : (β : WithTop ℝ) ≤ w x) : (((n : ℝ) * β : ℝ) : WithTop ℝ) ≤ w (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, AddValuation.map_mul, Nat.cast_succ, add_mul, one_mul, WithTop.coe_add]
    exact add_le_add ih h

private theorem val_pow_le {K : Type*} [CommRing K] (w : RealValuation K) (x : K) (n : ℕ) (β : ℝ)
    (h : w x ≤ (β : WithTop ℝ)) : w (x ^ n) ≤ (((n : ℝ) * β : ℝ) : WithTop ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, AddValuation.map_mul, Nat.cast_succ, add_mul, one_mul, WithTop.coe_add]
    exact add_le_add ih h

private theorem le_val_coeff_prod_X_sub_C {K : Type*} [CommRing K] (w : RealValuation K) {ι : Type*}
    (s : Finset ι) (x : ι → K) (β : ℝ) (hx : ∀ i ∈ s, (β : WithTop ℝ) ≤ w (x i)) (k : ℕ) :
    (((((s.card : ℕ) : ℝ) - k) * β : ℝ) : WithTop ℝ) ≤ w ((∏ i ∈ s, (X - C (x i))).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rcases k with _ | k
    · simp
    · simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, (β : WithTop ℝ) ≤ w (x i) := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hxa := hx a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    rcases k with _ | k
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_mul,
        AddValuation.map_neg, AddValuation.map_mul, add_comm (w (x a))]
      have e : (((((s.card + 1 : ℕ) : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * β : ℝ)
          = (((s.card : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * β + β := by push_cast; ring
      rw [e, WithTop.coe_add]
      exact add_le_add (ih hs 0) hxa
    · rw [coeff_X_sub_C_mul]
      refine le_trans ?_ (AddValuation.map_sub _ _ _)
      refine le_min ?_ ?_
      · have e : (((((s.card + 1 : ℕ) : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) * β : ℝ)
            = (((s.card : ℕ) : ℝ) - ((k : ℕ) : ℝ)) * β := by push_cast; ring
        rw [e]
        exact ih hs k
      · rw [AddValuation.map_mul, add_comm (w (x a))]
        have e : (((((s.card + 1 : ℕ) : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) * β : ℝ)
            = (((s.card : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) * β + β := by push_cast; ring
        rw [e, WithTop.coe_add]
        exact add_le_add (ih hs (k + 1)) hxa

private theorem exists_roots_fin {K : Type*} [Field K] [IsAlgClosed K] (p : K[X]) (hp : p.Monic) {r : ℕ}
    (hr : p.natDegree = r) : ∃ θ : Fin r → K, p = ∏ a, (X - C (θ a)) := by
  classical
  have hlen : p.roots.toList.length = r := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hr]
  refine ⟨fun a => p.roots.toList[(Fin.cast hlen.symm a).1], ?_⟩
  have h1 : (p.roots.map fun a => X - C a).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp IsAlgClosed.card_roots_eq_natDegree
  have h2 : ∏ a : Fin r, (X - C (p.roots.toList[(Fin.cast hlen.symm a).1]))
      = ∏ i : Fin p.roots.toList.length, (fun a => X - C a) (p.roots.toList[i.1]) :=
    Fintype.prod_equiv (finCongr hlen.symm) _ _ (fun a => rfl)
  rw [h2, Fin.prod_univ_fun_getElem p.roots.toList (fun a : K => X - C a), Multiset.prod_map_toList, h1]

private theorem exists_real_min (x : WithTop ℝ) (ρ : ℝ) : ∃ q : ℝ, (q : WithTop ℝ) = min x ρ :=
  ⟨_, WithTop.coe_untop _ (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))⟩

private theorem le_val_sub_of_min {K : Type*} [CommRing K] (w : RealValuation K) (c x y : K) (ρ u v : ℝ)
    (hx : (u : WithTop ℝ) = min (w (x - c)) ρ) (hy : (v : WithTop ℝ) = min (w (y - c)) ρ) :
    ((u + v - ρ : ℝ) : WithTop ℝ) ≤ w (x - y) := by
  have hu : u ≤ ρ := WithTop.coe_le_coe.1 (hx ▸ min_le_right _ _)
  have hv : v ≤ ρ := WithTop.coe_le_coe.1 (hy ▸ min_le_right _ _)
  have hu' : (u : WithTop ℝ) ≤ w (x - c) := hx ▸ min_le_left _ _
  have hv' : (v : WithTop ℝ) ≤ w (y - c) := hy ▸ min_le_left _ _
  have e : x - y = (x - c) - (y - c) := by ring
  rw [e]
  refine le_trans ?_ (AddValuation.map_sub _ _ _)
  refine le_min (le_trans (WithTop.coe_le_coe.2 (by linarith)) hu')
    (le_trans (WithTop.coe_le_coe.2 (by linarith)) hv')

private def graphMonomial {S : Type*} [CommRing S] {r : ℕ} (n : Fin r → Fin r → ℕ) (m : Fin r → ℕ)
    (g : S[X]) : MvPolynomial (Fin r) S :=
  (∏ a, ∏ b, if a < b then (MvPolynomial.X a - MvPolynomial.X b) ^ n a b else 1) *
    ∏ a, (g.eval₂ MvPolynomial.C (MvPolynomial.X a)) ^ m a

private def graphChi {S : Type*} [CommRing S] {r : ℕ} (n : Fin r → Fin r → ℕ) (m : Fin r → ℕ)
    (g : S[X]) : (MvPolynomial (Fin r) S)[X] :=
  ∏ σ : Equiv.Perm (Fin r), (X - C (MvPolynomial.rename σ (graphMonomial n m g)))

private def graphVal {S K : Type*} [CommRing S] [CommRing K] (φ : S →+* K) {r : ℕ}
    (n : Fin r → Fin r → ℕ) (m : Fin r → ℕ) (g : S[X]) (θ : Fin r → K) : K :=
  (∏ a, ∏ b, if a < b then (θ a - θ b) ^ n a b else 1) * ∏ a, (g.eval₂ φ (θ a)) ^ m a

private theorem eval_graphMonomial {S K : Type*} [CommRing S] [CommRing K] (φ : S →+* K) {r : ℕ}
    (n : Fin r → Fin r → ℕ) (m : Fin r → ℕ) (g : S[X]) (θ : Fin r → K) :
    MvPolynomial.eval₂Hom φ θ (graphMonomial n m g) = graphVal φ n m g θ := by
  unfold graphMonomial graphVal
  rw [map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    split_ifs <;> simp
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow, Polynomial.hom_eval₂, MvPolynomial.eval₂Hom_comp_C, MvPolynomial.eval₂Hom_X']

private theorem graphChi_map {S K : Type*} [CommRing S] [CommRing K] (φ : S →+* K) {r : ℕ}
    (n : Fin r → Fin r → ℕ) (m : Fin r → ℕ) (g : S[X]) (θ : Fin r → K) :
    (graphChi n m g).map (MvPolynomial.eval₂Hom φ θ)
      = ∏ σ : Equiv.Perm (Fin r), (X - C (graphVal φ n m g (θ ∘ σ))) := by
  unfold graphChi
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_rename, ← MvPolynomial.coe_eval₂Hom, eval_graphMonomial]

private theorem graphChi_coeff_isSymmetric {S : Type*} [CommRing S] {r : ℕ} (n : Fin r → Fin r → ℕ)
    (m : Fin r → ℕ) (g : S[X]) (k : ℕ) : ((graphChi n m g).coeff k).IsSymmetric := by
  intro e
  have h : (graphChi n m g).map (MvPolynomial.rename (R := S) e).toRingHom = graphChi n m g := by
    unfold graphChi
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.rename_rename]
    exact Fintype.prod_equiv (Equiv.mulLeft e) _ _ (fun σ => by simp [Equiv.Perm.coe_mul])
  calc MvPolynomial.rename e ((graphChi n m g).coeff k)
      = ((graphChi n m g).map (MvPolynomial.rename (R := S) e).toRingHom).coeff k := by
        rw [Polynomial.coeff_map]; rfl
    _ = (graphChi n m g).coeff k := by rw [h]

private theorem pair_sum {r : ℕ} (x : Fin r → ℝ) (n : Fin r → Fin r → ℝ) (hn : ∀ a b, n a b = n b a) :
    ∑ a, ∑ b, (if a < b then n a b * (x a + x b) else 0)
      = ∑ a, x a * ∑ b ∈ Finset.univ.erase a, n a b := by
  have h1 : ∀ a b, (if a < b then n a b * (x a + x b) else 0)
      = (if a < b then n a b * x a else 0) + (if a < b then n a b * x b else 0) := by
    intro a b; split_ifs <;> ring
  have h2 : ∑ a, ∑ b, (if a < b then n a b * x b else 0)
      = ∑ a, ∑ b, (if b < a then n b a * x a else 0) := Finset.sum_comm
  simp_rw [h1, Finset.sum_add_distrib]
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_erase (a := a) Finset.univ (by simp)]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  rcases lt_trichotomy a b with h | h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le)]; ring
  · exact absurd h.symm hba
  · rw [if_neg (not_lt.2 h.le), if_pos h, hn b a]; ring

private theorem core_bound {K : Type*} [Field K] (w : RealValuation K) (c : K) (ρ : ℝ) {r rG : ℕ}
    (θ : Fin r → K) (η : Fin rG → K) (q : Fin r → ℝ)
    (hq : ∀ a, (q a : WithTop ℝ) = min (w (θ a - c)) ρ)
    (q' : Fin rG → ℝ) (hq' : ∀ i, (q' i : WithTop ℝ) = min (w (η i - c)) ρ)
    (n : Fin r → Fin r → ℕ) (m : Fin r → ℕ) (hn : ∀ a b, n a b = n b a) (Kn : ℝ)
    (hKn : ∀ a, (∑ b ∈ Finset.univ.erase a, (n a b : ℝ)) + m a * rG ≤ Kn)
    (σ : Equiv.Perm (Fin r)) :
    ((ρ * ((∑ a, ∑ b, if a < b then (n a b : ℝ) else 0) + rG * ∑ a, (m a : ℝ))
        - Kn * (r * ρ - ∑ a, q a) - (∑ a, (m a : ℝ)) * (rG * ρ - ∑ i, q' i) : ℝ) : WithTop ℝ)
      ≤ w ((∏ a, ∏ b, if a < b then (θ (σ a) - θ (σ b)) ^ n a b else 1) *
          ∏ a, (∏ i, (θ (σ a) - η i)) ^ m a) := by
  rw [AddValuation.map_mul]
  have h1 := le_val_prod w Finset.univ
    (fun a => ∏ b, if a < b then (θ (σ a) - θ (σ b)) ^ n a b else 1)
    (fun a => ∑ b, if a < b then (n a b : ℝ) * (q (σ a) + q (σ b) - ρ) else 0) (fun a _ => by
      refine le_val_prod w _ _ _ fun b _ => ?_
      split_ifs
      · exact le_val_pow w _ _ _ (le_val_sub_of_min w c _ _ ρ _ _ (hq _) (hq _))
      · simp)
  have h2 := le_val_prod w Finset.univ (fun a => (∏ i, (θ (σ a) - η i)) ^ m a)
    (fun a => (m a : ℝ) * ∑ i, (q (σ a) + q' i - ρ)) (fun a _ => le_val_pow w _ _ _
      (le_val_prod w _ _ _ fun i _ => le_val_sub_of_min w c _ _ ρ _ _ (hq _) (hq' _)))
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← WithTop.coe_add]
  refine WithTop.coe_le_coe.2 ?_
  have hlam : ∀ a, 0 ≤ ρ - q a := fun a =>
    sub_nonneg.2 (WithTop.coe_le_coe.1 ((hq a) ▸ min_le_right _ _))
  have hP := pair_sum (fun a => ρ - q (σ a)) (fun a b => (n a b : ℝ)) (by intro a b; rw [hn])
  have hsumσ : ∑ a, (ρ - q (σ a)) = ∑ a, (ρ - q a) := Equiv.sum_comp σ (fun a => ρ - q a)
  have hsum : ∑ a, (ρ - q a) = r * ρ - ∑ a, q a := by
    rw [Finset.sum_sub_distrib]; simp
  have hK : ∑ a, (ρ - q (σ a)) * ((∑ b ∈ Finset.univ.erase a, (n a b : ℝ)) + m a * rG)
      ≤ ∑ a, (ρ - q (σ a)) * Kn :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hKn a) (hlam _)
  rw [← Finset.sum_mul] at hK
  have hexp : ∑ a, (ρ - q (σ a)) * ((∑ b ∈ Finset.univ.erase a, (n a b : ℝ)) + m a * rG)
      = ∑ a, (ρ - q (σ a)) * (∑ b ∈ Finset.univ.erase a, (n a b : ℝ))
        + rG * ∑ a, (m a : ℝ) * (ρ - q (σ a)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have E1 : ∑ a, ∑ b, (if a < b then (n a b : ℝ) * (q (σ a) + q (σ b) - ρ) else 0)
      = ρ * (∑ a, ∑ b, if a < b then (n a b : ℝ) else 0)
        - ∑ a, ∑ b, (if a < b then (n a b : ℝ) * ((ρ - q (σ a)) + (ρ - q (σ b))) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  have E2 : ∑ a, (m a : ℝ) * ∑ i, (q (σ a) + q' i - ρ)
      = (∑ a, (m a : ℝ)) * ∑ i, q' i - rG * ∑ a, (m a : ℝ) * (ρ - q (σ a)) := by
    have : ∀ a, ∑ i : Fin rG, (q (σ a) + q' i - ρ) = ∑ i, q' i - rG * (ρ - q (σ a)) := by
      intro a
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [this]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [E1, E2, hP]
  rw [hsumσ, hsum] at hK
  linarith [hK, hexp]

private theorem exists_common_den {ι : Type*} [Fintype ι] (x : ι → ℚ) (hx : ∀ i, 0 ≤ x i) :
    ∃ D : ℕ, 0 < D ∧ ∃ n : ι → ℕ, ∀ i, (n i : ℚ) = D * x i := by
  classical
  refine ⟨∏ i, (x i).den, Finset.prod_pos fun i _ => (x i).den_pos,
    fun i => (∏ j ∈ Finset.univ.erase i, (x j).den) * (x i).num.toNat, fun i => ?_⟩
  have h1 : (((x i).num.toNat : ℕ) : ℚ) = (x i).num := by
    have := Int.toNat_of_nonneg (Rat.num_nonneg.2 (hx i))
    exact_mod_cast this
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (x j).den) (Finset.mem_univ i), Nat.cast_mul,
    Nat.cast_mul, h1, ← Rat.mul_den_eq_num]
  ring

private theorem gauss_eq_sum {S K : Type*} [CommRing S] [Field K] (v : RealValuation S)
    (w : RealValuation K) (f : S →+* K) (hvw : ∀ s, w (f s) = v s) (c : S) (ρ : ℝ) (p : S[X])
    {r : ℕ} (θ : Fin r → K) (hθ : p.map f = ∏ a, (X - C (θ a))) :
    rootGaussValue v c ρ p = ∑ a, min (w (θ a - f c)) ((ρ : ℝ) : WithTop ℝ) := by
  rw [← rootGaussValue_map f v w hvw c ρ p, hθ, rootGaussValue_prod_X_sub_C]

private theorem side_bound {S : Type*} [CommRing S] {K : Type*} [Field K] (w : RealValuation K)
    (φ : S →+* K) (c : K) (ρ : ℝ) {r rG : ℕ} (Gt : S[X]) (θ : Fin r → K) (η : Fin rG → K)
    (hη : Gt.map φ = ∏ i, (X - C (η i)))
    (q : Fin r → ℝ) (hq : ∀ a, (q a : WithTop ℝ) = min (w (θ a - c)) ρ)
    (q' : Fin rG → ℝ) (hq' : ∀ i, (q' i : WithTop ℝ) = min (w (η i - c)) ρ)
    (n : Fin r → Fin r → ℕ) (m : Fin r → ℕ) (hn : ∀ a b, n a b = n b a) (Kn : ℝ)
    (hKn : ∀ a, (∑ b ∈ Finset.univ.erase a, (n a b : ℝ)) + m a * rG ≤ Kn) (k : ℕ) :
    (((((Finset.univ : Finset (Equiv.Perm (Fin r))).card : ℝ) - k) *
      (ρ * ((∑ a, ∑ b, if a < b then (n a b : ℝ) else 0) + rG * ∑ a, (m a : ℝ))
        - Kn * (r * ρ - ∑ a, q a) - (∑ a, (m a : ℝ)) * (rG * ρ - ∑ i, q' i)) : ℝ) : WithTop ℝ)
      ≤ w (MvPolynomial.eval₂ φ θ ((graphChi n m Gt).coeff k)) := by
  rw [← MvPolynomial.coe_eval₂Hom, ← Polynomial.coeff_map, graphChi_map]
  refine le_val_coeff_prod_X_sub_C w _ _ _ (fun σ _ => ?_) k
  have hv : graphVal φ n m Gt (θ ∘ σ) = (∏ a, ∏ b, if a < b then (θ (σ a) - θ (σ b)) ^ n a b else 1)
      * ∏ a, (∏ i, (θ (σ a) - η i)) ^ m a := by
    unfold graphVal
    simp only [Function.comp_apply]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Polynomial.eval_map, hη, Polynomial.eval_prod]
    simp
  rw [hv]
  exact core_bound w c ρ θ η q hq q' hq' n m hn Kn hKn σ

theorem graph_lower_bound {F : Type*} [Field F] [Algebra A F]
    {r rG : ℕ} (Wt Gt : AO[X]) (hWt : Wt.Monic) (hGt : Gt.Monic)
    (hWdeg : Wt.natDegree = r) (hGdeg : Gt.natDegree = rG) (th : Fin r → F)
    (hth : (S.redPoly Wt).map (algebraMap A F) = ∏ a, (X - C (th a)))
    (nuHat : RealValuation F) (hnuHat : S.IsNuExtension nuHat)
    (aW aG oW oG : ℝ) (haW : (aW : WithTop ℝ) ≤ S.nuKO Wt) (haG : (aG : WithTop ℝ) ≤ S.nuKO Gt)
    (hoW : (oW : WithTop ℝ) ≤ S.Ord (S.redPoly Wt))
    (hoG : (oG : WithTop ℝ) ≤ S.Ord (S.redPoly Gt))
    (om : Fin r → Fin r → ℚ) (om_symm : ∀ a b, om a b = om b a) (om_nonneg : ∀ a b, 0 ≤ om a b)
    (mu : Fin r → ℚ) (mu_nonneg : ∀ a, 0 ≤ mu a) (Kd : ℚ) (hKd0 : 0 ≤ Kd)
    (hKd : ∀ a, (∑ b ∈ Finset.univ.erase a, om a b) + mu a * rG ≤ Kd)
    (T : Fin r → Fin r → ℝ) (U : Fin r → ℝ)
    (hT : ∀ a b, a < b → 0 < om a b → nuHat (th a - th b) ≤ ((T a b : ℝ) : WithTop ℝ))
    (hU : ∀ a, 0 < mu a → nuHat (aeval (th a) (S.redPoly Gt)) ≤ ((U a : ℝ) : WithTop ℝ)) :
    S.R * ((∑ a, ∑ b, if a < b then (om a b : ℝ) else 0) + rG * ∑ a, (mu a : ℝ))
        - Kd * (r * S.R - aW) - (∑ a, (mu a : ℝ)) * (rG * S.R - aG)
      + S.Z * (((∑ a, ∑ b, if a < b then (om a b : ℝ) else 0) + rG * ∑ a, (mu a : ℝ))
        - Kd * (r - oW) - (∑ a, (mu a : ℝ)) * (rG - oG))
      ≤ (∑ a, ∑ b, if a < b then (om a b : ℝ) * T a b else 0) + ∑ a, (mu a : ℝ) * U a := by
  classical
  simp only [RootSetting.redPoly] at hth hoW hoG hU

  obtain ⟨D1, hD1, n1, hn1⟩ :=
    exists_common_den (fun p : Fin r × Fin r => om p.1 p.2) (fun p => om_nonneg _ _)
  obtain ⟨D2, hD2, m1, hm1⟩ := exists_common_den mu mu_nonneg
  have hDpos : (0 : ℝ) < ((D1 * D2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos hD1 hD2)
  set D : ℝ := ((D1 * D2 : ℕ) : ℝ) with hDdef
  let n : Fin r → Fin r → ℕ := fun a b => D2 * n1 (a, b)
  let m : Fin r → ℕ := fun a => D1 * m1 a
  have hnR : ∀ a b, (n a b : ℝ) = D * (om a b : ℝ) := by
    intro a b
    have h := congrArg (fun t : ℚ => (t : ℝ)) (hn1 (a, b))
    simp only [Rat.cast_mul, Rat.cast_natCast] at h
    simp only [n, hDdef, Nat.cast_mul, h]
    ring
  have hmR : ∀ a, (m a : ℝ) = D * (mu a : ℝ) := by
    intro a
    have h := congrArg (fun t : ℚ => (t : ℝ)) (hm1 a)
    simp only [Rat.cast_mul, Rat.cast_natCast] at h
    simp only [m, hDdef, Nat.cast_mul, h]
    ring
  have hn : ∀ a b, n a b = n b a := by
    intro a b
    have h := hnR a b
    rw [om_symm, ← hnR b a] at h
    exact_mod_cast h
  set Kn : ℝ := D * (Kd : ℝ) with hKndef
  have hKn : ∀ a, (∑ b ∈ Finset.univ.erase a, (n a b : ℝ)) + m a * rG ≤ Kn := by
    intro a
    have h' : (∑ b ∈ Finset.univ.erase a, (om a b : ℝ)) + (mu a : ℝ) * rG ≤ (Kd : ℝ) := by
      exact_mod_cast hKd a
    calc (∑ b ∈ Finset.univ.erase a, (n a b : ℝ)) + m a * rG
        = D * ((∑ b ∈ Finset.univ.erase a, (om a b : ℝ)) + (mu a : ℝ) * rG) := by
          rw [mul_add, Finset.mul_sum]; simp only [hnR, hmR]; ring
      _ ≤ D * Kd := mul_le_mul_of_nonneg_left h' hDpos.le

  obtain ⟨w1, hw1⟩ := rootGaussValue_exists_extension S.nuLow S.nuLow_ne_top
  obtain ⟨w2, hw2⟩ := rootGaussValue_exists_extension S.ord S.ord_ne_top
  obtain ⟨θ1, hθ1⟩ := exists_roots_fin ((Wt.map S.incl).map (algebraMap AK (RootClosure AK)))
    ((hWt.map _).map _) (by rw [(hWt.map _).natDegree_map, hWt.natDegree_map, hWdeg])
  obtain ⟨η1, hη1⟩ := exists_roots_fin ((Gt.map S.incl).map (algebraMap AK (RootClosure AK)))
    ((hGt.map _).map _) (by rw [(hGt.map _).natDegree_map, hGt.natDegree_map, hGdeg])
  obtain ⟨θ2, hθ2⟩ := exists_roots_fin ((Wt.map S.red).map (algebraMap A (RootClosure A)))
    ((hWt.map _).map _) (by rw [(hWt.map _).natDegree_map, hWt.natDegree_map, hWdeg])
  obtain ⟨η2, hη2⟩ := exists_roots_fin ((Gt.map S.red).map (algebraMap A (RootClosure A)))
    ((hGt.map _).map _) (by rw [(hGt.map _).natDegree_map, hGt.natDegree_map, hGdeg])
  have gW1 := gauss_eq_sum S.nuLow w1 _ hw1 S.centre S.R _ θ1 hθ1
  have gG1 := gauss_eq_sum S.nuLow w1 _ hw1 S.centre S.R _ η1 hη1
  have gW2 := gauss_eq_sum S.ord w2 _ hw2 0 1 _ θ2 hθ2
  have gG2 := gauss_eq_sum S.ord w2 _ hw2 0 1 _ η2 hη2
  choose q1 hq1 using fun a =>
    exists_real_min (w1 (θ1 a - algebraMap AK (RootClosure AK) S.centre)) S.R
  choose q1' hq1' using fun i =>
    exists_real_min (w1 (η1 i - algebraMap AK (RootClosure AK) S.centre)) S.R
  choose q2 hq2 using fun a =>
    exists_real_min (w2 (θ2 a - algebraMap A (RootClosure A) 0)) 1
  choose q2' hq2' using fun i =>
    exists_real_min (w2 (η2 i - algebraMap A (RootClosure A) 0)) 1
  have hA1 : aW ≤ ∑ a, q1 a := by
    rw [← WithTop.coe_le_coe, WithTop.coe_sum]
    refine le_trans haW (le_of_eq ?_)
    rw [RootSetting.nuKO, RootSetting.nuK, gW1]
    exact Finset.sum_congr rfl fun a _ => (hq1 a).symm
  have hA1' : aG ≤ ∑ i, q1' i := by
    rw [← WithTop.coe_le_coe, WithTop.coe_sum]
    refine le_trans haG (le_of_eq ?_)
    rw [RootSetting.nuKO, RootSetting.nuK, gG1]
    exact Finset.sum_congr rfl fun a _ => (hq1' a).symm
  have hA2 : oW ≤ ∑ a, q2 a := by
    rw [← WithTop.coe_le_coe, WithTop.coe_sum]
    refine le_trans hoW (le_of_eq ?_)
    rw [RootSetting.Ord, gW2]
    exact Finset.sum_congr rfl fun a _ => (hq2 a).symm
  have hA2' : oG ≤ ∑ i, q2' i := by
    rw [← WithTop.coe_le_coe, WithTop.coe_sum]
    refine le_trans hoG (le_of_eq ?_)
    rw [RootSetting.Ord, gG2]
    exact Finset.sum_congr rfl fun a _ => (hq2' a).symm

  have hinj : Function.Injective (algebraMap A F) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    have h1 := hnuHat a
    rw [ha, AddValuation.map_zero] at h1
    exact S.nu_ne_top a hne h1.symm
  let φ1 : AO →+* RootClosure AK := (algebraMap AK (RootClosure AK)).comp S.incl
  let φ2 : AO →+* RootClosure A := (algebraMap A (RootClosure A)).comp S.red
  let _ : Algebra AO (RootClosure AK) := φ1.toAlgebra
  have hθ1' : Wt.map (algebraMap AO (RootClosure AK)) = ∏ a, (X - C (θ1 a)) := by
    rw [← hθ1, Polynomial.map_map]; rfl
  have hη1' : Gt.map φ1 = ∏ i, (X - C (η1 i)) := by
    rw [← hη1, Polynomial.map_map]
  have hη2' : Gt.map φ2 = ∏ i, (X - C (η2 i)) := by
    rw [← hη2, Polynomial.map_map]
  have hth2 : ((Wt.map S.red).map (RingHom.id A)).map (algebraMap A F) = ∏ a, (X - C (th a)) := by
    rw [Polynomial.map_id]; exact hth
  choose s hsF hs1 using fun k => rootGaussValue_exists_symmetric_lift S.red Wt hWt hWdeg th hth
    θ1 hθ1' ((graphChi n m Gt).coeff k) (graphChi_coeff_isSymmetric n m Gt k)
  choose s2 hs2F hs2 using fun k => rootGaussValue_exists_symmetric_lift (RingHom.id A)
    (Wt.map S.red) (hWt.map _) (by rw [hWt.natDegree_map, hWdeg]) th hth2 θ2 hθ2
    (((graphChi n m Gt).coeff k).map S.red)
    ((graphChi_coeff_isSymmetric n m Gt k).map S.red)
  have hred : ∀ k, S.red (s k) = s2 k := by
    intro k
    have h := hs2F k
    rw [MvPolynomial.map_id, RingHom.id_apply] at h
    exact hinj (by rw [hsF k, h])

  set N : ℕ := (Finset.univ : Finset (Equiv.Perm (Fin r))).card with hN
  set B1 : ℝ := S.R * ((∑ a, ∑ b, if a < b then (n a b : ℝ) else 0) + rG * ∑ a, (m a : ℝ))
        - Kn * (r * S.R - ∑ a, q1 a) - (∑ a, (m a : ℝ)) * (rG * S.R - ∑ i, q1' i) with hB1
  set B2 : ℝ := 1 * ((∑ a, ∑ b, if a < b then (n a b : ℝ) else 0) + rG * ∑ a, (m a : ℝ))
        - Kn * (r * 1 - ∑ a, q2 a) - (∑ a, (m a : ℝ)) * (rG * 1 - ∑ i, q2' i) with hB2
  have hb : ∀ k : ℕ, ((((N : ℝ) - k) * B1 + S.Z * (((N : ℝ) - k) * B2) : ℝ) : WithTop ℝ)
      ≤ S.nu (S.red (s k)) := by
    intro k
    apply S.add_le_nu
    · have h := side_bound w1 φ1 _ S.R Gt θ1 η1 hη1' q1 hq1 q1' hq1' n m hn Kn hKn k
      have e : MvPolynomial.eval₂ φ1 θ1 ((graphChi n m Gt).coeff k)
          = algebraMap AK (RootClosure AK) (S.incl (s k)) :=
        ((MvPolynomial.aeval_def _ _).symm.trans (hs1 k).symm)
      rw [e, hw1] at h
      exact le_trans h (S.nuLow_le_vb _)
    · have h := side_bound w2 φ2 _ 1 Gt θ2 η2 hη2' q2 hq2 q2' hq2' n m hn Kn hKn k
      have e : MvPolynomial.eval₂ φ2 θ2 ((graphChi n m Gt).coeff k)
          = algebraMap A (RootClosure A) (S.red (s k)) := by
        rw [hred k, hs2 k, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rw [e, hw2] at h
      exact h

  let φF : AO →+* F := (algebraMap A F).comp S.red
  have hχ := graphChi_map φF n m Gt th
  set χ := (graphChi n m Gt).map (MvPolynomial.eval₂Hom φF th) with hχdef
  have hmon : χ.Monic := by
    rw [hχ]; exact monic_prod_of_monic _ _ fun σ _ => monic_X_sub_C _
  have hdegχ : χ.natDegree = N := by
    rw [hχ, natDegree_prod_of_monic _ _ fun σ _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  have hcoeff : ∀ k, χ.coeff k = algebraMap A F (S.red (s k)) := by
    intro k
    rw [hχdef, Polynomial.coeff_map, hsF k, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
      MvPolynomial.coe_eval₂Hom]
  have hroot : χ.eval (graphVal φF n m Gt th) = 0 := by
    rw [hχ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
  have hlow := rootGaussValue_root_ge_of_coeff_ge nuHat χ hmon (B1 + S.Z * B2) (fun i hi1 hi2 => by
      rw [hdegχ] at hi2 ⊢
      rw [hcoeff, hnuHat]
      have h := hb (N - i)
      have e : ((N : ℝ) - ((N - i : ℕ) : ℝ)) = i := by rw [Nat.cast_sub hi2]; ring
      rw [e] at h
      refine le_trans (le_of_eq ?_) h
      congr 1; ring) _ hroot

  have hup : nuHat (graphVal φF n m Gt th)
      ≤ (((∑ a, ∑ b, if a < b then (n a b : ℝ) * T a b else 0) + ∑ a, (m a : ℝ) * U a : ℝ)
        : WithTop ℝ) := by
    unfold graphVal
    rw [AddValuation.map_mul, WithTop.coe_add]
    refine add_le_add (val_prod_le nuHat _ _ _ fun a _ =>
      val_prod_le nuHat _ _ _ fun b _ => ?_) (val_prod_le nuHat _ _ _ fun a _ => ?_)
    · split_ifs with hab
      · rcases Nat.eq_zero_or_pos (n a b) with h0 | hpos
        · rw [h0]; simp
        · have hom : 0 < om a b := by
            have h1 : (0 : ℝ) < D * (om a b : ℝ) := by rw [← hnR]; exact_mod_cast hpos
            exact_mod_cast pos_of_mul_pos_right h1 hDpos.le
          exact val_pow_le nuHat _ _ _ (hT a b hab hom)
      · simp
    · rcases Nat.eq_zero_or_pos (m a) with h0 | hpos
      · rw [h0]; simp
      · have hmu : 0 < mu a := by
          have h1 : (0 : ℝ) < D * (mu a : ℝ) := by rw [← hmR]; exact_mod_cast hpos
          exact_mod_cast pos_of_mul_pos_right h1 hDpos.le
        have eG : Gt.eval₂ φF (th a) = aeval (th a) (Gt.map S.red) := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        rw [eG]
        exact val_pow_le nuHat _ _ _ (hU a hmu)
  have hfin := WithTop.coe_le_coe.1 (hlow.trans hup)

  have hΩ : (∑ a, ∑ b, if a < b then (n a b : ℝ) else 0)
      = D * ∑ a, ∑ b, if a < b then (om a b : ℝ) else 0 := by
    simp only [hnR, Finset.mul_sum, mul_ite, mul_zero]
  have hT' : (∑ a, ∑ b, if a < b then (n a b : ℝ) * T a b else 0)
      = D * ∑ a, ∑ b, if a < b then (om a b : ℝ) * T a b else 0 := by
    simp only [hnR, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  have hM : (∑ a, (m a : ℝ)) = D * ∑ a, (mu a : ℝ) := by
    simp only [hmR, Finset.mul_sum]
  have hU' : (∑ a, (m a : ℝ) * U a) = D * ∑ a, (mu a : ℝ) * U a := by
    simp only [hmR, Finset.mul_sum, mul_assoc]
  rw [hB1, hB2, hΩ, hT', hM, hU', hKndef] at hfin
  have hKd0' : (0 : ℝ) ≤ Kd := by exact_mod_cast hKd0
  have hμ0 : 0 ≤ ∑ a, (mu a : ℝ) := Finset.sum_nonneg fun a _ => by exact_mod_cast mu_nonneg a
  have p1 : 0 ≤ D * Kd * (∑ a, q1 a - aW) :=
    mul_nonneg (mul_nonneg hDpos.le hKd0') (sub_nonneg.2 hA1)
  have p2 : 0 ≤ D * (∑ a, (mu a : ℝ)) * (∑ i, q1' i - aG) :=
    mul_nonneg (mul_nonneg hDpos.le hμ0) (sub_nonneg.2 hA1')
  have p3 : 0 ≤ S.Z * (D * Kd * (∑ a, q2 a - oW)) :=
    mul_nonneg S.Z_nonneg (mul_nonneg (mul_nonneg hDpos.le hKd0') (sub_nonneg.2 hA2))
  have p4 : 0 ≤ S.Z * (D * (∑ a, (mu a : ℝ)) * (∑ i, q2' i - oG)) :=
    mul_nonneg S.Z_nonneg (mul_nonneg (mul_nonneg hDpos.le hμ0) (sub_nonneg.2 hA2'))
  refine le_of_mul_le_mul_left ?_ hDpos
  linarith [hfin, p1, p2, p3, p4]

private theorem le_nuHat_sub_roots_of_lt {F : Type*} [Field F] [Algebra A F]
    {r : ℕ} (Wt : AO[X]) (hWt : Wt.Monic) (hWdeg : Wt.natDegree = r)
    (th : Fin r → F)
    (hth : (S.redPoly Wt).map (algebraMap A F) = ∏ a, (X - C (th a)))
    (nuHat : RealValuation F) (hnuHat : S.IsNuExtension nuHat)
    (haW : (((r : ℝ) * S.R : ℝ) : WithTop ℝ) ≤ S.nuKO Wt)
    (hoW : (((r : ℝ) : ℝ) : WithTop ℝ) ≤ S.Ord (S.redPoly Wt)) (a b : Fin r) (hab : a < b) :
    ((S.R + S.Z : ℝ) : WithTop ℝ) ≤ nuHat (th a - th b) := by
  classical
  rcases eq_or_ne (nuHat (th a - th b)) ⊤ with htop | htop
  · rw [htop]; exact le_top
  have htt : nuHat (th a - th b) = (((nuHat (th a - th b)).untop htop : ℝ) : WithTop ℝ) :=
    (WithTop.coe_untop _ htop).symm
  set t : ℝ := (nuHat (th a - th b)).untop htop with ht
  rw [htt]
  have hne : a ≠ b := ne_of_lt hab
  let om : Fin r → Fin r → ℚ := fun a' b' =>
    if (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) then 1 else 0
  have om_symm : ∀ a' b', om a' b' = om b' a' := by
    intro a' b'
    simp only [om]
    congr 1
    exact propext ⟨fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩),
      fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  have om_nonneg : ∀ a' b', 0 ≤ om a' b' := by
    intro a' b'; simp only [om]; split_ifs <;> norm_num
  have hrow : ∀ a', ∑ b', om a' b' ≤ 1 := by
    intro a'
    by_cases h1 : a' = a
    · subst h1; simp [om, hne]
    · by_cases h2 : a' = b
      · subst h2; simp [om, hne.symm]
      · simp [om, h1, h2]
  have hKd : ∀ a', (∑ b' ∈ Finset.univ.erase a', om a' b') + (fun _ => (0 : ℚ)) a' * ((0 : ℕ) : ℚ)
      ≤ 1 := by
    intro a'
    simp only [zero_mul, add_zero]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun b' _ _ => om_nonneg a' b')) (hrow a')
  have haG : (((0 : ℝ)) : WithTop ℝ) ≤ S.nuKO 1 := by
    unfold RootSetting.nuKO RootSetting.nuK
    rw [Polynomial.map_one, le_rootGaussValue_iff]
    intro i
    rw [one_comp, coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  have hoG : (((0 : ℝ)) : WithTop ℝ) ≤ S.Ord (S.redPoly 1) := by
    unfold RootSetting.redPoly RootSetting.Ord
    rw [Polynomial.map_one, le_rootGaussValue_iff]
    intro i
    rw [one_comp, coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  have hT : ∀ a' b', a' < b' → 0 < om a' b' → nuHat (th a' - th b') ≤ ((t : ℝ) : WithTop ℝ) := by
    intro a' b' hlt hpos
    simp only [om] at hpos
    split_ifs at hpos with hc
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact htt.le
      · exact absurd hlt (lt_asymm hab)
    · exact absurd hpos (lt_irrefl 0)
  have key := S.graph_lower_bound Wt 1 hWt monic_one hWdeg natDegree_one th hth nuHat hnuHat
    (r * S.R) 0 r 0 haW haG hoW hoG om om_symm om_nonneg (fun _ => 0) (fun _ => le_rfl) 1
    zero_le_one hKd (fun _ _ => t) (fun _ => 0) hT (fun _ h => absurd h (lt_irrefl 0))
  have hterm : ∀ a' b', (if a' < b' then ((om a' b' : ℚ) : ℝ) else 0)
      = if a' = a ∧ b' = b then 1 else 0 := by
    intro a' b'
    by_cases h1 : a' = a ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := h1
      simp [om, hab]
    · by_cases h2 : a' < b'
      · have h3 : ¬ (a' = b ∧ b' = a) := fun ⟨h4, h5⟩ => by
          subst h4 h5; exact lt_asymm hab h2
        simp [om, h1, h2, h3]
      · simp [h1, h2]
  have hΩ : (∑ a', ∑ b', if a' < b' then ((om a' b' : ℚ) : ℝ) else 0) = 1 := by
    simp only [hterm]
    simp [ite_and]
  have hΩt : (∑ a', ∑ b', if a' < b' then ((om a' b' : ℚ) : ℝ) * t else 0) = t := by
    have e : (∑ a', ∑ b', if a' < b' then ((om a' b' : ℚ) : ℝ) * t else 0)
        = (∑ a', ∑ b', if a' < b' then ((om a' b' : ℚ) : ℝ) else 0) * t := by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [e, hΩ, one_mul]
  rw [hΩ, hΩt] at key
  simp only [Rat.cast_zero, Finset.sum_const_zero, Rat.cast_one, Nat.cast_zero, mul_zero] at key
  exact WithTop.coe_le_coe.2 (by linarith)

theorem le_nuHat_sub_roots {F : Type*} [Field F] [Algebra A F]
    {r : ℕ} (Wt : AO[X]) (hWt : Wt.Monic) (hWdeg : Wt.natDegree = r)
    (th : Fin r → F)
    (hth : (S.redPoly Wt).map (algebraMap A F) = ∏ a, (X - C (th a)))
    (nuHat : RealValuation F) (hnuHat : S.IsNuExtension nuHat)
    (haW : (((r : ℝ) * S.R : ℝ) : WithTop ℝ) ≤ S.nuKO Wt)
    (hoW : (((r : ℝ) : ℝ) : WithTop ℝ) ≤ S.Ord (S.redPoly Wt)) (a b : Fin r) (hab : a ≠ b) :
    ((S.R + S.Z : ℝ) : WithTop ℝ) ≤ nuHat (th a - th b) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact S.le_nuHat_sub_roots_of_lt Wt hWt hWdeg th hth nuHat hnuHat haW hoW a b h
  · rw [← neg_sub, AddValuation.map_neg]
    exact S.le_nuHat_sub_roots_of_lt Wt hWt hWdeg th hth nuHat hnuHat haW hoW b a h

end RootSetting

end LargeCharacteristic
