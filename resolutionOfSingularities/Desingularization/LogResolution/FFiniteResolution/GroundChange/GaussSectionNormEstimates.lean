import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairAgreement
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaussSectionOfResidueIndependence
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

section

private lemma norm_sum_lt_of_forall_norm_lt {N : Type*} [SeminormedAddCommGroup N] [IsUltrametricDist N] {ι : Type*}
    (s : Finset ι) (f : ι → N) {C : ℝ} (hC : 0 < C) (h : ∀ i ∈ s, ‖f i‖ < C) : ‖∑ i ∈ s, f i‖ < C := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using hC
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma norm_sum_le_of_forall_norm_le {N : Type*} [SeminormedAddCommGroup N] [IsUltrametricDist N] {ι : Type*}
    (s : Finset ι) (f : ι → N) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using hC
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

variable {N : Type u} [NormedField N] [IsUltrametricDist N]

private lemma section_ofAdd_add (π : Multiplicative ℝ →* Nˣ) (a b : ℝ) :
    ((π (Multiplicative.ofAdd (a + b)) : Nˣ) : N) =
      ((π (Multiplicative.ofAdd a) : Nˣ) : N) * ((π (Multiplicative.ofAdd b) : Nˣ) : N) := by
  rw [ofAdd_add, map_mul, Units.val_mul]

private lemma section_ofAdd_sum_mul_eq_prod_pow (π : Multiplicative ℝ →* Nˣ) {r : ℕ} (w : Fin r → ℝ) (d : Fin r → ℕ) :
    ((π (Multiplicative.ofAdd (∑ l, (d l : ℝ) * w l)) : Nˣ) : N) =
      ∏ l, ((π (Multiplicative.ofAdd (w l)) : Nˣ) : N) ^ d l := by
  have : (∑ l, (d l : ℝ) * w l) = ∑ l, d l • w l := by simp [nsmul_eq_mul]
  rw [this, ofAdd_sum, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

private lemma norm_coeff_mul_exp_le_norm_sum_monomial (π : Multiplicative ℝ →* Nˣ)
    (hπ : ∀ a, ‖((π a : Nˣ) : N)‖ = Real.exp (Multiplicative.toAdd a))
    (F' : Subfield N) (hF : ∀ f ∈ F', f ≠ 0 → ‖f‖ = 1) {r : ℕ} (z : Fin r → N) (hz : ∀ l, ‖z l‖ = 1)
    (hAI : ∀ G : MvPolynomial (Fin r) N, (∀ I, G.coeff I ∈ F') → G ≠ 0 → ‖MvPolynomial.eval z G‖ = 1)
    {ι : Type*} (s : Finset ι) (b : ι → (Fin r →₀ ℕ)) (c : ι → ℝ) (f : ι → N) (hf : ∀ x, f x ∈ F')
    (hinj : ∀ x ∈ s, ∀ y ∈ s, b x = b y → c x = c y → x = y) :
    ∀ x ∈ s, ‖f x‖ * Real.exp (c x) ≤
      ‖∑ y ∈ s, f y * (∏ l, z l ^ b y l) * ((π (Multiplicative.ofAdd (c y)) : Nˣ) : N)‖ := by
  classical
  intro x0 hx0
  by_cases h0 : f x0 = 0
  · rw [h0, norm_zero, zero_mul]; exact norm_nonneg _
  have hx0T : x0 ∈ s.filter (fun x => f x ≠ 0) := Finset.mem_filter.2 ⟨hx0, h0⟩
  have hTne : (s.filter (fun x => f x ≠ 0)).Nonempty := ⟨x0, hx0T⟩
  set m := (s.filter (fun x => f x ≠ 0)).sup' hTne c with hm
  have hnorm : ∀ y, ‖f y * (∏ l, z l ^ b y l) * ((π (Multiplicative.ofAdd (c y)) : Nˣ) : N)‖ =
      ‖f y‖ * Real.exp (c y) := by
    intro y
    rw [norm_mul, norm_mul, norm_prod]
    simp only [norm_pow, hz, one_pow, Finset.prod_const_one, mul_one, hπ, toAdd_ofAdd]
  have hfle : ∀ y, ‖f y‖ ≤ 1 := fun y => by
    by_cases hy : f y = 0
    · rw [hy, norm_zero]; exact zero_le_one
    · exact (hF _ (hf y) hy).le
  have hcle : ∀ y ∈ s.filter (fun x => f x ≠ 0), c y ≤ m := fun y hy => Finset.le_sup' c hy
  suffices hS : ‖∑ y ∈ s, f y * (∏ l, z l ^ b y l) * ((π (Multiplicative.ofAdd (c y)) : Nˣ) : N)‖ =
      Real.exp m by
    rw [hS]
    calc ‖f x0‖ * Real.exp (c x0) ≤ 1 * Real.exp m :=
          mul_le_mul (hfle _) (Real.exp_le_exp.2 (hcle _ hx0T)) (Real.exp_pos _).le zero_le_one
      _ = Real.exp m := one_mul _
  obtain ⟨y0, hy0T, hy0m⟩ := Finset.exists_mem_eq_sup' hTne c
  have hy0s := (Finset.mem_filter.1 hy0T).1
  have hy0f := (Finset.mem_filter.1 hy0T).2
  rw [← Finset.sum_filter_add_sum_filter_not s (fun y => f y ≠ 0 ∧ c y = m)]
  set G : MvPolynomial (Fin r) N :=
    ∑ y ∈ s.filter (fun y => f y ≠ 0 ∧ c y = m), MvPolynomial.monomial (b y) (f y) with hG
  have htop : ∑ y ∈ s.filter (fun y => f y ≠ 0 ∧ c y = m),
      f y * (∏ l, z l ^ b y l) * ((π (Multiplicative.ofAdd (c y)) : Nˣ) : N) =
      ((π (Multiplicative.ofAdd m) : Nˣ) : N) * MvPolynomial.eval z G := by
    rw [hG, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.1 hy).2.2, MvPolynomial.eval_monomial, Finsupp.prod_pow]
    ring
  have hy0top : y0 ∈ s.filter (fun y => f y ≠ 0 ∧ c y = m) :=
    Finset.mem_filter.2 ⟨hy0s, hy0f, hy0m.symm⟩
  have hGc : ∀ I, G.coeff I ∈ F' := by
    intro I
    rw [hG, MvPolynomial.coeff_sum]
    refine Subfield.sum_mem _ fun y _ => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact hf y
    · exact F'.zero_mem
  have hG0 : G ≠ 0 := by
    intro hG0
    have h1 : G.coeff (b y0) = f y0 := by
      rw [hG, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single y0]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      · intro y hy hne
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro hb
        have hy' := Finset.mem_filter.1 hy
        exact hne (hinj y hy'.1 y0 hy0s hb (hy'.2.2.trans hy0m))
      · intro h; exact absurd hy0top h
    rw [hG0, MvPolynomial.coeff_zero_apply] at h1
    exact hy0f h1.symm
  have hnt : ‖∑ y ∈ s.filter (fun y => f y ≠ 0 ∧ c y = m),
      f y * (∏ l, z l ^ b y l) * ((π (Multiplicative.ofAdd (c y)) : Nˣ) : N)‖ = Real.exp m := by
    rw [htop, norm_mul, hAI G hGc hG0, hπ, toAdd_ofAdd, mul_one]
  have hnr : ‖∑ y ∈ s.filter (fun y => ¬ (f y ≠ 0 ∧ c y = m)),
      f y * (∏ l, z l ^ b y l) * ((π (Multiplicative.ofAdd (c y)) : Nˣ) : N)‖ < Real.exp m := by
    refine norm_sum_lt_of_forall_norm_lt _ _ (Real.exp_pos _) fun y hy => ?_
    have hy' := Finset.mem_filter.1 hy
    rw [hnorm]
    by_cases hfy : f y = 0
    · rw [hfy, norm_zero, zero_mul]; exact Real.exp_pos _
    · have hcy : c y < m := lt_of_le_of_ne (hcle y (Finset.mem_filter.2 ⟨hy'.1, hfy⟩))
        (fun h => hy'.2 ⟨hfy, h⟩)
      calc ‖f y‖ * Real.exp (c y) ≤ 1 * Real.exp (c y) :=
            mul_le_mul_of_nonneg_right (hfle y) (Real.exp_pos _).le
        _ < Real.exp m := by rw [one_mul]; exact Real.exp_lt_exp.2 hcy
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hnt]; exact hnr.ne'), hnt]
  exact max_eq_left hnr.le

private lemma prod_pow_eq_mul_section_sum (π : Multiplicative ℝ →* Nˣ) {r : ℕ} (z x'' : Fin r → N) (w : Fin r → ℝ)
    (hx : ∀ l, x'' l = z l * ((π (Multiplicative.ofAdd (w l)) : Nˣ) : N)) (d : Fin r → ℕ) :
    ∏ l, x'' l ^ d l =
      (∏ l, z l ^ d l) * ((π (Multiplicative.ofAdd (∑ l, (d l : ℝ) * w l)) : Nˣ) : N) := by
  rw [section_ofAdd_sum_mul_eq_prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [hx, mul_pow]

private lemma norm_eval_mul_exp_le_norm_sum_section (π : Multiplicative ℝ →* Nˣ)
    (hπ : ∀ a, ‖((π a : Nˣ) : N)‖ = Real.exp (Multiplicative.toAdd a))
    (F' : Subfield N) (hF : ∀ f ∈ F', f ≠ 0 → ‖f‖ = 1) {r : ℕ} (z : Fin r → N) (hz : ∀ l, ‖z l‖ = 1)
    (hAI : ∀ G : MvPolynomial (Fin r) N, (∀ I, G.coeff I ∈ F') → G ≠ 0 → ‖MvPolynomial.eval z G‖ = 1)
    (w : Fin r → ℝ) (x'' : Fin r → N) (hx : ∀ l, x'' l = z l * ((π (Multiplicative.ofAdd (w l)) : Nˣ) : N))
    {M : ℕ} (P : Fin M → MvPolynomial (Fin r) F') (γ : Fin M → ℝ) (hγ : Function.Injective γ) (i : Fin M) :
    ‖MvPolynomial.eval₂Hom F'.subtype x'' (P i)‖ * Real.exp (γ i) ≤
      ‖∑ j, MvPolynomial.eval₂Hom F'.subtype x'' (P j) * ((π (Multiplicative.ofAdd (γ j)) : Nˣ) : N)‖ := by
  classical
  set S := ‖∑ j, MvPolynomial.eval₂Hom F'.subtype x'' (P j) * ((π (Multiplicative.ofAdd (γ j)) : Nˣ) : N)‖
    with hSdef
  have key := norm_coeff_mul_exp_le_norm_sum_monomial π hπ F' hF z hz hAI (Finset.univ.sigma fun j => (P j).support)
    (fun x => x.2) (fun x => (∑ l, (x.2 l : ℝ) * w l) + γ x.1) (fun x => (((MvPolynomial.coeff x.2 (P x.1) : F') : N)))
    (fun x => (MvPolynomial.coeff x.2 (P x.1)).2) (by
      rintro ⟨j, d⟩ _ ⟨j', d'⟩ _ hb hc
      simp only at hb hc
      subst hb
      have : γ j = γ j' := by linarith
      have := hγ this
      subst this
      rfl)
  have hsum : ∑ j, MvPolynomial.eval₂Hom F'.subtype x'' (P j) * ((π (Multiplicative.ofAdd (γ j)) : Nˣ) : N) =
      ∑ x ∈ Finset.univ.sigma (fun j => (P j).support), ((MvPolynomial.coeff x.2 (P x.1) : F') : N) * (∏ l, z l ^ x.2 l) *
        ((π (Multiplicative.ofAdd ((∑ l, (x.2 l : ℝ) * w l) + γ x.1)) : Nˣ) : N) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [prod_pow_eq_mul_section_sum π z x'' w hx d, section_ofAdd_add]
    simp only [Subfield.subtype_apply]
    ring
  rw [← hsum] at key
  have hexp := Real.exp_pos (γ i)
  rw [← le_div_iff₀ hexp, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine norm_sum_le_of_forall_norm_le _ _ (div_nonneg (norm_nonneg _) hexp.le) fun d hd => ?_
  have k1 := key ⟨i, d⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, hd⟩)
  rw [le_div_iff₀ hexp]
  rw [Real.exp_add, ← mul_assoc] at k1
  refine le_of_eq_of_le ?_ k1
  rw [prod_pow_eq_mul_section_sum π z x'' w hx d, norm_mul, norm_mul, norm_prod, hπ, toAdd_ofAdd]
  simp only [norm_pow, hz, one_pow, Finset.prod_const_one, one_mul, Subfield.subtype_apply]

theorem gaussSection_of_residueIndependent (p : ℕ) [Fact p.Prime] : GaussSectionOfResidueIndependent.{u} p := by
  intro N _ _ _ K₂ π F' r x'' hπ hF hFK hxK hdense hx0 hAI M a γ hγ
  classical
  set w : Fin r → ℝ := fun l => Real.log ‖x'' l‖ with hw
  set z : Fin r → N := fun l => x'' l / ((π (Multiplicative.ofAdd (w l)) : Nˣ) : N) with hzdef
  have hpe0 : ∀ t : ℝ, ((π (Multiplicative.ofAdd t) : Nˣ) : N) ≠ 0 := fun t => Units.ne_zero _
  have hz : ∀ l, ‖z l‖ = 1 := by
    intro l
    rw [hzdef, norm_div, hπ, toAdd_ofAdd, hw, Real.exp_log (norm_pos_iff.2 (hx0 l))]
    exact div_self (norm_pos_iff.2 (hx0 l)).ne'
  have hx : ∀ l, x'' l = z l * ((π (Multiplicative.ofAdd (w l)) : Nˣ) : N) := fun l =>
    (div_mul_cancel₀ _ (hpe0 _)).symm
  set φ := MvPolynomial.eval₂Hom F'.subtype x'' with hφ
  have hcl : ∀ y ∈ Subfield.closure ((F' : Set N) ∪ Set.range x''), ∃ P Q : MvPolynomial (Fin r) F',
      φ Q ≠ 0 ∧ y = φ P / φ Q := by
    intro y hy
    rcases Subfield.mem_closure_iff.1 hy with ⟨u, hu, v', hv, huv⟩
    have hle : Subring.closure ((F' : Set N) ∪ Set.range x'') ≤ φ.range := by
      refine Subring.closure_le.2 ?_
      rintro t (ht | ⟨l, rfl⟩)
      · exact ⟨MvPolynomial.C ⟨t, ht⟩, by rw [hφ, MvPolynomial.eval₂Hom_C]; rfl⟩
      · exact ⟨MvPolynomial.X l, by rw [hφ, MvPolynomial.eval₂Hom_X']⟩
    rcases hle hu with ⟨P, hP⟩
    rcases hle hv with ⟨Q, hQ⟩
    by_cases hQ0 : φ Q = 0
    · refine ⟨0, 1, by rw [map_one]; exact one_ne_zero, ?_⟩
      rw [← huv, ← hQ, hQ0, div_zero, map_zero, zero_div]
    · exact ⟨P, Q, hQ0, by rw [← huv, ← hP, ← hQ]⟩
  have happ : ∀ i, ∃ P Q : MvPolynomial (Fin r) F', φ Q ≠ 0 ∧ ‖φ P / φ Q‖ = ‖(a i : N)‖ ∧
      ‖(a i : N) - φ P / φ Q‖ * Real.exp (γ i) ≤ ‖(a i : N)‖ * Real.exp (γ i) ∧
      ((a i : N) ≠ 0 → ‖(a i : N) - φ P / φ Q‖ < ‖(a i : N)‖) := by
    intro i
    by_cases hai : (a i : N) = 0
    · refine ⟨0, 1, by rw [map_one]; exact one_ne_zero, ?_, ?_, fun h => absurd hai h⟩
      · rw [hai, map_zero, zero_div]
      · rw [hai, map_zero, zero_div, sub_zero]
    · have hpos := norm_pos_iff.2 hai
      rcases hdense (a i) (a i).2 _ hpos with ⟨y, hy, hlt⟩
      rcases hcl y hy with ⟨P, Q, hQ, rfl⟩
      have hny : ‖φ P / φ Q‖ = ‖(a i : N)‖ := by
        have e : φ P / φ Q = (a i : N) + -((a i : N) - φ P / φ Q) := by ring
        rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact hlt.ne'),
          norm_neg, max_eq_left hlt.le]
      exact ⟨P, Q, hQ, hny, mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos _).le, fun _ => hlt⟩
  choose P Q hQ hny hle hlt using happ
  set y : Fin M → N := fun i => φ (P i) / φ (Q i) with hy
  set D : N := ∏ j, φ (Q j) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hQ j
  set R : Fin M → MvPolynomial (Fin r) F' := fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j with hR
  have hRy : ∀ i, φ (R i) = y i * D := by
    intro i
    rw [hR, hy, hD, map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => φ (Q j)) (Finset.mem_univ i)]
    field_simp [hQ i]
  have key := norm_eval_mul_exp_le_norm_sum_section π hπ F' hF z hz hAI w x'' hx R γ hγ
  set T := ∑ j, y j * ((π (Multiplicative.ofAdd (γ j)) : Nˣ) : N) with hT
  have hyT : ∀ i, ‖y i‖ * Real.exp (γ i) ≤ ‖T‖ := by
    intro i
    have k := key i
    have e : ∑ j, MvPolynomial.eval₂Hom F'.subtype x'' (R j) * ((π (Multiplicative.ofAdd (γ j)) : Nˣ) : N) =
        T * D := by
      rw [hT, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hφ, hRy]; ring
    rw [e, ← hφ, hRy, norm_mul, norm_mul] at k
    have hDp := norm_pos_iff.2 hD0
    nlinarith [k]
  have hA : ∀ i, ‖(a i : N)‖ * Real.exp (γ i) ≤
      ‖∑ i, (a i : N) * ((π (Multiplicative.ofAdd (γ i)) : Nˣ) : N)‖ := by
    intro i0
    by_cases hai : (a i0 : N) = 0
    · rw [hai, norm_zero, zero_mul]; exact norm_nonneg _
    have hTpos : ‖(a i0 : N)‖ * Real.exp (γ i0) ≤ ‖T‖ := by rw [← hny i0]; exact hyT i0
    have hpos : 0 < ‖(a i0 : N)‖ * Real.exp (γ i0) := mul_pos (norm_pos_iff.2 hai) (Real.exp_pos _)
    have hsplit : ∑ i, (a i : N) * ((π (Multiplicative.ofAdd (γ i)) : Nˣ) : N) =
        T + ∑ i, ((a i : N) - y i) * ((π (Multiplicative.ofAdd (γ i)) : Nˣ) : N) := by
      rw [hT, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hE : ‖∑ i, ((a i : N) - y i) * ((π (Multiplicative.ofAdd (γ i)) : Nˣ) : N)‖ < ‖T‖ := by
      refine norm_sum_lt_of_forall_norm_lt _ _ (hpos.trans_le hTpos) fun i _ => ?_
      rw [norm_mul, hπ, toAdd_ofAdd]
      by_cases hai' : (a i : N) = 0
      · have h0 : y i = 0 := by
          have := hny i; rw [hai', norm_zero] at this; exact norm_eq_zero.1 this
        rw [hai', h0, sub_zero, norm_zero, zero_mul]; exact hpos.trans_le hTpos
      · calc ‖(a i : N) - y i‖ * Real.exp (γ i) < ‖(a i : N)‖ * Real.exp (γ i) :=
              mul_lt_mul_of_pos_right (hlt i hai') (Real.exp_pos _)
          _ = ‖y i‖ * Real.exp (γ i) := by rw [hy]; simp only; rw [hny i]
          _ ≤ ‖T‖ := hyT i
    rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hE.ne', max_eq_left hE.le]
    exact hTpos
  refine le_antisymm ?_ (Real.iSup_le hA (norm_nonneg _))
  refine norm_sum_le_of_forall_norm_le _ _ (Real.iSup_nonneg fun i => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) fun i _ => ?_
  rw [norm_mul, hπ, toAdd_ofAdd]
  exact le_ciSup (f := fun i => ‖(a i : N)‖ * Real.exp (γ i)) (Finite.bddAbove_range _) i

theorem norm_eval_normalized_eq_one_of_isGaussSection (M : Subfield N) (π : Multiplicative ℝ →* Nˣ)
    (F' : Subfield N) {r : ℕ} (x'' : Fin r → N) (hSubfieldLe : F' ≤ M) (hxM : ∀ l, x'' l ∈ M)
    (hF : ∀ f ∈ F', f ≠ 0 → ‖f‖ = 1) (hx0 : ∀ l, x'' l ≠ 0)
    (hval : ∀ b : Fin r → ℤ, ‖intMonomial x'' b‖ = 1 → b = 0) (hG : IsGaussSection M π) :
    ∀ Gp : MvPolynomial (Fin r) N, (∀ I, Gp.coeff I ∈ F') → Gp ≠ 0 →
      ‖MvPolynomial.eval (fun l => x'' l / ((π (Multiplicative.ofAdd (Real.log ‖x'' l‖)) : Nˣ) : N)) Gp‖ = 1 := by
  classical
  intro Gp hGc hG0
  set w : Fin r → ℝ := fun l => Real.log ‖x'' l‖ with hw
  have hnx : ∀ d : Fin r → ℕ, ‖∏ l, x'' l ^ d l‖ = Real.exp (∑ l, (d l : ℝ) * w l) := by
    intro d
    rw [norm_prod, Real.exp_sum]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [norm_pow, Real.exp_nat_mul, hw, Real.exp_log (norm_pos_iff.2 (hx0 l))]
  have hzx : ∀ l, x'' l / ((π (Multiplicative.ofAdd (w l)) : Nˣ) : N) =
      x'' l * ((π (Multiplicative.ofAdd (-w l)) : Nˣ) : N) := by
    intro l
    rw [div_eq_mul_inv, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]
  have hmon : ∀ d : Fin r → ℕ, ∏ l, (x'' l / ((π (Multiplicative.ofAdd (w l)) : Nˣ) : N)) ^ d l =
      (∏ l, x'' l ^ d l) * ((π (Multiplicative.ofAdd (∑ l, (d l : ℝ) * (-w l))) : Nˣ) : N) :=
    fun d => prod_pow_eq_mul_section_sum π x'' _ (fun l => -w l) hzx d
  set s := Gp.support with hs
  set e := s.equivFin with he
  set a : Fin s.card → M := fun k => ⟨Gp.coeff (e.symm k).1 * ∏ l, x'' l ^ (e.symm k).1 l,
    M.mul_mem (hSubfieldLe (hGc _)) (M.prod_mem fun l _ => M.pow_mem (hxM l) _)⟩ with ha
  set γ : Fin s.card → ℝ := fun k => ∑ l, ((e.symm k).1 l : ℝ) * (-w l) with hγ
  have hinj : Function.Injective γ := by
    intro k k' hkk
    have hsw : ∑ l, ((e.symm k).1 l : ℝ) * w l = ∑ l, ((e.symm k').1 l : ℝ) * w l := by
      have h1 : ∑ l, ((e.symm k).1 l : ℝ) * w l = -γ k := by
        rw [hγ]; simp only [mul_neg, Finset.sum_neg_distrib, neg_neg]
      have h2 : ∑ l, ((e.symm k').1 l : ℝ) * w l = -γ k' := by
        rw [hγ]; simp only [mul_neg, Finset.sum_neg_distrib, neg_neg]
      rw [h1, h2, hkk]
    have hb := hval (fun l => ((e.symm k).1 l : ℤ) - ((e.symm k').1 l : ℤ)) (by
      have hq : intMonomial x'' (fun l => ((e.symm k).1 l : ℤ) - ((e.symm k').1 l : ℤ)) =
          (∏ l, x'' l ^ (e.symm k).1 l) / ∏ l, x'' l ^ (e.symm k').1 l := by
        rw [intMonomial, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [zpow_sub₀ (hx0 l), zpow_natCast, zpow_natCast]
      rw [hq, norm_div, hnx, hnx, hsw]
      exact div_self (Real.exp_pos _).ne')
    have hd : (e.symm k).1 = (e.symm k').1 := by
      ext l
      have := congrFun hb l
      simp only [Pi.zero_apply, sub_eq_zero] at this
      exact_mod_cast this
    exact e.symm.injective (Subtype.ext hd)
  have hsum : MvPolynomial.eval (fun l => x'' l / ((π (Multiplicative.ofAdd (w l)) : Nˣ) : N)) Gp =
      ∑ k, ((a k : M) : N) * ((π (Multiplicative.ofAdd (γ k)) : Nˣ) : N) := by
    rw [MvPolynomial.eval_eq', ← Finset.sum_coe_sort s, ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hmon, ha, hγ]
    simp only [mul_assoc]
  have hw' : (fun l => x'' l / ((π (Multiplicative.ofAdd (Real.log ‖x'' l‖)) : Nˣ) : N)) =
      (fun l => x'' l / ((π (Multiplicative.ofAdd (w l)) : Nˣ) : N)) := rfl
  rw [hw', hsum, hG _ a γ hinj]
  have hone : ∀ k, ‖((a k : M) : N)‖ * Real.exp (γ k) = 1 := by
    intro k
    rw [ha]
    simp only
    rw [norm_mul, hnx, mul_assoc, ← Real.exp_add, hγ]
    simp only [mul_neg, Finset.sum_neg_distrib, add_neg_cancel, Real.exp_zero, mul_one]
    exact hF _ (hGc _) (MvPolynomial.mem_support_iff.1 (e.symm k).2)
  have hne : Nonempty (Fin s.card) := by
    have : s.Nonempty := by
      rw [hs, Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hG0
    exact ⟨⟨0, Finset.card_pos.2 this⟩⟩
  simp only [hone]
  exact ciSup_const

end

open scoped NNReal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def SeparableExtensionGaussIsometric : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ G η n t j hj} s e' Y => e' = 0 → j = s → j < n →
  ∀ (π : Multiplicative ℝ →* Pˣ), (∀ a, ((π a : Pˣ) : P) ∈ Y.T.P₀ ∧ ‖((π a : Pˣ) : P)‖ = Real.exp (Multiplicative.toAdd a)) →
  ∀ (B K₂ : Subfield Y.T.K') (θ : Y.T.K') (tK : Fin j → Y.T.K'),
    (∀ a, (tK a : P) = η (t (Fin.castLE hj a))) →
    (B : Set Y.T.K') = closure ((Subfield.closure ({y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
      {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))}) : Set Y.T.K')) →
    IsClosed (K₂ : Set Y.T.K') → IsSeparable B θ → K₂ = B ⊔ Subfield.closure {θ} →
    (∀ x ∈ K₂, ∀ ε > 0, ∃ h : K, ‖(x : P) - η h‖ < ε) →
    (∀ x ∈ G.kap, ∃ y ∈ K₂, (y : P) = η x) → (∀ a, tK a ∈ K₂) →
    IsGaussSection (K₂.map Y.T.K'.subtype) π

theorem residueAlgIndependent_of_separableExtensionGaussIsometric (h : SeparableExtensionGaussIsometric k p) : ResidueAlgIndependentNormalizedGenerators k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs hjn π hπ B K₂ θ tK htK hB hcl hsep hK₂ happ hkap htKm
    F' r x'' hFK hxK hF1 hx0 _ hval _ _ Gp hGc hG0
  exact norm_eval_normalized_eq_one_of_isGaussSection (K₂.map Y.T.K'.subtype) π F' x'' hFK hxK hF1 hx0 hval
    (h K P v G η n t s e' j hj hη hF hsj Y he hjs hjn π hπ B K₂ θ tK htK hB hcl hsep hK₂ happ hkap htKm) Gp hGc hG0

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
