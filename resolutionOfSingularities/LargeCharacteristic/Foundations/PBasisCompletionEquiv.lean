import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.PBasisResidue
import LargeCharacteristic.PBasisExistence
import LargeCharacteristic.TaylorExistence

noncomputable section

namespace LargeCharacteristic

open IsLocalRing MvPowerSeries

section PowerSeries

variable {σ k : Type*} [CommRing k]

private theorem pBasisCompletion_le_order_of_mem_pow {n : ℕ} {f : MvPowerSeries σ k}
    (hf : f ∈ RingHom.ker (constantCoeff : MvPowerSeries σ k →+* k) ^ n) : (n : ℕ∞) ≤ f.order := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha c hc => ?_) (fun a c ha hc => ?_)
    · have h1 : 1 ≤ c.order := one_le_order_iff_constCoeff_eq_zero.mpr (RingHom.mem_ker.mp hc)
      calc ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ a.order + c.order := add_le_add (ih ha) h1
        _ ≤ (a * c).order := le_order_mul
    · exact le_trans (le_min ha hc) min_order_le_add

private theorem pBasisCompletion_coeff_eq_zero_of_mem_pow {n : ℕ} {f : MvPowerSeries σ k}
    (hf : f ∈ RingHom.ker (constantCoeff : MvPowerSeries σ k →+* k) ^ n) {d : σ →₀ ℕ}
    (hd : Finsupp.degree d < n) : coeff d f = 0 :=
  coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) (pBasisCompletion_le_order_of_mem_pow hf))

private theorem pBasisCompletion_coeff_single_mul (f g : MvPowerSeries σ k)
    (hg : constantCoeff g = 0) (j : σ) :
    coeff (Finsupp.single j 1) (f * g) = constantCoeff f * coeff (Finsupp.single j 1) g := by
  have hsplit : f * g = C (constantCoeff f) * g + (f - C (constantCoeff f)) * g := by ring
  have h2 : (f - C (constantCoeff f)) * g ∈
      RingHom.ker (constantCoeff : MvPowerSeries σ k →+* k) ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (by simp [RingHom.mem_ker]) (RingHom.mem_ker.mpr hg)
  rw [hsplit, map_add, coeff_C_mul, pBasisCompletion_coeff_eq_zero_of_mem_pow h2 (by simp),
    add_zero]

private theorem pBasisCompletion_mem_span_X [Finite σ] {f : MvPowerSeries σ k}
    (hf : constantCoeff f = 0) : f ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ k)) := by
  classical
  have := Fintype.ofFinite σ
  let sel : (σ →₀ ℕ) → Option σ := fun ν =>
    if h : ν.support.Nonempty then some h.choose else none
  have hsel : ∀ ν j, sel ν = some j → ν j ≠ 0 := by
    intro ν j h
    simp only [sel] at h
    split_ifs at h with h'
    cases h
    exact Finsupp.mem_support_iff.mp h'.choose_spec
  have hsel' : ∀ ν : σ →₀ ℕ, ν ≠ 0 → ∃ j, sel ν = some j := by
    intro ν hν
    have h' : ν.support.Nonempty := Finsupp.support_nonempty_iff.mpr hν
    exact ⟨h'.choose, by simp [sel, hν]⟩
  let g : σ → MvPowerSeries σ k := fun j μ =>
    if sel (μ + Finsupp.single j 1) = some j then coeff (μ + Finsupp.single j 1) f else 0
  have hg : ∀ j μ, coeff μ (g j) =
      if sel (μ + Finsupp.single j 1) = some j then coeff (μ + Finsupp.single j 1) f else 0 :=
    fun j μ => rfl
  have hX : ∀ j, (X j : MvPowerSeries σ k) = monomial (Finsupp.single j 1) 1 := fun j => rfl
  have hfg : f = ∑ j, X j * g j := by
    ext ν
    rw [map_sum]
    simp_rw [hX, coeff_monomial_mul, one_mul]
    by_cases hν : ν = 0
    · subst hν
      simp [hf]
    · obtain ⟨j₀, hj₀⟩ := hsel' ν hν
      rw [Finset.sum_eq_single j₀]
      · have hle : Finsupp.single j₀ 1 ≤ ν :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (hsel ν j₀ hj₀))
        rw [if_pos hle, hg, tsub_add_cancel_of_le hle, if_pos hj₀]
      · intro j _ hj
        split_ifs with hle
        · rw [hg, tsub_add_cancel_of_le hle, if_neg]
          rw [hj₀]
          exact fun h => hj (Option.some_injective _ h).symm
        · rfl
      · intro h
        exact absurd (Finset.mem_univ j₀) h
  rw [hfg]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

private theorem pBasisCompletion_ker_eq_span [Finite σ] :
    RingHom.ker (constantCoeff : MvPowerSeries σ k →+* k) =
      Ideal.span (Set.range (X : σ → MvPowerSeries σ k)) := by
  refine le_antisymm (fun f hf => pBasisCompletion_mem_span_X (RingHom.mem_ker.mp hf)) ?_
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  simp [RingHom.mem_ker]

end PowerSeries

section Approx

variable {S : Type*} [CommRing S] {K : Ideal S}

private theorem pBasisCompletion_approx_mul {a c : ℕ} {u u' v v' : S}
    (hu : u - u' ∈ K ^ (a + 1)) (hu' : u' ∈ K ^ a) (hv : v - v' ∈ K ^ (c + 1))
    (hv' : v' ∈ K ^ c) : u * v - u' * v' ∈ K ^ (a + c + 1) := by
  have hv2 : v ∈ K ^ c := by
    have : v = (v - v') + v' := by ring
    rw [this]
    exact add_mem (Ideal.pow_le_pow_right (Nat.le_succ c) hv) hv'
  have h : u * v - u' * v' = (u - u') * v + u' * (v - v') := by ring
  rw [h]
  refine add_mem ?_ ?_
  · have := Ideal.mul_mem_mul hu hv2
    rw [← pow_add] at this
    exact Ideal.pow_le_pow_right (by omega) this
  · have := Ideal.mul_mem_mul hu' hv
    rw [← pow_add] at this
    exact Ideal.pow_le_pow_right (by omega) this

private theorem pBasisCompletion_approx_prod {σ : Type*} (u u' : σ → S)
    (hu : ∀ j, u j - u' j ∈ K ^ 2) (hu' : ∀ j, u' j ∈ K) (μ : σ →₀ ℕ) :
    (μ.prod fun j n => u j ^ n) - (μ.prod fun j n => u' j ^ n) ∈ K ^ (Finsupp.degree μ + 1) ∧
      (μ.prod fun j n => u' j ^ n) ∈ K ^ Finsupp.degree μ := by
  have hpow : ∀ j (n : ℕ), u j ^ n - u' j ^ n ∈ K ^ (n + 1) ∧ u' j ^ n ∈ K ^ n := by
    intro j n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · rw [pow_succ (u j), pow_succ (u' j)]
        exact pBasisCompletion_approx_mul (c := 1) ih.1 ih.2 (hu j) (by rw [pow_one]; exact hu' j)
      · rw [pow_succ (u' j), pow_succ K]
        exact Ideal.mul_mem_mul ih.2 (hu' j)
  have hs : ∀ s : Finset σ, (∏ j ∈ s, u j ^ μ j) - (∏ j ∈ s, u' j ^ μ j) ∈
      K ^ (∑ j ∈ s, μ j + 1) ∧ (∏ j ∈ s, u' j ^ μ j) ∈ K ^ (∑ j ∈ s, μ j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      refine ⟨pBasisCompletion_approx_mul (hpow a (μ a)).1 (hpow a (μ a)).2 ih.1 ih.2, ?_⟩
      rw [pow_add K]
      exact Ideal.mul_mem_mul (hpow a (μ a)).2 ih.2
  rw [Finsupp.degree_apply]
  exact hs μ.support

end Approx

section Generic

variable {A : Type*} [CommRing A] [IsLocalRing A] {σ : Type*}

private theorem pBasisCompletion_map_mem_pow (γ : A →+* MvPowerSeries σ (ResidueField A))
    (hγ : ∀ z, constantCoeff (γ z) = residue A z) {n : ℕ} {z : A} (hz : z ∈ maximalIdeal A ^ n) :
    γ z ∈ RingHom.ker (constantCoeff : MvPowerSeries σ (ResidueField A) →+* ResidueField A) ^ n := by
  have hle : (maximalIdeal A).map γ ≤
      RingHom.ker (constantCoeff : MvPowerSeries σ (ResidueField A) →+* ResidueField A) :=
    Ideal.map_le_iff_le_comap.mpr fun y hy => by
      rw [Ideal.mem_comap, RingHom.mem_ker, hγ, residue_eq_zero_iff]
      exact hy
  have h := Ideal.mem_map_of_mem γ hz
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono hle n h

private theorem pBasisCompletion_sub_C_mem (γ : A →+* MvPowerSeries σ (ResidueField A))
    (hγ : ∀ z, constantCoeff (γ z) = residue A z) (z : A) :
    γ z - C (residue A z) ∈
      RingHom.ker (constantCoeff : MvPowerSeries σ (ResidueField A) →+* ResidueField A) := by
  rw [RingHom.mem_ker, map_sub, hγ, constantCoeff_C, sub_self]

private theorem pBasisCompletion_finite_of_generic [IsNoetherianRing A]
    (γ : A →+* MvPowerSeries σ (ResidueField A)) (hγ : ∀ z, constantCoeff (γ z) = residue A z)
    (t : σ → A) (ht : ∀ j, t j ∈ maximalIdeal A)
    (htX : ∀ j, γ (t j) - X j ∈
      RingHom.ker (constantCoeff : MvPowerSeries σ (ResidueField A) →+* ResidueField A) ^ 2) :
    Finite σ := by
  classical
  obtain ⟨e, g, hg⟩ :=
    (Submodule.fg_iff_exists_fin_generating_family).mp (maximalIdeal A).fg_of_isNoetherianRing
  let w : Fin e → σ → ResidueField A := fun i j => coeff (Finsupp.single j 1) (γ (g i))
  have hgm : ∀ i, g i ∈ maximalIdeal A := fun i => hg ▸ Submodule.subset_span ⟨i, rfl⟩
  have hlin : ∀ j, (Pi.single j 1 : σ → ResidueField A) ∈
      Submodule.span (ResidueField A) (Set.range w) := by
    intro j
    have htg : t j ∈ Ideal.span (Set.range g) := by
      have h0 := ht j
      rw [← hg] at h0
      exact h0
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp htg
    have key : ∀ j', (Pi.single j 1 : σ → ResidueField A) j' = ∑ i, residue A (c i) * w i j' := by
      intro j'
      have h2 := pBasisCompletion_coeff_eq_zero_of_mem_pow (htX j) (d := Finsupp.single j' 1)
        (by simp)
      rw [map_sub, coeff_index_single_X, sub_eq_zero, ← hc, map_sum, map_sum] at h2
      rw [Pi.single_apply, ← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, pBasisCompletion_coeff_single_mul _ _
        (by rw [hγ, residue_eq_zero_iff]; exact hgm i), hγ]
    have hsum : (Pi.single j 1 : σ → ResidueField A) = ∑ i, residue A (c i) • w i := by
      funext j'
      rw [key, Finset.sum_apply]
      simp [smul_eq_mul]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional (ResidueField A) (Submodule.span (ResidueField A) (Set.range w)) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range w)
  have hli : LinearIndependent (ResidueField A)
      (fun j => (⟨Pi.single j 1, hlin j⟩ : Submodule.span (ResidueField A) (Set.range w))) := by
    apply LinearIndependent.of_comp (Submodule.span (ResidueField A) (Set.range w)).subtype
    exact Pi.linearIndependent_single_one σ (ResidueField A)
  exact hli.finite_of_isNoetherian

private theorem pBasisCompletion_pow_le {J m : Ideal A} (hJ : J ≤ m) (hm : m ≤ J ⊔ m ^ 2)
    (n : ℕ) : m ^ n ≤ J ^ n ⊔ m ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc m ^ (n + 1) = m ^ n * m := pow_succ _ _
      _ ≤ (J ^ n ⊔ m ^ (n + 1)) * (J ⊔ m ^ 2) := Ideal.mul_mono ih hm
      _ ≤ J ^ (n + 1) ⊔ m ^ (n + 1 + 1) := by
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
        refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
        · rw [← pow_succ]
          exact le_sup_left
        · refine le_trans ?_ le_sup_right
          calc J ^ n * m ^ 2 ≤ m ^ n * m ^ 2 := Ideal.mul_mono_left (Ideal.pow_right_mono hJ n)
            _ = m ^ (n + 1 + 1) := by rw [← pow_add]
        · refine le_trans ?_ le_sup_right
          calc m ^ (n + 1) * J ≤ m ^ (n + 1) * m := Ideal.mul_mono_right hJ
            _ = m ^ (n + 1 + 1) := by rw [← pow_succ]
        · refine le_trans ?_ le_sup_right
          calc m ^ (n + 1) * m ^ 2 = m ^ (n + 1 + 2) := by rw [← pow_add]
            _ ≤ m ^ (n + 1 + 1) := Ideal.pow_le_pow_right (by omega)

private theorem pBasisCompletion_key (γ : A →+* MvPowerSeries σ (ResidueField A))
    (hγ : ∀ z, constantCoeff (γ z) = residue A z) (t : σ → A) (ht : ∀ j, t j ∈ maximalIdeal A)
    (htX : ∀ j, γ (t j) - X j ∈
      RingHom.ker (constantCoeff : MvPowerSeries σ (ResidueField A) →+* ResidueField A) ^ 2)
    (hm : maximalIdeal A ≤ Ideal.span (Set.range t) ⊔ maximalIdeal A ^ 2) :
    ∀ (n : ℕ) (a : A), γ a ∈
      RingHom.ker (constantCoeff : MvPowerSeries σ (ResidueField A) →+* ResidueField A) ^ n →
      a ∈ maximalIdeal A ^ n := by
  classical
  set K := RingHom.ker (constantCoeff : MvPowerSeries σ (ResidueField A) →+* ResidueField A)
    with hKdef
  have hJm : Ideal.span (Set.range t) ≤ maximalIdeal A :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ht j)
  have hXK : ∀ j, (X j : MvPowerSeries σ (ResidueField A)) ∈ K := fun j => by
    simp [hKdef, RingHom.mem_ker]
  have htprod : ∀ μ : σ →₀ ℕ, (μ.prod fun j k => t j ^ k) ∈ maximalIdeal A ^ Finsupp.degree μ :=
    fun μ => (pBasisCompletion_approx_prod (K := maximalIdeal A) t t (fun j => by simp) ht μ).2
  have hγprod : ∀ μ : σ →₀ ℕ, γ (μ.prod fun j k => t j ^ k) - monomial μ 1 ∈
      K ^ (Finsupp.degree μ + 1) ∧ (monomial μ (1 : ResidueField A)) ∈ K ^ Finsupp.degree μ := by
    intro μ
    have hmon : (monomial μ (1 : ResidueField A) : MvPowerSeries σ (ResidueField A)) =
        μ.prod fun j n => X j ^ n := by
      simpa using (MvPowerSeries.monomial_eq μ (fun _ => (1 : ResidueField A)))
    rw [map_finsuppProd, hmon]
    simp only [map_pow]
    exact pBasisCompletion_approx_prod (fun j => γ (t j)) X htX hXK μ
  intro n
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    have ha' : a ∈ maximalIdeal A ^ n := ih a (Ideal.pow_le_pow_right (Nat.le_succ n) ha)
    obtain ⟨j, hj, a', ha'', rfl⟩ :=
      Submodule.mem_sup.mp (pBasisCompletion_pow_le hJm hm n ha')
    refine add_mem ?_ ha''
    have hγj : γ j ∈ K ^ (n + 1) := by
      have h1 : γ j = γ (j + a') - γ a' := by rw [map_add]; ring
      rw [h1]
      exact sub_mem ha (pBasisCompletion_map_mem_pow γ hγ ha'')
    have hJ : Ideal.span (Set.range t) ^ n =
        (MvPolynomial.idealOfVars σ A ^ n).map (MvPolynomial.aeval t) := by
      rw [Ideal.map_pow, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
      congr 3
      ext i
      simp
    have hsurj : Function.Surjective (MvPolynomial.aeval (R := A) t) :=
      fun z => ⟨MvPolynomial.C z, by simp⟩
    rw [hJ] at hj
    obtain ⟨P, hP, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hj
    have hexp : MvPolynomial.aeval t P =
        ∑ μ ∈ P.support, MvPolynomial.coeff μ P * μ.prod fun j k => t j ^ k := by
      conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.aeval_monomial]
      rfl
    have hdeg : ∀ μ ∈ P.support, n ≤ Finsupp.degree μ :=
      (MvPolynomial.mem_pow_idealOfVars_iff n P).mp hP
    set Q : MvPowerSeries σ (ResidueField A) :=
      ∑ μ ∈ P.support, C (residue A (MvPolynomial.coeff μ P)) * monomial μ 1 with hQdef
    have hdiff : γ (MvPolynomial.aeval t P) - Q ∈ K ^ (n + 1) := by
      rw [hexp, map_sum, hQdef, ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun μ hμ => ?_
      have hsplit : γ (MvPolynomial.coeff μ P * μ.prod fun j k => t j ^ k) -
          C (residue A (MvPolynomial.coeff μ P)) * monomial μ 1 =
          (γ (MvPolynomial.coeff μ P) - C (residue A (MvPolynomial.coeff μ P))) *
              γ (μ.prod fun j k => t j ^ k) +
            C (residue A (MvPolynomial.coeff μ P)) *
              (γ (μ.prod fun j k => t j ^ k) - monomial μ 1) := by
        rw [map_mul]; ring
      rw [hsplit]
      have hle : n + 1 ≤ Finsupp.degree μ + 1 := Nat.succ_le_succ (hdeg μ hμ)
      refine add_mem ?_ (Ideal.mul_mem_left _ _
        (Ideal.pow_le_pow_right hle (hγprod μ).1))
      have h1 : γ (μ.prod fun j k => t j ^ k) ∈ K ^ Finsupp.degree μ :=
        pBasisCompletion_map_mem_pow γ hγ (htprod μ)
      have h2 := Ideal.mul_mem_mul (pBasisCompletion_sub_C_mem γ hγ (MvPolynomial.coeff μ P)) h1
      rw [← pow_succ'] at h2
      exact Ideal.pow_le_pow_right hle h2
    have hQ : Q ∈ K ^ (n + 1) := by
      have h1 : Q = γ (MvPolynomial.aeval t P) - (γ (MvPolynomial.aeval t P) - Q) := by ring
      rw [h1]
      exact sub_mem hγj hdiff
    have hcoef : ∀ ν ∈ P.support, Finsupp.degree ν = n →
        MvPolynomial.coeff ν P ∈ maximalIdeal A := by
      intro ν hν hνn
      have h1 := pBasisCompletion_coeff_eq_zero_of_mem_pow hQ (d := ν) (by omega)
      rw [hQdef, map_sum] at h1
      simp_rw [coeff_C_mul, coeff_monomial] at h1
      rw [Finset.sum_eq_single ν (fun μ _ hμν => by rw [if_neg (Ne.symm hμν), mul_zero])
        (fun h => absurd hν h), if_pos rfl, mul_one] at h1
      exact (residue_eq_zero_iff _).mp h1
    rw [hexp]
    refine Ideal.sum_mem _ fun μ hμ => ?_
    rcases (hdeg μ hμ).lt_or_eq with hlt | heq
    · exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hlt (htprod μ))
    · have h1 := Ideal.mul_mem_mul (hcoef μ hμ heq.symm) (htprod μ)
      rw [← pow_succ', ← heq] at h1
      exact h1

private theorem pBasisCompletion_surj [Finite σ] (γ : A →+* MvPowerSeries σ (ResidueField A))
    (hγ : ∀ z, constantCoeff (γ z) = residue A z) (t : σ → A) (ht : ∀ j, t j ∈ maximalIdeal A)
    (htX : ∀ j, γ (t j) - X j ∈
      RingHom.ker (constantCoeff : MvPowerSeries σ (ResidueField A) →+* ResidueField A) ^ 2)
    (s : MvPowerSeries σ (ResidueField A)) (n : ℕ) :
    ∃ a : A, s - γ a ∈
      RingHom.ker (constantCoeff : MvPowerSeries σ (ResidueField A) →+* ResidueField A) ^ n := by
  set K := RingHom.ker (constantCoeff : MvPowerSeries σ (ResidueField A) →+* ResidueField A)
    with hKdef
  have hc : ∀ g : MvPowerSeries σ (ResidueField A), ∃ z : A, g - γ z ∈ K := by
    intro g
    obtain ⟨z, hz⟩ := residue_surjective (constantCoeff g)
    exact ⟨z, by rw [hKdef, RingHom.mem_ker, map_sub, hγ, hz, sub_self]⟩
  have L1 : ∀ v ∈ K, ∃ a ∈ maximalIdeal A, v - γ a ∈ K ^ 2 := by
    intro v hv
    rw [hKdef, pBasisCompletion_ker_eq_span] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      exact ⟨t j, ht j, by rw [← neg_sub]; exact neg_mem (htX j)⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨a, ha, h⟩ := hv
      obtain ⟨a', ha', h'⟩ := hw
      refine ⟨a + a', add_mem ha ha', ?_⟩
      have : v + w - γ (a + a') = (v - γ a) + (w - γ a') := by rw [map_add]; ring
      rw [this]
      exact add_mem h h'
    | smul g v _ hv =>
      obtain ⟨a, ha, h⟩ := hv
      obtain ⟨z, hz⟩ := hc g
      refine ⟨z * a, Ideal.mul_mem_left _ _ ha, ?_⟩
      have : g • v - γ (z * a) = g * (v - γ a) + (g - γ z) * γ a := by
        rw [smul_eq_mul, map_mul]; ring
      rw [this]
      refine add_mem (Ideal.mul_mem_left _ _ h) ?_
      rw [pow_two]
      exact Ideal.mul_mem_mul hz (by rw [hKdef, RingHom.mem_ker, hγ, residue_eq_zero_iff]; exact ha)
  have L : ∀ n : ℕ, ∀ v ∈ K ^ n, ∃ a ∈ maximalIdeal A ^ n, v - γ a ∈ K ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro v _
      obtain ⟨z, hz⟩ := hc v
      exact ⟨z, by simp, by simpa using hz⟩
    | succ n ih =>
      intro v hv
      rw [pow_succ] at hv
      refine Submodule.mul_induction_on hv (fun u hu w hw => ?_) (fun u w hu hw => ?_)
      · obtain ⟨a, ha, h⟩ := ih u hu
        obtain ⟨a', ha', h'⟩ := L1 w hw
        refine ⟨a * a', by rw [pow_succ]; exact Ideal.mul_mem_mul ha ha', ?_⟩
        have : u * w - γ (a * a') = (u - γ a) * w + γ a * (w - γ a') := by rw [map_mul]; ring
        rw [this]
        refine add_mem ?_ ?_
        · have h2 := Ideal.mul_mem_mul h hw
          rwa [← pow_succ] at h2
        · have h2 := Ideal.mul_mem_mul (pBasisCompletion_map_mem_pow γ hγ ha) h'
          rwa [← pow_add] at h2
      · obtain ⟨a, ha, h⟩ := hu
        obtain ⟨a', ha', h'⟩ := hw
        refine ⟨a + a', add_mem ha ha', ?_⟩
        have : u + w - γ (a + a') = (u - γ a) + (w - γ a') := by rw [map_add]; ring
        rw [this]
        exact add_mem h h'
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨a', -, h'⟩ := L n _ ha
    refine ⟨a + a', ?_⟩
    rw [map_add, ← sub_sub]
    exact h'

private theorem pBasisCompletion_equiv_of_generic [Finite σ]
    (γ : A →+* MvPowerSeries σ (ResidueField A))
    (hγ : ∀ z, constantCoeff (γ z) = residue A z) (t : σ → A) (ht : ∀ j, t j ∈ maximalIdeal A)
    (htX : ∀ j, γ (t j) - X j ∈
      RingHom.ker (constantCoeff : MvPowerSeries σ (ResidueField A) →+* ResidueField A) ^ 2)
    (hm : maximalIdeal A ≤ Ideal.span (Set.range t) ⊔ maximalIdeal A ^ 2) :
    ∃ φ : AdicCompletion (maximalIdeal A) A ≃+* MvPowerSeries σ (ResidueField A),
      ∀ a, φ (AdicCompletion.of (maximalIdeal A) A a) = γ a := by
  set K := RingHom.ker (constantCoeff : MvPowerSeries σ (ResidueField A) →+* ResidueField A)
    with hKdef
  set Kx := Ideal.span (Set.range (X : σ → MvPowerSeries σ (ResidueField A))) with hKxdef
  have hK : K = Kx := pBasisCompletion_ker_eq_span
  have hcomp : IsAdicComplete Kx (MvPowerSeries σ (ResidueField A)) := by
    rw [hKxdef]
    infer_instance
  have key := pBasisCompletion_key γ hγ t ht htX hm
  have hle : ∀ n, maximalIdeal A ^ n ≤ (Kx ^ n).comap γ := fun n z hz => by
    rw [Ideal.mem_comap, ← hK]
    exact pBasisCompletion_map_mem_pow γ hγ hz
  have hev : ∀ {k n : ℕ} (hkn : k ≤ n) (d : AdicCompletion (maximalIdeal A) A),
      Ideal.Quotient.factorPow (maximalIdeal A) hkn (AdicCompletion.evalₐ (maximalIdeal A) n d) =
        AdicCompletion.evalₐ (maximalIdeal A) k d := by
    intro k n hkn d
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal A) A d
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    have h := c.property hkn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
    show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
    rw [Ideal.Quotient.eq, ← neg_sub]
    exact neg_mem h
  let f : (n : ℕ) → AdicCompletion (maximalIdeal A) A →+*
      MvPowerSeries σ (ResidueField A) ⧸ Kx ^ n :=
    fun n => (Ideal.quotientMap (Kx ^ n) γ (hle n)).comp
      (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom
  have hfapp : ∀ n d a, AdicCompletion.evalₐ (maximalIdeal A) n d = Ideal.Quotient.mk _ a →
      f n d = Ideal.Quotient.mk (Kx ^ n) (γ a) := by
    intro n d a h
    simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h,
      Ideal.quotientMap_mk]
  have hf : ∀ {k n : ℕ} (hkn : k ≤ n), (Ideal.Quotient.factorPow Kx hkn).comp (f n) = f k := by
    intro k n hkn
    ext d
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal A) n d)
    have hk : AdicCompletion.evalₐ (maximalIdeal A) k d = Ideal.Quotient.mk _ a := by
      rw [← hev hkn d, ← ha]
      rfl
    rw [RingHom.comp_apply, hfapp n d a ha.symm, hfapp k d a hk]
    rfl
  let Φ : AdicCompletion (maximalIdeal A) A →+* MvPowerSeries σ (ResidueField A) :=
    (AdicCompletion.ofAlgEquiv Kx).symm.toAlgHom.toRingHom.comp
      (AdicCompletion.liftRingHom Kx f hf)
  have hΦ : ∀ n d, Ideal.Quotient.mk (Kx ^ n) (Φ d) = f n d := by
    intro n d
    exact (AdicCompletion.mk_ofAlgEquiv_symm Kx n _).trans
      (AdicCompletion.evalₐ_liftRingHom Kx f hf n d)
  have hsep : ∀ s s' : MvPowerSeries σ (ResidueField A),
      (∀ n, Ideal.Quotient.mk (Kx ^ n) s = Ideal.Quotient.mk (Kx ^ n) s') → s = s' := by
    intro s s' h
    rw [IsHausdorff.eq_iff_smodEq (I := Kx)]
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
    exact h n
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).mpr fun d hd => AdicCompletion.ext_evalₐ fun n => ?_
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal A) n d)
    have h1 := hΦ n d
    rw [hd, map_zero, hfapp n d a ha.symm, eq_comm, Ideal.Quotient.eq_zero_iff_mem, ← hK] at h1
    rw [map_zero, ← ha, Ideal.Quotient.eq_zero_iff_mem]
    exact key n a h1
  have hsurj : Function.Surjective Φ := by
    intro s
    choose a ha using fun n => pBasisCompletion_surj γ hγ t ht htX s n
    have hc : ∀ n, a n ≡ a (n + 1) [SMOD (maximalIdeal A ^ n • ⊤ : Submodule A A)] := by
      intro n
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      apply key
      have : γ (a n - a (n + 1)) = (s - γ (a (n + 1))) - (s - γ (a n)) := by
        rw [map_sub]; ring
      rw [this]
      exact sub_mem (Ideal.pow_le_pow_right (Nat.le_succ n) (ha (n + 1))) (ha n)
    refine ⟨AdicCompletion.mk (maximalIdeal A) A
      (AdicCompletion.AdicCauchySequence.mk (maximalIdeal A) A a hc), hsep _ _ fun n => ?_⟩
    rw [hΦ, hfapp n _ (a n) (by rw [AdicCompletion.evalₐ_mk]; rfl), Ideal.Quotient.eq, ← hK,
      ← neg_sub]
    exact neg_mem (ha n)
  refine ⟨RingEquiv.ofBijective Φ ⟨hinj, hsurj⟩, fun z => hsep _ _ fun n => ?_⟩
  exact (hΦ n _).trans (hfapp n _ z (AdicCompletion.evalₐ_of _ n z))

end Generic

section PBasis

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] {ι : Type*} {b : ι → R}

private theorem pBasisCompletion_map_combination {S T : Type*} [CommRing S] [CommRing T]
    (φ : S →+* T) {κ : Type*} (c : κ → S) (a : (κ →₀ ℕ) →₀ S) :
    φ (PBasis.combination p c a) =
      PBasis.combination p (φ ∘ c) (Finsupp.mapRange φ (map_zero φ) a) := by
  unfold PBasis.combination
  rw [Finsupp.sum_mapRange_index
      (fun μ => by rw [zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]),
    map_finsuppSum]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [map_mul, map_pow, PBasis.map_monomial]

private theorem pBasisCompletion_residue_algebraMap (x : Ideal R) [x.IsPrime] (r : R) :
    residue (Localization.AtPrime x) (algebraMap R (Localization.AtPrime x) r) =
      algebraMap R x.ResidueField r := by
  rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime x) x.ResidueField]
  rfl

private theorem pBasisCompletion_data (hb : IsPBasis p b) (x : Ideal R) [x.IsPrime] (B₀ : Set ι)
    (hB₀ : IsPBasis p fun i : B₀ => algebraMap R x.ResidueField (b i)) :
    ∃ (γ : Localization.AtPrime x →+*
        MvPowerSeries (B₀ᶜ : Set ι) (ResidueField (Localization.AtPrime x)))
      (t : (B₀ᶜ : Set ι) → Localization.AtPrime x),
      (∀ r, γ (algebraMap R _ r) =
        MvPowerSeries.map (algebraMap R x.ResidueField) (taylorMap b B₀ᶜ r)) ∧
      (∀ z, constantCoeff (γ z) = residue _ z) ∧ (∀ j, t j ∈ maximalIdeal _) ∧
      (∀ j, γ (t j) - X j ∈ RingHom.ker (constantCoeff :
        MvPowerSeries (B₀ᶜ : Set ι) (ResidueField (Localization.AtPrime x)) →+* _) ^ 2) ∧
      maximalIdeal (Localization.AtPrime x) ≤
        Ideal.span (Set.range t) ⊔ maximalIdeal (Localization.AtPrime x) ^ 2 := by
  classical
  have hp : p.Prime := Fact.out
  have hT := taylorMap_isTaylorMap_of_isPBasis hb B₀ᶜ
  let Tay : R →+* MvPowerSeries (B₀ᶜ : Set ι) x.ResidueField :=
    (MvPowerSeries.map (algebraMap R x.ResidueField)).comp (taylorMap b B₀ᶜ)
  have hTc : ∀ r, constantCoeff (Tay r) = algebraMap R x.ResidueField r := by
    intro r
    simp only [Tay, RingHom.comp_apply, constantCoeff_map, hT.constantCoeff_apply]
  have hTin : ∀ i (hi : i ∈ B₀ᶜ),
      Tay (b i) = C (algebraMap R x.ResidueField (b i)) + X ⟨i, hi⟩ := by
    intro i hi
    simp only [Tay, RingHom.comp_apply, hT.apply_of_mem i hi, map_add, map_C, map_X]
    rfl
  have hTout : ∀ i, i ∈ B₀ → Tay (b i) = C (algebraMap R x.ResidueField (b i)) := by
    intro i hi
    simp only [Tay, RingHom.comp_apply, hT.apply_of_not_mem i (fun h => h hi), map_C]
  have hunit : ∀ y : x.primeCompl, IsUnit (Tay y) := by
    intro y
    rw [isUnit_iff_constantCoeff, hTc]
    exact Ne.isUnit (fun h => y.2 (Ideal.algebraMap_residueField_eq_zero.mp h))
  let γ : Localization.AtPrime x →+* MvPowerSeries (B₀ᶜ : Set ι) x.ResidueField :=
    IsLocalization.lift hunit
  have hγR : ∀ r, γ (algebraMap R _ r) = Tay r := IsLocalization.lift_eq hunit
  have hγ : ∀ z, constantCoeff (γ z) = residue (Localization.AtPrime x) z := by
    have h : (constantCoeff : MvPowerSeries (B₀ᶜ : Set ι) x.ResidueField →+* _).comp γ =
        residue (Localization.AtPrime x) :=
      IsLocalization.ringHom_ext x.primeCompl (RingHom.ext fun r => by
        simp only [RingHom.comp_apply, hγR, hTc, pBasisCompletion_residue_algebraMap])
    exact fun z => RingHom.congr_fun h z
  have : CharP (Localization.AtPrime x) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (algebraMap R (Localization.AtPrime x)), CharP.cast_eq_zero, map_zero])
  have : CharP x.ResidueField p := PBasis.charP_residueField x
  have : CharP (MvPowerSeries (B₀ᶜ : Set ι) x.ResidueField) p :=
    charP_of_injective_ringHom (f := C)
      (MvPowerSeries.C_injective (σ := (B₀ᶜ : Set ι)) (R := x.ResidueField)) p
  let b₀ : B₀ → Localization.AtPrime x := fun i => algebraMap R _ (b i)
  have hγb₀ : ∀ i : B₀, γ (b₀ i) = C (residue _ (b₀ i)) := by
    intro i
    simp only [b₀, hγR, hTout i.1 i.2, pBasisCompletion_residue_algebraMap]
  have hres_b₀ : (residue (Localization.AtPrime x)) ∘ b₀ =
      fun i : B₀ => algebraMap R x.ResidueField (b i) := by
    funext i
    exact pBasisCompletion_residue_algebraMap x (b i)
  have hE : ∀ e ∈ PBasis.combinations p b₀, γ e - C (residue _ e) ∈
      RingHom.ker (constantCoeff : MvPowerSeries (B₀ᶜ : Set ι) x.ResidueField →+* _) ^ p := by
    rintro _ ⟨a, -, rfl⟩
    unfold PBasis.combination
    rw [Finsupp.sum, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun μ _ => ?_
    have hmono : γ (PBasis.monomial b₀ μ) = C (residue _ (PBasis.monomial b₀ μ)) := by
      rw [PBasis.map_monomial γ b₀ μ, PBasis.map_monomial (residue _) b₀ μ,
        PBasis.map_monomial (C : x.ResidueField →+* MvPowerSeries (B₀ᶜ : Set ι) x.ResidueField)]
      congr 1
      funext i
      exact hγb₀ i
    have h : γ (a μ ^ p * PBasis.monomial b₀ μ) -
        C (residue _ (a μ ^ p * PBasis.monomial b₀ μ)) =
        (γ (a μ) - C (residue _ (a μ))) ^ p * C (residue _ (PBasis.monomial b₀ μ)) := by
      rw [sub_pow_char, map_mul, map_pow, hmono, map_mul, map_pow, map_mul, map_pow]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow
      (by rw [RingHom.mem_ker, map_sub, hγ, constantCoeff_C, sub_self]) p)
  have hr : ∀ j : (B₀ᶜ : Set ι), ∃ r ∈ PBasis.combinations p b₀,
      residue (Localization.AtPrime x) r = algebraMap R x.ResidueField (b j) := by
    intro j
    obtain ⟨a, ha, hab⟩ := hB₀.isPGenerating (algebraMap R x.ResidueField (b j))
    let l : x.ResidueField → Localization.AtPrime x := fun c =>
      if c = 0 then 0 else (residue_surjective c).choose
    have hl : ∀ c, residue _ (l c) = c := by
      intro c
      by_cases hc : c = 0
      · simp [l, hc]
      · simp only [l, if_neg hc]
        exact (residue_surjective c).choose_spec
    have hl0 : l 0 = 0 := by simp [l]
    refine ⟨PBasis.combination p b₀ (Finsupp.mapRange l hl0 a),
      ⟨_, fun μ hμ => ha μ (Finsupp.support_mapRange hμ), rfl⟩, ?_⟩
    have hmr : Finsupp.mapRange (residue (Localization.AtPrime x)) (map_zero _)
        (Finsupp.mapRange l hl0 a) = a := by
      ext μ
      simp [hl]
    rw [pBasisCompletion_map_combination, hres_b₀, hmr]
    exact hab
  choose r hrE hrres using hr
  let t : (B₀ᶜ : Set ι) → Localization.AtPrime x := fun j => algebraMap R _ (b j) - r j
  have ht : ∀ j, t j ∈ maximalIdeal (Localization.AtPrime x) := by
    intro j
    rw [← residue_eq_zero_iff, map_sub, hrres, pBasisCompletion_residue_algebraMap, sub_self]
  have htX : ∀ j, γ (t j) - X j ∈
      RingHom.ker (constantCoeff : MvPowerSeries (B₀ᶜ : Set ι) x.ResidueField →+* _) ^ 2 := by
    intro j
    have h1 : γ (t j) - X j = -(γ (r j) - C (residue _ (r j))) := by
      simp only [t, map_sub, hγR, hTin j.1 j.2, hrres, Subtype.coe_eta]
      ring
    rw [h1]
    exact neg_mem (Ideal.pow_le_pow_right hp.two_le (hE _ (hrE j)))
  have hJm : Ideal.span (Set.range t) ≤ maximalIdeal (Localization.AtPrime x) :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ht j)
  let G : Subsemiring (Localization.AtPrime x) :=
    { carrier := {y | ∃ e ∈ PBasis.combinations p b₀, y - e ∈ Ideal.span (Set.range t)}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      one_mem' := ⟨1, by simpa using PBasis.pow_mem (p := p) (b := b₀) 1, by simp⟩
      add_mem' := by
        rintro y y' ⟨e, he, h⟩ ⟨e', he', h'⟩
        refine ⟨e + e', add_mem he he', ?_⟩
        have : y + y' - (e + e') = (y - e) + (y' - e') := by ring
        rw [this]
        exact add_mem h h'
      mul_mem' := by
        rintro y y' ⟨e, he, h⟩ ⟨e', he', h'⟩
        refine ⟨e * e', PBasis.mul_mem he he', ?_⟩
        have : y * y' - e * e' = (y - e) * y' + e * (y' - e') := by ring
        rw [this]
        exact add_mem (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_left _ _ h') }
  have hGp : ∀ c, c ^ p ∈ G := fun c => ⟨c ^ p, PBasis.pow_mem c, by simp⟩
  have hGb : ∀ i, algebraMap R (Localization.AtPrime x) (b i) ∈ G := by
    intro i
    by_cases hi : i ∈ B₀
    · exact ⟨b₀ ⟨i, hi⟩, PBasis.mem_combinations _, by simp [b₀]⟩
    · exact ⟨r ⟨i, hi⟩, hrE _, Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩⟩
  have hGR : ∀ y : R, algebraMap R (Localization.AtPrime x) y ∈ G := by
    intro y
    obtain ⟨a, -, rfl⟩ := hb.isPGenerating y
    rw [pBasisCompletion_map_combination]
    unfold PBasis.combination PBasis.monomial
    simp only [Finsupp.sum, Finsupp.prod]
    refine sum_mem fun μ _ => G.mul_mem (hGp _) ?_
    exact prod_mem fun i _ => pow_mem (hGb i) _
  have hGA : ∀ z : Localization.AtPrime x, z ∈ G := by
    intro z
    obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective x.primeCompl z
    show IsLocalization.mk' (Localization.AtPrime x) y s ∈ G
    set u := IsLocalization.mk' (Localization.AtPrime x) (1 : R) s with hu_def
    have hu : u * algebraMap R _ s = 1 := by
      rw [hu_def, IsLocalization.mk'_spec, map_one]
    have hpow : u ^ p = u ^ (p - 1) * u := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
    have heq : IsLocalization.mk' (Localization.AtPrime x) y s =
        algebraMap R _ (y * (s : R) ^ (p - 1)) * u ^ p := by
      rw [IsLocalization.mk'_eq_mul_mk'_one, ← hu_def, hpow, map_mul, map_pow,
        show algebraMap R (Localization.AtPrime x) y * algebraMap R _ (s : R) ^ (p - 1) *
          (u ^ (p - 1) * u) = algebraMap R _ y * (u * algebraMap R _ (s : R)) ^ (p - 1) * u by ring,
        hu, one_pow, mul_one]
    rw [heq]
    exact G.mul_mem (hGR _) (hGp _)
  have hm : maximalIdeal (Localization.AtPrime x) ≤
      Ideal.span (Set.range t) ⊔ maximalIdeal (Localization.AtPrime x) ^ 2 := by
    intro z hz
    obtain ⟨e, he, hze⟩ := hGA z
    have hem : e ∈ maximalIdeal (Localization.AtPrime x) := by
      have : e = z - (z - e) := by ring
      rw [this]
      exact sub_mem hz (hJm hze)
    obtain ⟨a, ha, rfl⟩ := he
    have hzero : Finsupp.mapRange (residue (Localization.AtPrime x)) (map_zero _) a = 0 := by
      apply hB₀.isPIndependent
      · exact fun μ hμ => ha μ (Finsupp.support_mapRange hμ)
      · have h0 := pBasisCompletion_map_combination (p := p) (residue (Localization.AtPrime x)) b₀ a
        rw [hres_b₀] at h0
        exact h0.symm.trans ((residue_eq_zero_iff _).mpr hem)
    have hcoef : ∀ μ, a μ ∈ maximalIdeal (Localization.AtPrime x) := by
      intro μ
      have h1 := congrArg (fun f => f μ) hzero
      simpa [residue_eq_zero_iff] using h1
    have he2 : PBasis.combination p b₀ a ∈ maximalIdeal (Localization.AtPrime x) ^ 2 := by
      unfold PBasis.combination
      rw [Finsupp.sum]
      exact Ideal.sum_mem _ fun μ _ => Ideal.mul_mem_right _ _
        (Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (hcoef μ) p))
    exact Submodule.mem_sup.mpr ⟨z - _, hze, _, he2, sub_add_cancel _ _⟩
  exact ⟨γ, t, hγR, hγ, ht, htX, hm⟩

theorem pBasisCompletion_finite_compl [IsNoetherianRing R] (hb : IsPBasis p b) (x : Ideal R)
    [x.IsPrime] (B₀ : Set ι) (hB₀ : IsPBasis p fun i : B₀ => algebraMap R x.ResidueField (b i)) :
    B₀ᶜ.Finite := by
  obtain ⟨γ, t, -, hγ, ht, htX, -⟩ := pBasisCompletion_data hb x B₀ hB₀
  exact Set.finite_coe_iff.mp (pBasisCompletion_finite_of_generic γ hγ t ht htX)

theorem pBasisCompletion_exists_equiv [IsNoetherianRing R] (hb : IsPBasis p b) (x : Ideal R)
    [x.IsPrime] (B₀ : Set ι) (hB₀ : IsPBasis p fun i : B₀ => algebraMap R x.ResidueField (b i)) :
    ∃ φ : AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x) ≃+*
        MvPowerSeries (B₀ᶜ : Set ι) x.ResidueField,
      ∀ r : R, φ (AdicCompletion.of _ _ (algebraMap R (Localization.AtPrime x) r)) =
        MvPowerSeries.map (algebraMap R x.ResidueField) (taylorMap b B₀ᶜ r) := by
  obtain ⟨γ, t, hγR, hγ, ht, htX, hm⟩ := pBasisCompletion_data hb x B₀ hB₀
  have : Finite (B₀ᶜ : Set ι) := pBasisCompletion_finite_of_generic γ hγ t ht htX
  obtain ⟨φ, hφ⟩ := pBasisCompletion_equiv_of_generic γ hγ t ht htX hm
  exact ⟨φ, fun r => (hφ _).trans (hγR r)⟩

end PBasis

end LargeCharacteristic

end
