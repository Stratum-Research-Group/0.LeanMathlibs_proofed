import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePIndependence
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] (v : Valuation K ℝ≥0)

theorem exists_valuation_sum_pMonomial_eq_pow {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K) (hu1 : ∀ i, v (u i) = 1)
    (hu : ∀ a : (ι → Fin p) → K, (∀ I, v (a I) ≤ 1) → v (∑ I, pMonomial p u I * a I ^ p) < 1 → ∀ I, v (a I) < 1)
    (b : (ι → Fin p) → K) (hb : ∃ I, b I ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ v (∑ I, pMonomial p u I * b I ^ p) = v c ^ p := by
  classical
  obtain ⟨I0, -, hI0⟩ := Finset.exists_max_image Finset.univ (fun I => v (b I)) Finset.univ_nonempty
  have hc : b I0 ≠ 0 := by
    obtain ⟨I1, h1⟩ := hb
    intro h0
    have := hI0 I1 (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact h1 ((Valuation.zero_iff v).1 (le_antisymm this zero_le))
  refine ⟨b I0, hc, ?_⟩
  let a : (ι → Fin p) → K := fun I => b I / b I0
  have ha1 : ∀ I, v (a I) ≤ 1 := by
    intro I
    simp only [a, map_div₀]
    exact div_le_one_of_le₀ (hI0 I (Finset.mem_univ _)) zero_le
  have hsum : ∑ I, pMonomial p u I * b I ^ p = b I0 ^ p * ∑ I, pMonomial p u I * a I ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    simp only [a, div_pow]
    field_simp
  have hmon : ∀ I, v (pMonomial p u I) = 1 := by
    intro I
    simp [pMonomial, map_prod, map_pow, hu1]
  have hle : v (∑ I, pMonomial p u I * a I ^ p) ≤ 1 := by
    apply Valuation.map_sum_le
    intro I _
    rw [map_mul, hmon, one_mul, map_pow]
    exact pow_le_one₀ zero_le (ha1 I)
  have heq : v (∑ I, pMonomial p u I * a I ^ p) = 1 := by
    by_contra hne
    have := hu a ha1 (lt_of_le_of_ne hle hne) I0
    simp [a, div_self hc] at this
  rw [hsum, map_mul, heq, mul_one, map_pow]

theorem eq_of_valuation_pMonomial_mul_pow_eq {κ : Type} [Fintype κ] [DecidableEq κ] (x : κ → K) (hx0 : ∀ i, x i ≠ 0)
    (hx : ∀ (a : κ → Fin p) (z : K), (∏ i, v (x i) ^ (a i : ℕ)) = v z ^ p → a = 0)
    (J J' : κ → Fin p) (c c' : K) (hc : c ≠ 0)
    (h : v (pMonomial p x J) * v c ^ p = v (pMonomial p x J') * v c' ^ p) : J = J' := by
  classical
  have hpm : ∀ J : κ → Fin p, v (pMonomial p x J) = ∏ i, v (x i) ^ (J i : ℕ) := by
    intro J
    simp [pMonomial, map_prod, map_pow]
  let N : κ → Fin p := J - J'
  let e : κ → ℕ := fun i => ((N i : ℕ) + J' i) / p
  have hN : ∀ i, (N i : ℕ) + J' i = J i + e i * p := by
    intro i
    have h1 : N i + J' i = J i := by simp [N]
    have h2 := congrArg Fin.val h1
    rw [Fin.val_add] at h2
    have := Nat.div_add_mod ((N i : ℕ) + J' i) p
    simp only [e]
    linarith [Nat.mul_comm p (((N i : ℕ) + J' i) / p)]
  let z : K := c' * (∏ i, x i ^ e i) / c
  have hvx : ∀ i, v (x i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (hx0 i)
  have hvc : v c ≠ 0 := (Valuation.ne_zero_iff v).2 hc
  have hne : v (pMonomial p x J') * v c ^ p ≠ 0 := by
    rw [hpm]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hvx i)) (pow_ne_zero _ hvc)
  have e1 : (∏ i, v (x i) ^ (N i : ℕ)) * (∏ i, v (x i) ^ (J' i : ℕ)) =
      (∏ i, v (x i) ^ (J i : ℕ)) * (∏ i, v (x i) ^ e i) ^ p := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, ← pow_mul, ← pow_add, hN i]
  have key : (∏ i, v (x i) ^ (N i : ℕ)) = v z ^ p := by
    apply mul_right_cancel₀ hne
    calc (∏ i, v (x i) ^ (N i : ℕ)) * (v (pMonomial p x J') * v c ^ p)
        = ((∏ i, v (x i) ^ (N i : ℕ)) * (∏ i, v (x i) ^ (J' i : ℕ))) * v c ^ p := by rw [hpm]; ring
      _ = ((∏ i, v (x i) ^ (J i : ℕ)) * (∏ i, v (x i) ^ e i) ^ p) * v c ^ p := by rw [e1]
      _ = (v (pMonomial p x J) * v c ^ p) * (∏ i, v (x i) ^ e i) ^ p := by rw [hpm]; ring
      _ = (v (pMonomial p x J') * v c' ^ p) * (∏ i, v (x i) ^ e i) ^ p := by rw [h]
      _ = v z ^ p * (v (pMonomial p x J') * v c ^ p) := by
        simp only [z, map_div₀, map_mul, map_prod, map_pow, div_pow, mul_pow]
        field_simp
  have := hx N z key
  exact sub_eq_zero.1 this

theorem isPIndependent_sum_elim_of_residue_of_value {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (u : ι → K) (x : κ → K)
    (hu1 : ∀ i, v (u i) = 1)
    (hu : ∀ a : (ι → Fin p) → K, (∀ I, v (a I) ≤ 1) → v (∑ I, pMonomial p u I * a I ^ p) < 1 → ∀ I, v (a I) < 1)
    (hx0 : ∀ i, x i ≠ 0)
    (hx : ∀ (a : κ → Fin p) (z : K), (∏ i, v (x i) ^ (a i : ℕ)) = v z ^ p → a = 0) :
    IsPIndependent p (Sum.elim u x) := by
  classical
  intro a ha
  let b : (κ → Fin p) → (ι → Fin p) → K := fun J I => a (Sum.elim I J)
  let S : (κ → Fin p) → K := fun J => ∑ I, pMonomial p u I * b J I ^ p
  have hmon : ∀ (I : ι → Fin p) (J : κ → Fin p),
      pMonomial p (Sum.elim u x) (Sum.elim I J) = pMonomial p u I * pMonomial p x J := by
    intro I J
    simp [pMonomial, Fintype.prod_sum_type]
  have hsplit : ∑ K', pMonomial p (Sum.elim u x) K' * a K' ^ p = ∑ J, pMonomial p x J * S J := by
    rw [← (Equiv.sumArrowEquivProdArrow ι κ (Fin p)).symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [S, b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have : (Equiv.sumArrowEquivProdArrow ι κ (Fin p)).symm (I, J) = Sum.elim I J := rfl
    rw [this, hmon]
    ring
  rw [hsplit] at ha
  have hvx : ∀ J, v (pMonomial p x J) ≠ 0 := by
    intro J
    simp only [pMonomial, map_prod, map_pow]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((Valuation.ne_zero_iff v).2 (hx0 i))
  have hS : ∀ J, (∃ I, b J I ≠ 0) → ∃ c : K, c ≠ 0 ∧ v (S J) = v c ^ p := fun J hb =>
    exists_valuation_sum_pMonomial_eq_pow p v u hu1 hu (b J) hb
  have hb0 : ∀ J, ∀ I, b J I = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨J1, I1, hJ1⟩ := hcon
    obtain ⟨J0, -, hJ0⟩ := Finset.exists_max_image Finset.univ (fun J => v (pMonomial p x J * S J))
      Finset.univ_nonempty
    obtain ⟨c1, hc1, hvS1⟩ := hS J1 ⟨I1, hJ1⟩
    have hpos1 : v (pMonomial p x J1 * S J1) ≠ 0 := by
      rw [map_mul, hvS1]
      exact mul_ne_zero (hvx J1) (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hc1))
    have hpos0 : v (pMonomial p x J0 * S J0) ≠ 0 := by
      intro h0
      have := hJ0 J1 (Finset.mem_univ _)
      rw [h0] at this
      exact hpos1 (le_antisymm this zero_le)
    have hSJ0 : ∃ I, b J0 I ≠ 0 := by
      by_contra hz
      push Not at hz
      apply hpos0
      simp [S, hz, zero_pow hp.out.ne_zero]
    obtain ⟨c0, hc0, hvS0⟩ := hS J0 hSJ0
    have hlt : ∀ J ∈ Finset.univ \ {J0}, v (pMonomial p x J * S J) < v (pMonomial p x J0 * S J0) := by
      intro J hJ
      have hJne : J ≠ J0 := by simpa using hJ
      refine lt_of_le_of_ne (hJ0 J (Finset.mem_univ _)) fun heq => ?_
      by_cases hz : ∃ I, b J I ≠ 0
      · obtain ⟨c, hc, hvS⟩ := hS J hz
        rw [map_mul, map_mul, hvS, hvS0] at heq
        exact hJne (eq_of_valuation_pMonomial_mul_pow_eq p v x hx0 hx J J0 c c0 hc heq)
      · push Not at hz
        apply hpos0
        rw [← heq]
        simp [S, hz, zero_pow hp.out.ne_zero]
    have := Valuation.map_sum_eq_of_lt v (Finset.mem_univ J0) hlt
    rw [ha, map_zero] at this
    exact hpos0 this.symm
  intro K'
  have := hb0 (K' ∘ Sum.inr) (K' ∘ Sum.inl)
  simpa [b, Sum.elim_comp_inl_inr] using this

section
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence

variable {k : Type*} [Field k] [CharP k p]

def optionFamily {ι : Type} (s : k) (t : ι → k) : Option ι → k := fun o => Option.elim o s t

theorem mem_span_pMonomial_of_mem_span_comp_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (t : ι' → k) (f : k) (hf : f ∈ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p (t ∘ e)))) :
    f ∈ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t)) := by
  rw [mem_span_pMonomial_iff_exists_sum] at hf ⊢
  obtain ⟨a, ha⟩ := hf
  rw [sum_pMonomial_comp_equiv] at ha
  exact ⟨_, ha⟩

theorem isPIndependent_optionFamily_of_not_mem_span {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → k} (ht : IsPIndependent p t) {s : k}
    (hs : s ∉ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p t))) : IsPIndependent p (optionFamily s t) := by
  classical
  let e := Fintype.equivFin ι
  have ht' : IsPIndependent p (t ∘ e.symm) := isPIndependent_comp_equiv e.symm ht
  have hs' : s ∉ Submodule.span (frobeniusFieldRange p k) (Set.range (pMonomial p (t ∘ e.symm))) := fun h =>
    hs (mem_span_pMonomial_of_mem_span_comp_equiv p e.symm t s h)
  have h1 := isPIndependent_cons p ht' hs'
  let E : Option ι ≃ Fin (Fintype.card ι + 1) := (Equiv.optionCongr e).trans (finSuccEquiv _).symm
  have h2 := isPIndependent_comp_equiv E h1
  have h3 : (Fin.cons s (t ∘ e.symm) : Fin (Fintype.card ι + 1) → k) ∘ E = optionFamily s t := by
    funext o
    cases o with
    | none => simp [E, optionFamily]
    | some i => simp [E, optionFamily]
  rwa [h3] at h2

theorem card_le_finrank_of_isPIndependent (hf : Module.Finite (frobeniusFieldRange p k) k) {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → k}
    (ht : IsPIndependent p t) : Fintype.card ι ≤ Module.finrank (frobeniusFieldRange p k) k := by
  have h1 := (linearIndependent_pMonomial_of_isPIndependent p ht).fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at h1
  exact (Nat.lt_pow_self hp.out.one_lt).le.trans h1

def sumFinSuccEquivOption (ι : Type) (M : ℕ) : ι ⊕ Fin (M + 1) ≃ Option (ι ⊕ Fin M) where
  toFun := fun x => Sum.elim (fun i => some (Sum.inl i))
    (fun j => Option.elim (finSuccEquiv M j) none (fun j' => some (Sum.inr j'))) x
  invFun := fun o => Option.elim o (Sum.inr 0) (Sum.elim Sum.inl (fun j => Sum.inr j.succ))
  left_inv := by
    rintro (i | j)
    · rfl
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp
  right_inv := by
    rintro (_ | i | j) <;> simp

theorem exists_isPBasis_sum_elim_of_isPIndependent (hf : Module.Finite (frobeniusFieldRange p k) k) {ι : Type} [Fintype ι] [DecidableEq ι] (t0 : ι → k)
    (ht0 : IsPIndependent p t0) : ∃ (M : ℕ) (t : Fin M → k), IsPBasis p (Sum.elim t0 t) := by
  classical
  let P : ℕ → Prop := fun M => ∃ t : Fin M → k, IsPIndependent p (Sum.elim t0 t)
  have hP0 : P 0 := by
    refine ⟨Fin.elim0, ?_⟩
    have h := isPIndependent_comp_equiv (Equiv.sumEmpty ι (Fin 0)) ht0
    convert h using 1
    funext x
    rcases x with i | j
    · rfl
    · exact j.elim0
  obtain ⟨t, ht⟩ : P (Nat.findGreatest P (Module.finrank (frobeniusFieldRange p k) k)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨_, t, isPBasis_of_forall_eq_sum_of_isPIndependent p (fun f => (mem_span_pMonomial_iff_exists_sum p f).1 ?_) ht⟩
  by_contra hfs
  have h1 := isPIndependent_optionFamily_of_not_mem_span p ht hfs
  have h2 := isPIndependent_comp_equiv (sumFinSuccEquivOption ι _) h1
  have h3 : optionFamily f (Sum.elim t0 t) ∘ sumFinSuccEquivOption ι _ = Sum.elim t0 (Fin.cons f t) := by
    funext x
    rcases x with i | j
    · rfl
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp [sumFinSuccEquivOption, optionFamily]
  rw [h3] at h2
  have hb := card_le_finrank_of_isPIndependent p hf h2
  simp only [Fintype.card_sum, Fintype.card_fin] at hb
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) (by omega) ⟨_, h2⟩

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis
