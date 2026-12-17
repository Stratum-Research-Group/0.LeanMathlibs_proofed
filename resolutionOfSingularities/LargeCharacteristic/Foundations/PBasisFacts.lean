import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.PBasis

namespace LargeCharacteristic

variable {p : ℕ}

section Transport

variable {R : Type*} [CommRing R] {ι ι' : Type*}

private theorem PBasis.monomial_mapDomain {f : ι' → ι} (hf : Function.Injective f) (b : ι → R)
    (μ : ι' →₀ ℕ) : PBasis.monomial b (Finsupp.mapDomain f μ) = PBasis.monomial (b ∘ f) μ := by
  unfold PBasis.monomial
  rw [Finsupp.prod_mapDomain_index_inj hf]
  rfl

private theorem PBasis.combination_mapDomain {f : ι' → ι} (hf : Function.Injective f) (b : ι → R)
    (a : (ι' →₀ ℕ) →₀ R) :
    PBasis.combination p b (Finsupp.mapDomain (Finsupp.mapDomain f) a) =
      PBasis.combination p (b ∘ f) a := by
  unfold PBasis.combination
  rw [Finsupp.sum_mapDomain_index_inj (Finsupp.mapDomain_injective hf)]
  simp only [PBasis.monomial_mapDomain hf]

private theorem PBasis.isRestricted_mapDomain (hp : 0 < p) {f : ι' → ι} (hf : Function.Injective f)
    {μ : ι' →₀ ℕ} (hμ : PBasis.IsRestricted p μ) :
    PBasis.IsRestricted p (Finsupp.mapDomain f μ) := by
  intro i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hi
    rw [Finsupp.mapDomain_apply_of_injective hf]
    exact hμ j
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hi]
    exact hp

private theorem IsPIndependent.comp_injective (hp : 0 < p) {b : ι → R} (hb : IsPIndependent p b)
    {f : ι' → ι} (hf : Function.Injective f) : IsPIndependent p (b ∘ f) := by
  classical
  intro a ha h0
  have h := hb (Finsupp.mapDomain (Finsupp.mapDomain f) a) (fun μ hμ => by
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ)
      exact PBasis.isRestricted_mapDomain hp hf (ha ν hν))
    (by rw [PBasis.combination_mapDomain hf]; exact h0)
  exact Finsupp.mapDomain_injective (Finsupp.mapDomain_injective hf) (h.trans Finsupp.mapDomain_zero.symm)

private theorem PBasis.map_combination (hp : p ≠ 0) {S : Type*} [CommRing S] (φ : R →+* S) (b : ι → R)
    (a : (ι →₀ ℕ) →₀ R) :
    φ (PBasis.combination p b a) =
      PBasis.combination p (fun i => φ (b i)) (Finsupp.mapRange φ (map_zero φ) a) := by
  unfold PBasis.combination PBasis.monomial
  rw [Finsupp.sum_mapRange_index (fun μ => by simp [zero_pow hp]), map_finsuppSum]
  refine Finsupp.sum_congr fun μ _ => ?_
  simp [Finsupp.prod, map_prod]

end Transport

section FieldLemmas

variable {k k' k'' : Type*} [Field k] [Field k'] [Field k'']

theorem PBasis.inv_mem_closure_pow_union [Fact p.Prime] [CharP k p] (B : Set k) {x : k}
    (hx : x ∈ Subring.closure (Set.range (fun y : k => y ^ p) ∪ B)) :
    x⁻¹ ∈ Subring.closure (Set.range (fun y : k => y ^ p) ∪ B) := by
  have hp := (Fact.out : p.Prime)
  have key : x⁻¹ = x ^ (p - 1) * (x⁻¹) ^ p := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [hp.ne_zero]
    · have hxp : x ^ p = x ^ (p - 1) * x := by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
      rw [inv_pow, hxp, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), one_mul]
  rw [key]
  exact Subring.mul_mem _ (Subring.pow_mem _ hx _)
    (Subring.subset_closure (Or.inl ⟨x⁻¹, rfl⟩))

theorem IsPSeparable.comp [Fact p.Prime] {j₁ : k →+* k'} {j₂ : k' →+* k''}
    (h₁ : IsPSeparable p j₁) (h₂ : IsPSeparable p j₂) : IsPSeparable p (j₂.comp j₁) := by
  intro s hs
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let e : s ≃ (j₁ '' s) := Equiv.Set.image j₁ s j₁.injective
  have ht : IsPIndependent p (Subtype.val : (j₁ '' s) → k') := by
    have := (h₁ s hs).comp_injective hp e.symm.injective
    convert this using 1
    funext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp [e]
  have := (h₂ _ ht).comp_injective hp e.injective
  convert this using 1
  funext x
  simp [e]

theorem IsPSeparable.of_comp [Fact p.Prime] {j₁ : k →+* k'} {j₂ : k' →+* k''}
    (h : IsPSeparable p (j₂.comp j₁)) : IsPSeparable p j₁ := by
  intro s hs a ha h0
  have hp := (Fact.out : p.Prime)
  have h' := h s hs (Finsupp.mapRange j₂ (map_zero j₂) a)
    (fun μ hμ => ha μ (Finsupp.support_mapRange hμ)) (by
      have := PBasis.map_combination hp.ne_zero j₂ (fun x : s => j₁ x) a
      rw [h0, map_zero] at this
      simpa using this.symm)
  ext μ
  have := congrArg (· μ) h'
  simpa using this

end FieldLemmas

section Algebra

variable {R : Type*} [CommRing R] {ι : Type*}

private theorem PBasis.combination_zero' (b : ι → R) : PBasis.combination p b 0 = 0 := by
  simp [PBasis.combination]

private theorem PBasis.combination_add [Fact p.Prime] [CharP R p] (b : ι → R)
    (a a' : (ι →₀ ℕ) →₀ R) :
    PBasis.combination p b (a + a') = PBasis.combination p b a + PBasis.combination p b a' := by
  unfold PBasis.combination
  exact Finsupp.sum_add_index' (fun μ => by simp [zero_pow (Fact.out : p.Prime).ne_zero])
    (fun μ c d => by rw [add_pow_char, add_mul])

private theorem PBasis.combination_mapRange_mul [Fact p.Prime] (b : ι → R) (d : R)
    (a : (ι →₀ ℕ) →₀ R) :
    PBasis.combination p b (Finsupp.mapRange (d * ·) (mul_zero d) a) =
      d ^ p * PBasis.combination p b a := by
  unfold PBasis.combination
  rw [Finsupp.sum_mapRange_index (fun μ => by simp [zero_pow (Fact.out : p.Prime).ne_zero]),
    Finsupp.mul_sum]
  refine Finsupp.sum_congr fun μ _ => ?_
  ring

private theorem PBasis.monomial_add (b : ι → R) (μ ν : ι →₀ ℕ) :
    PBasis.monomial b (μ + ν) = PBasis.monomial b μ * PBasis.monomial b ν := by
  unfold PBasis.monomial
  exact Finsupp.prod_add_index' (fun i => pow_zero _) (fun i m n => pow_add _ _ _)

private theorem PBasis.monomial_single_one (b : ι → R) (i : ι) :
    PBasis.monomial b (Finsupp.single i 1) = b i := by
  simp [PBasis.monomial]

private theorem PBasis.monomial_eq_pow_mul (b : ι → R) (μ : ι →₀ ℕ) :
    PBasis.monomial b μ =
      PBasis.monomial b (Finsupp.mapRange (· / p) (Nat.zero_div p) μ) ^ p *
        PBasis.monomial b (Finsupp.mapRange (· % p) (Nat.zero_mod p) μ) := by
  classical
  unfold PBasis.monomial
  rw [Finsupp.prod_of_support_subset _ (Finsupp.support_mapRange) _ (fun i _ => pow_zero _),
    Finsupp.prod_of_support_subset _ (Finsupp.support_mapRange) _ (fun i _ => pow_zero _),
    Finsupp.prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finsupp.mapRange_apply]
  rw [← pow_mul, ← pow_add, Nat.div_add_mod']

private theorem PBasis.isRestricted_mod (hp : 0 < p) (μ : ι →₀ ℕ) :
    PBasis.IsRestricted p (Finsupp.mapRange (· % p) (Nat.zero_mod p) μ) :=
  fun i => by simpa using Nat.mod_lt _ hp

end Algebra

section Generation

variable {k : Type*} [Field k]

private theorem PBasis.exists_combination_of_mem_closure [Fact p.Prime] [CharP k p] (B : Set k) {x : k}
    (hx : x ∈ Subring.closure (Set.range (fun y : k => y ^ p) ∪ B)) :
    ∃ a : (B →₀ ℕ) →₀ k, (∀ μ ∈ a.support, PBasis.IsRestricted p μ) ∧
      PBasis.combination p (Subtype.val : B → k) a = x := by
  classical
  have hp := (Fact.out : p.Prime)
  let Kp : Subfield k := (frobenius k p).fieldRange
  have hsub : Subring.closure (Set.range (fun y : k => y ^ p) ∪ B) ≤
      (Algebra.adjoin Kp B).toSubring := by
    refine Subring.closure_le.mpr (Set.union_subset ?_ Algebra.subset_adjoin)
    rintro _ ⟨y, rfl⟩
    exact Subalgebra.algebraMap_mem (Algebra.adjoin Kp B) (⟨y ^ p, y, by rw [frobenius_def]⟩ : Kp)
  have hx' : x ∈ Subalgebra.toSubmodule (Algebra.adjoin Kp B) := hsub hx
  rw [Algebra.adjoin_eq_span] at hx'
  clear hx hsub
  induction hx' using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨μ, rfl⟩ : ∃ μ : B →₀ ℕ, PBasis.monomial (Subtype.val : B → k) μ = m := by
      induction hm using Submonoid.closure_induction with
      | mem b hb => exact ⟨Finsupp.single ⟨b, hb⟩ 1, PBasis.monomial_single_one _ _⟩
      | one => exact ⟨0, PBasis.monomial_zero _⟩
      | mul m m' _ _ h h' =>
        obtain ⟨μ, rfl⟩ := h
        obtain ⟨μ', rfl⟩ := h'
        exact ⟨μ + μ', PBasis.monomial_add _ _ _⟩
    refine ⟨Finsupp.single (Finsupp.mapRange (· % p) (Nat.zero_mod p) μ)
      (PBasis.monomial (Subtype.val : B → k) (Finsupp.mapRange (· / p) (Nat.zero_div p) μ)),
      fun ν hν => ?_, ?_⟩
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hν)]
      exact PBasis.isRestricted_mod hp.pos μ
    · rw [PBasis.combination_single hp.ne_zero, ← PBasis.monomial_eq_pow_mul]
  | zero => exact ⟨0, by simp, PBasis.combination_zero' _⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨a', ha', rfl⟩ := hz
    refine ⟨a + a', fun μ hμ => ?_, PBasis.combination_add _ _ _⟩
    rcases Finset.mem_union.mp (Finsupp.support_add hμ) with h | h
    exacts [ha μ h, ha' μ h]
  | smul c y _ hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨d, hd⟩ := c.2
    refine ⟨Finsupp.mapRange (d * ·) (mul_zero d) a,
      fun μ hμ => ha μ (Finsupp.support_mapRange hμ), ?_⟩
    rw [PBasis.combination_mapRange_mul]
    show _ = (c : k) * _
    rw [← hd, frobenius_def]

end Generation

section Insert

variable {k : Type*} [Field k]

private theorem PBasis.combination_finset_sum {R : Type*} [CommRing R] {ι κ : Type*} [Fact p.Prime]
    [CharP R p] (b : ι → R) (s : Finset κ) (f : κ → (ι →₀ ℕ) →₀ R) :
    PBasis.combination p b (∑ i ∈ s, f i) = ∑ i ∈ s, PBasis.combination p b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PBasis.combination_zero']
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, PBasis.combination_add, ih]

private theorem PBasis.isPIndependent_option [Fact p.Prime] [CharP k p] {B : Set k}
    (hB : IsPIndependent p (Subtype.val : B → k)) {x : k}
    (hx : x ∉ Subfield.closure (Set.range (fun y : k => y ^ p) ∪ B)) :
    IsPIndependent p (fun o : Option B => o.elim x Subtype.val) := by
  classical
  have hp := (Fact.out : p.Prime)
  set L := Subfield.closure (Set.range (fun y : k => y ^ p) ∪ B) with hL
  have hxp : x ^ p ∈ L := Subfield.subset_closure (Or.inl ⟨x, rfl⟩)
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hxp⟩ : L)) := by
    refine X_pow_sub_C_irreducible_of_prime hp fun y hy => hx ?_
    have h1 : (y : k) ^ p = x ^ p := by simpa using congrArg Subtype.val hy
    have h2 : (y : k) = x := frobenius_inj k p (by simpa [frobenius_def] using h1)
    exact h2 ▸ y.2
  have hmin : minpoly L x = Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hxp⟩ : L) :=
    (minpoly.eq_of_irreducible_of_monic hirr
      (by rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]; rfl)
      (Polynomial.monic_X_pow_sub_C _ hp.ne_zero)).symm
  have hdeg : (minpoly L x).natDegree = p := by
    rw [hmin, Polynomial.natDegree_X_pow_sub_C]
  have hli := (linearIndependent_pow (K := L) x).comp (Fin.cast hdeg.symm) (Fin.cast_injective _)
  have hmono : ∀ μ : B →₀ ℕ, PBasis.monomial (Subtype.val : B → k) μ ∈ L := fun μ => by
    unfold PBasis.monomial Finsupp.prod
    exact L.prod_mem fun i _ => L.pow_mem (Subfield.subset_closure (Or.inr i.2)) _
  intro a ha h0
  let fib : (Option B →₀ ℕ) → Fin p := fun ν => ⟨ν none % p, Nat.mod_lt _ hp.pos⟩
  have hfib : ∀ ν ∈ a.support, ((fib ν : Fin p) : ℕ) = ν none := fun ν hν =>
    Nat.mod_eq_of_lt (ha ν hν none)
  let g : Fin p → L := fun i => ⟨∑ ν ∈ a.support.filter (fun ν => fib ν = i),
      a ν ^ p * PBasis.monomial (Subtype.val : B → k) ν.some,
    Subfield.sum_mem _ fun ν _ =>
      Subfield.mul_mem _ (Subfield.subset_closure (Or.inl ⟨a ν, rfl⟩)) (hmono _)⟩
  have hc : PBasis.combination p (fun o : Option B => o.elim x Subtype.val) a =
      ∑ ν ∈ a.support, a ν ^ p * (x ^ (ν none) * PBasis.monomial (Subtype.val : B → k) ν.some) := by
    unfold PBasis.combination
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    congr 1
    unfold PBasis.monomial
    rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    rfl
  have hg0 : ∀ i, g i = 0 := by
    refine Fintype.linearIndependent_iff.mp hli g ?_
    simp only [Function.comp_apply, Fin.val_cast, Algebra.smul_def]
    show ∑ i, (g i : k) * x ^ (i : ℕ) = 0
    rw [← h0, hc, ← Finset.sum_fiberwise_of_maps_to (g := fib) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν hν => ?_
    obtain ⟨hν1, hν2⟩ := Finset.mem_filter.mp hν
    rw [← hν2, hfib ν hν1]
    ring
  ext ν
  by_contra hne
  have hν : ν ∈ a.support := Finsupp.mem_support_iff.mpr hne
  let ai : (B →₀ ℕ) →₀ k :=
    ∑ ν' ∈ a.support.filter (fun ν' => fib ν' = fib ν), Finsupp.single ν'.some (a ν')
  have hai : PBasis.combination p (Subtype.val : B → k) ai = (g (fib ν) : k) := by
    simp only [ai, g]
    rw [PBasis.combination_finset_sum]
    exact Finset.sum_congr rfl fun ν' _ => PBasis.combination_single hp.ne_zero _ _ _
  have hres : ∀ μ ∈ ai.support, PBasis.IsRestricted p μ := by
    intro μ hμ
    obtain ⟨ν', hν', hμ'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hμ)
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hμ')]
    intro b
    rw [Finsupp.some_apply]
    exact ha ν' (Finset.mem_filter.mp hν').1 _
  have hai0 : ai = 0 := hB ai hres (by rw [hai, hg0 (fib ν)]; rfl)
  have hval : ai ν.some = a ν := by
    simp only [ai, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro ν' hν' hne'
      rw [Finsupp.single_apply, if_neg]
      intro heq
      apply hne'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hν'
      ext o
      cases o with
      | none =>
        have e1 := hfib ν' h1
        have e2 := hfib ν hν
        rw [h2] at e1
        omega
      | some b =>
        have := congrArg (fun f => f b) heq
        simpa [Finsupp.some_apply] using this
    · intro h
      exact (h (Finset.mem_filter.mpr ⟨hν, rfl⟩)).elim
  rw [hai0] at hval
  exact hne (by simpa using hval.symm)

end Insert

section Maximal

variable {k : Type*} [Field k]

private theorem PBasis.eq_zero_of_support_subset {R : Type*} [CommRing R] {ι ι' : Type*} {b : ι → R}
    {f : ι' → ι} (hf : Function.Injective f) (hbf : IsPIndependent p (b ∘ f))
    {a : (ι →₀ ℕ) →₀ R} (ha : ∀ μ ∈ a.support, PBasis.IsRestricted p μ)
    (hsupp : ∀ μ ∈ a.support, ↑μ.support ⊆ Set.range f) (h0 : PBasis.combination p b a = 0) :
    a = 0 := by
  classical
  have hFi : Function.Injective (Finsupp.mapDomain f : (ι' →₀ ℕ) → (ι →₀ ℕ)) :=
    Finsupp.mapDomain_injective hf
  have hl : ↑a.support ⊆ Set.range (Finsupp.mapDomain f : (ι' →₀ ℕ) → (ι →₀ ℕ)) :=
    fun μ hμ => ⟨Finsupp.comapDomain f μ hf.injOn,
      Finsupp.mapDomain_comapDomain f hf μ (hsupp μ hμ)⟩
  have ha' := Finsupp.mapDomain_comapDomain (Finsupp.mapDomain f) hFi a hl
  set a' := Finsupp.comapDomain (Finsupp.mapDomain f) a hFi.injOn
  have h' : a' = 0 := by
    refine hbf a' (fun ν hν => ?_) (by rw [← PBasis.combination_mapDomain hf, ha', h0])
    have hν' : Finsupp.mapDomain f ν ∈ a.support := by
      rw [Finsupp.mem_support_iff] at hν ⊢
      simpa [a', Finsupp.comapDomain_apply] using hν
    intro i
    have := ha _ hν' (f i)
    rwa [Finsupp.mapDomain_apply_of_injective hf] at this
  rw [← ha', h', Finsupp.mapDomain_zero]

private theorem PBasis.mem_subring_closure_of_mem_subfield_closure [Fact p.Prime] [CharP k p]
    (B : Set k) {x : k} (hx : x ∈ Subfield.closure (Set.range (fun y : k => y ^ p) ∪ B)) :
    x ∈ Subring.closure (Set.range (fun y : k => y ^ p) ∪ B) := by
  let F : Subfield k :=
    { Subring.closure (Set.range (fun y : k => y ^ p) ∪ B) with
      inv_mem' := fun y hy => PBasis.inv_mem_closure_pow_union B hy }
  exact (Subfield.closure_le (t := F)).mpr Subring.subset_closure hx

theorem PBasis.isPBasis_of_maximal [Fact p.Prime] [CharP k p] {B : Set k}
    (hB : IsPIndependent p (Subtype.val : B → k))
    (hmax : ∀ x, x ∉ B → ¬ IsPIndependent p (Subtype.val : ↥(insert x B : Set k) → k)) :
    IsPBasis p (Subtype.val : B → k) := by
  classical
  have hp := (Fact.out : p.Prime)
  refine ⟨hB, fun x => ?_⟩
  by_cases hxS : x ∈ Subring.closure (Set.range (fun y : k => y ^ p) ∪ B)
  · exact PBasis.exists_combination_of_mem_closure B hxS
  · exfalso
    have hxF : x ∉ Subfield.closure (Set.range (fun y : k => y ^ p) ∪ B) := fun h =>
      hxS (PBasis.mem_subring_closure_of_mem_subfield_closure B h)
    have hxB : x ∉ B := fun h => hxS (Subring.subset_closure (Or.inr h))
    apply hmax x hxB
    have hopt := PBasis.isPIndependent_option hB hxF
    let f : ↥(insert x B : Set k) → Option B := fun y =>
      if h : (y : k) ∈ B then some ⟨y, h⟩ else none
    have hf : Function.Injective f := by
      intro y y' hyy
      simp only [f] at hyy
      split_ifs at hyy with h1 h2 h2
      · have := Option.some_inj.mp hyy
        exact Subtype.ext (Subtype.mk.inj this)
      · apply Subtype.ext
        rcases y.2 with e | e
        · rcases y'.2 with e' | e'
          · rw [e, e']
          · exact absurd e' h2
        · exact absurd e h1
    have := hopt.comp_injective hp.pos hf
    convert this using 1
    funext y
    simp only [Function.comp_apply, f]
    split_ifs with h
    · rfl
    · rcases y.2 with e | e
      · exact e
      · exact absurd e h

theorem PBasis.exists_isPBasis_superset [Fact p.Prime] [CharP k p] {s : Set k}
    (hs : IsPIndependent p (Subtype.val : s → k)) :
    ∃ B : Set k, s ⊆ B ∧ IsPBasis p (Subtype.val : B → k) := by
  classical
  have H : ∀ c ⊆ {B : Set k | IsPIndependent p (Subtype.val : B → k)}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ {B : Set k | IsPIndependent p (Subtype.val : B → k)},
        ∀ t ∈ c, t ⊆ ub := by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ?_, fun t ht => Set.subset_sUnion_of_mem ht⟩
    intro a ha h0
    let T : Finset k := (a.support.biUnion fun μ => μ.support).image Subtype.val
    have hT : (T : Set k) ⊆ ⋃ S ∈ c, id S := by
      intro y hy
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨S, hS, hzS⟩ := Set.mem_sUnion.mp z.2
      exact Set.mem_biUnion hS hzS
    obtain ⟨S, hS, hTS⟩ :=
      DirectedOn.exists_mem_subset_of_finset_subset_biUnion (f := id) hne hchain.directedOn hT
    have hSU : S ⊆ ⋃₀ c := Set.subset_sUnion_of_mem hS
    refine PBasis.eq_zero_of_support_subset (Set.inclusion_injective hSU)
      (show IsPIndependent p ((Subtype.val : ↥(⋃₀ c) → k) ∘ Set.inclusion hSU) from hc hS) ha ?_ h0
    intro μ hμ z hz
    have : (z : k) ∈ S :=
      hTS (Finset.mem_image.mpr ⟨z, Finset.mem_biUnion.mpr ⟨μ, hμ, hz⟩, rfl⟩)
    exact ⟨⟨z, this⟩, rfl⟩
  obtain ⟨B, hsB, hmax⟩ := zorn_subset_nonempty _ H s hs
  exact ⟨B, hsB, PBasis.isPBasis_of_maximal hmax.prop fun x hx hind =>
    hx (hmax.mem_of_prop_insert hind)⟩

end Maximal

section Levels

variable {R : Type*} [CommRing R] {ι : Type*}

private theorem PBasis.combination_add_pow [Fact p.Prime] [CharP R p] (n : ℕ) (b : ι → R)
    (a a' : (ι →₀ ℕ) →₀ R) :
    PBasis.combination (p ^ n) b (a + a') =
      PBasis.combination (p ^ n) b a + PBasis.combination (p ^ n) b a' := by
  unfold PBasis.combination
  exact Finsupp.sum_add_index'
    (fun μ => by simp [zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)])
    (fun μ c d => by rw [add_pow_char_pow, add_mul])

private theorem PBasis.combination_finset_sum_pow [Fact p.Prime] [CharP R p] (n : ℕ)
    {κ : Type*} (b : ι → R) (s : Finset κ) (f : κ → (ι →₀ ℕ) →₀ R) :
    PBasis.combination (p ^ n) b (∑ i ∈ s, f i) =
      ∑ i ∈ s, PBasis.combination (p ^ n) b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PBasis.combination_zero']
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, PBasis.combination_add_pow, ih]

private theorem PBasis.monomial_smul_add (b : ι → R) (κ ρ : ι →₀ ℕ) :
    PBasis.monomial b (p • κ + ρ) = PBasis.monomial b κ ^ p * PBasis.monomial b ρ := by
  rw [PBasis.monomial_add]
  congr 1
  unfold PBasis.monomial
  rw [Finsupp.prod_of_support_subset _ Finsupp.support_smul _ (fun i _ => pow_zero _),
    Finsupp.prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, ← pow_mul, mul_comm]

private theorem PBasis.levels [Fact p.Prime] [CharP R p] {b : ι → R} (hb : IsPBasis p b) :
    ∀ e : ℕ, (∀ x : R, ∃ a : (ι →₀ ℕ) →₀ R, (∀ μ ∈ a.support, PBasis.IsRestricted (p ^ e) μ) ∧
        PBasis.combination (p ^ e) b a = x) ∧
      (∀ a : (ι →₀ ℕ) →₀ R, (∀ μ ∈ a.support, PBasis.IsRestricted (p ^ e) μ) →
        PBasis.combination (p ^ e) b a = 0 → a = 0) := by
  classical
  have hp := (Fact.out : p.Prime)
  intro e
  induction e with
  | zero =>
    refine ⟨fun x => ⟨Finsupp.single 0 x, fun μ hμ => ?_, ?_⟩, fun a ha h0 => ?_⟩
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hμ)]
      intro i
      simp
    · rw [PBasis.combination_single (by simp), PBasis.monomial_zero, pow_zero, pow_one, mul_one]
    · have hz : ∀ μ ∈ a.support, μ = 0 := fun μ hμ => by
        ext i
        have := ha μ hμ i
        simp only [pow_zero] at this
        simp
        omega
      have hc : PBasis.combination (p ^ 0) b a = a 0 := by
        unfold PBasis.combination
        rw [Finsupp.sum, Finset.sum_eq_single 0]
        · simp [PBasis.monomial_zero]
        · intro μ hμ hne
          exact absurd (hz μ hμ) hne
        · intro h
          rw [Finsupp.notMem_support_iff.mp h]
          simp
      ext μ
      by_contra hne
      have hμ := Finsupp.mem_support_iff.mpr hne
      rw [hz μ hμ] at hne
      exact hne (by rw [← hc, h0]; rfl)
  | succ e ih =>
    obtain ⟨ihex, ihind⟩ := ih
    have hpe : p ^ (e + 1) = p ^ e * p := pow_succ p e
    let ρf : (ι →₀ ℕ) → (ι →₀ ℕ) := fun l => Finsupp.mapRange (· % p) (Nat.zero_mod p) l
    let κf : (ι →₀ ℕ) → (ι →₀ ℕ) := fun l => Finsupp.mapRange (· / p) (Nat.zero_div p) l
    have hinj : ∀ l l' : ι →₀ ℕ, ρf l = ρf l' → κf l = κf l' → l = l' := by
      intro l l' h1 h2
      ext i
      have e1 := congrArg (fun f => f i) h1
      have e2 := congrArg (fun f => f i) h2
      simp only [ρf, κf, Finsupp.mapRange_apply] at e1 e2
      rw [← Nat.div_add_mod (l i) p, ← Nat.div_add_mod (l' i) p, e1, e2]
    refine ⟨fun x => ?_, fun a ha h0 => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := hb.2 x
      choose! d hd hdc using fun ρ (_ : ρ ∈ c.support) => ihex (c ρ)
      refine ⟨∑ ρ ∈ c.support, ∑ κ ∈ (d ρ).support, Finsupp.single (p • κ + ρ) (d ρ κ), ?_, ?_⟩
      · intro μ hμ i
        obtain ⟨ρ, hρ, hμ1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hμ)
        obtain ⟨κ, hκ, hμ2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hμ1)
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hμ2)]
        have h1 := hd ρ hρ κ hκ i
        have h2 := hc ρ hρ i
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        rw [hpe]
        calc p * κ i + ρ i < p * κ i + p := by omega
          _ = p * (κ i + 1) := by ring
          _ ≤ p * p ^ e := Nat.mul_le_mul_left _ h1
          _ = p ^ e * p := mul_comm _ _
      · calc PBasis.combination (p ^ (e + 1)) b
              (∑ ρ ∈ c.support, ∑ κ ∈ (d ρ).support, Finsupp.single (p • κ + ρ) (d ρ κ))
            = ∑ ρ ∈ c.support, ∑ κ ∈ (d ρ).support,
                d ρ κ ^ (p ^ (e + 1)) * PBasis.monomial b (p • κ + ρ) := by
              rw [PBasis.combination_finset_sum_pow]
              refine Finset.sum_congr rfl fun ρ _ => ?_
              rw [PBasis.combination_finset_sum_pow]
              exact Finset.sum_congr rfl fun κ _ =>
                PBasis.combination_single (pow_ne_zero _ hp.ne_zero) _ _ _
          _ = ∑ ρ ∈ c.support, c ρ ^ p * PBasis.monomial b ρ := by
              refine Finset.sum_congr rfl fun ρ hρ => ?_
              rw [← hdc ρ hρ]
              unfold PBasis.combination
              rw [Finsupp.sum, sum_pow_char, Finset.sum_mul]
              refine Finset.sum_congr rfl fun κ _ => ?_
              rw [PBasis.monomial_smul_add, hpe, pow_mul]
              ring
          _ = PBasis.combination p b c := by
              unfold PBasis.combination
              rw [Finsupp.sum]
    · let Sp : (ι →₀ ℕ) →₀ R := ∑ l ∈ a.support,
        Finsupp.single (ρf l) (a l ^ (p ^ e) * PBasis.monomial b (κf l))
      have hS0 : Sp = 0 := by
        refine hb.1 Sp (fun μ hμ => ?_) ?_
        · obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hμ)
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hl)]
          exact PBasis.isRestricted_mod hp.pos l
        · rw [← h0, PBasis.combination_finset_sum]
          unfold PBasis.combination
          rw [Finsupp.sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finsupp.sum_single_index (by simp [zero_pow hp.ne_zero])]
          rw [PBasis.monomial_eq_pow_mul b l, hpe, pow_mul]
          simp only [ρf, κf]
          ring
      have hfib : ∀ ρ0, ∑ l ∈ a.support.filter (fun l => ρf l = ρ0),
          a l ^ (p ^ e) * PBasis.monomial b (κf l) = 0 := by
        intro ρ0
        have := congrArg (fun f => f ρ0) hS0
        simp only [Sp, Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.coe_zero,
          Pi.zero_apply] at this
        rw [Finset.sum_filter]
        exact this
      ext l0
      by_contra hne
      have hl0 : l0 ∈ a.support := Finsupp.mem_support_iff.mpr hne
      let aρ : (ι →₀ ℕ) →₀ R := ∑ l ∈ a.support.filter (fun l => ρf l = ρf l0),
        Finsupp.single (κf l) (a l)
      have haρ : aρ = 0 := by
        refine ihind aρ (fun μ hμ => ?_) ?_
        · obtain ⟨l, hl, hμl⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hμ)
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hμl)]
          intro i
          have := ha l (Finset.mem_filter.mp hl).1 i
          rw [hpe] at this
          simp only [κf, Finsupp.mapRange_apply]
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)
        · rw [PBasis.combination_finset_sum_pow, ← hfib (ρf l0)]
          exact Finset.sum_congr rfl fun l _ =>
            PBasis.combination_single (pow_ne_zero _ hp.ne_zero) _ _ _
      have hval : aρ (κf l0) = a l0 := by
        simp only [aρ, Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single l0]
        · simp
        · intro l hl hne'
          rw [Finsupp.single_apply, if_neg]
          exact fun h => hne' (hinj l l0 (Finset.mem_filter.mp hl).2 h)
        · intro h
          exact (h (Finset.mem_filter.mpr ⟨hl0, rfl⟩)).elim
      rw [haρ] at hval
      exact hne (by simpa using hval.symm)

end Levels

section Remaining

variable {R : Type*} [CommRing R] {ι : Type*}

theorem IsPBasis.existsUnique_combination_pow [Fact p.Prime] [CharP R p] {b : ι → R}
    (hb : IsPBasis p b) (e : ℕ) (x : R) :
    ∃! a : (ι →₀ ℕ) →₀ R, (∀ μ ∈ a.support, PBasis.IsRestricted (p ^ e) μ) ∧
      PBasis.combination (p ^ e) b a = x := by
  classical
  obtain ⟨hex, hind⟩ := PBasis.levels hb e
  obtain ⟨a, ha, hax⟩ := hex x
  refine ⟨a, ⟨ha, hax⟩, fun a' ⟨ha', hax'⟩ => ?_⟩
  have hsub : PBasis.combination (p ^ e) b (a' - a) =
      PBasis.combination (p ^ e) b a' - PBasis.combination (p ^ e) b a := by
    rw [eq_sub_iff_add_eq, ← PBasis.combination_add_pow, sub_add_cancel]
  have h0 := hind (a' - a) (fun μ hμ => ?_) (by rw [hsub, hax', hax, sub_self])
  · exact sub_eq_zero.mp h0
  · rcases Finset.mem_union.mp (Finsupp.support_sub hμ) with h | h
    exacts [ha' μ h, ha μ h]

theorem PBasis.isPIndependent_of_isUnit_det [Fact p.Prime] [CharP R p] [IsReduced R] {m : ℕ}
    (b : Fin m → R) (D : Fin m → Derivation ℤ R R)
    (hD : IsUnit (Matrix.det (Matrix.of fun i j => D i (b j)))) : IsPIndependent p b := by
  classical
  have hp := (Fact.out : p.Prime)
  set A : Matrix (Fin m) (Fin m) R := Matrix.of fun i j => D i (b j) with hA
  let E : Fin m → Derivation ℤ R R := fun i => ∑ l, A⁻¹ i l • D l
  have hsum : ∀ (F : Fin m → Derivation ℤ R R) (x : R), (∑ l, F l) x = ∑ l, F l x := by
    intro F x
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert l s hl ih => rw [Finset.sum_insert hl, Finset.sum_insert hl, Derivation.add_apply, ih]
  have hE : ∀ i j, E i (b j) = if i = j then 1 else 0 := by
    intro i j
    have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hD
    have h2 := congrArg (fun M => M i j) h1
    simp only [Matrix.mul_apply, Matrix.one_apply] at h2
    rw [← h2]
    simp only [E]
    rw [hsum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, hA, Matrix.of_apply]
  have hpow : ∀ (F : Derivation ℤ R R) (x : R), F (x ^ p) = 0 := by
    intro F x
    rw [Derivation.leibniz_pow]
    simp [nsmul_eq_mul]
  have hcast : ∀ n : ℕ, (n : R) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hunit : ∀ n : ℕ, 1 ≤ n → n < p → IsUnit (n : R) := by
    intro n h1 h2
    have hn : (n : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have := (IsUnit.mk0 _ hn).map (ZMod.castHom (dvd_refl p) R)
    simpa using this
  have hconst : ∀ (i : Fin m) (s : Finset (Fin m)) (f : Fin m → R),
      (∀ j ∈ s, E i (f j) = 0) → E i (∏ j ∈ s, f j) = 0 := by
    intro i s f hf
    refine Finset.prod_induction f (fun x => E i x = 0) (fun x y hx hy => ?_)
      (Derivation.map_one_eq_zero _) hf
    rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have hbpow : ∀ (i j : Fin m) (k : ℕ), j ≠ i → E i (b j ^ k) = 0 := by
    intro i j k hji
    rw [Derivation.leibniz_pow, hE, if_neg (Ne.symm hji), smul_zero, smul_zero]
  have hmonoF : ∀ μ : Fin m →₀ ℕ, PBasis.monomial b μ = ∏ j, b j ^ μ j := fun μ =>
    Finsupp.prod_fintype _ _ (fun j => pow_zero _)
  have hmono : ∀ (i : Fin m) (μ : Fin m →₀ ℕ), 1 ≤ μ i →
      E i (PBasis.monomial b μ) = (μ i : R) * PBasis.monomial b (μ - Finsupp.single i 1) := by
    intro i μ hμ
    rw [hmonoF, hmonoF, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, b j ^ (μ - Finsupp.single i 1 : Fin m →₀ ℕ) j =
        ∏ j ∈ Finset.univ.erase i, b j ^ μ j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), Nat.sub_zero]
    rw [hrest, Derivation.leibniz, hconst i _ _ (fun j hj => hbpow i j _
      (Finset.ne_of_mem_erase hj)), smul_zero, zero_add, Derivation.leibniz_pow, hE, if_pos rfl,
      Finsupp.tsub_apply, Finsupp.single_eq_same]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
    ring
  have hmono0 : ∀ (i : Fin m) (μ : Fin m →₀ ℕ), μ i = 0 → E i (PBasis.monomial b μ) = 0 := by
    intro i μ hμ
    rw [hmonoF]
    refine hconst i _ _ fun j _ => ?_
    by_cases hji : j = i
    · rw [hji, hμ, pow_zero, Derivation.map_one_eq_zero]
    · exact hbpow i j _ hji
  have hzero : ∀ a : (Fin m →₀ ℕ) →₀ R, (∀ μ ∈ a.support, μ = 0) →
      PBasis.combination p b a = 0 → a = 0 := by
    intro a hz h0
    have hc : PBasis.combination p b a = a 0 ^ p := by
      unfold PBasis.combination
      rw [Finsupp.sum, Finset.sum_eq_single 0]
      · simp [PBasis.monomial_zero]
      · intro μ hμ hne
        exact absurd (hz μ hμ) hne
      · intro h
        rw [Finsupp.notMem_support_iff.mp h, zero_pow hp.ne_zero, zero_mul]
    have ha0 : a 0 = 0 := IsReduced.eq_zero _ ⟨p, by rw [← hc, h0]⟩
    ext μ
    by_contra hne
    have hμ := Finsupp.mem_support_iff.mpr hne
    rw [hz μ hμ] at hne
    exact hne ha0
  have core : ∀ N : ℕ, ∀ a : (Fin m →₀ ℕ) →₀ R, (∀ μ ∈ a.support, PBasis.IsRestricted p μ) →
      (∀ μ ∈ a.support, ∑ j, μ j ≤ N) → PBasis.combination p b a = 0 → a = 0 := by
    intro N
    induction N with
    | zero =>
      intro a _ hdeg h0
      refine hzero a (fun μ hμ => ?_) h0
      ext j
      have := hdeg μ hμ
      have hj := Finset.single_le_sum (fun l _ => Nat.zero_le (μ l)) (Finset.mem_univ j)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    | succ N ih =>
      intro a ha hdeg h0
      have key : ∀ i, ∀ μ ∈ a.support, 1 ≤ μ i → a μ = 0 := by
        intro i
        let a' : (Fin m →₀ ℕ) →₀ R := ∑ μ ∈ a.support.filter (fun μ => 1 ≤ μ i),
          Finsupp.single (μ - Finsupp.single i 1) ((μ i : R) * a μ)
        have h' : PBasis.combination p b a' = E i (PBasis.combination p b a) := by
          rw [PBasis.combination_finset_sum]
          unfold PBasis.combination
          rw [Finsupp.sum, map_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finsupp.sum_single_index (by simp [zero_pow hp.ne_zero]), Derivation.leibniz,
            hpow, smul_zero, add_zero, smul_eq_mul]
          split_ifs with hμi
          · rw [hmono i μ hμi, mul_pow, hcast]
            ring
          · rw [hmono0 i μ (by omega), mul_zero]
        have hinj : ∀ μ ν : Fin m →₀ ℕ, 1 ≤ μ i → 1 ≤ ν i →
            μ - Finsupp.single i 1 = ν - Finsupp.single i 1 → μ = ν := by
          intro μ ν hμ hν h
          ext j
          have := congrArg (fun f => f j) h
          simp only [Finsupp.tsub_apply, Finsupp.single_apply] at this
          split_ifs at this with hij
          · subst hij
            omega
          · omega
        have ha' : a' = 0 := by
          refine ih a' (fun μ hμ => ?_) (fun μ hμ => ?_) (by rw [h', h0, map_zero])
          · obtain ⟨ν, hν, hμν⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hμ)
            rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hμν)]
            intro j
            have := ha ν (Finset.mem_filter.mp hν).1 j
            rw [Finsupp.tsub_apply]
            omega
          · obtain ⟨ν, hν, hμν⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hμ)
            rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hμν)]
            obtain ⟨hν1, hν2⟩ := Finset.mem_filter.mp hν
            have hd := hdeg ν hν1
            have e1 := Finset.add_sum_erase Finset.univ (fun j => ν j) (Finset.mem_univ i)
            have e2 := Finset.add_sum_erase Finset.univ
              (fun j => (ν - Finsupp.single i 1 : Fin m →₀ ℕ) j) (Finset.mem_univ i)
            have e3 : ∑ j ∈ Finset.univ.erase i, (ν - Finsupp.single i 1 : Fin m →₀ ℕ) j =
                ∑ j ∈ Finset.univ.erase i, ν j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj),
                Nat.sub_zero]
            have e4 : (ν - Finsupp.single i 1 : Fin m →₀ ℕ) i = ν i - 1 := by
              rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
        intro μ hμ hμi
        have hval : a' (μ - Finsupp.single i 1) = (μ i : R) * a μ := by
          simp only [a', Finsupp.finsetSum_apply]
          rw [Finset.sum_eq_single μ]
          · simp
          · intro ν hν hne
            rw [Finsupp.single_apply, if_neg]
            exact fun h => hne (hinj ν μ (Finset.mem_filter.mp hν).2 hμi h)
          · intro h
            exact (h (Finset.mem_filter.mpr ⟨hμ, hμi⟩)).elim
        rw [ha'] at hval
        exact (hunit _ hμi (ha μ hμ i)).mul_right_eq_zero.mp (by simpa using hval.symm)
      refine hzero a (fun μ hμ => ?_) h0
      ext j
      by_contra hne
      exact (Finsupp.mem_support_iff.mp hμ) (key j μ hμ (by simp at hne; omega))
  intro a ha h0
  exact core (a.support.sup fun μ => ∑ j, μ j) a ha
    (fun μ hμ => Finset.le_sup (f := fun μ : Fin m →₀ ℕ => ∑ j, μ j) hμ) h0

theorem IsPBasis.isLocalization [Fact p.Prime] [CharP R p] {b : ι → R} (hb : IsPBasis p b)
    (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    IsPBasis p (fun i => algebraMap R S (b i)) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hmul : ∀ (u : S) (a : (ι →₀ ℕ) →₀ R),
      PBasis.combination p (fun i => algebraMap R S (b i))
        (Finsupp.mapRange (fun c => algebraMap R S c * u) (by simp) a) =
        u ^ p * algebraMap R S (PBasis.combination p b a) := by
    intro u a
    have : Finsupp.mapRange (fun c => algebraMap R S c * u) (by simp) a =
        Finsupp.mapRange (u * ·) (mul_zero u)
          (Finsupp.mapRange (algebraMap R S) (map_zero _) a) := by
      ext μ
      simp [mul_comm]
    rw [this, PBasis.combination_mapRange_mul, PBasis.map_combination hp.ne_zero]
  constructor
  · intro a' ha' h0
    obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finset M (a'.support.image a')
    choose! r hr using fun μ (hμ : μ ∈ a'.support) => hm (a' μ) (Finset.mem_image_of_mem _ hμ)
    let rr : (ι →₀ ℕ) →₀ R := Finsupp.onFinset a'.support
      (fun μ => if μ ∈ a'.support then r μ else 0) (by
        intro μ h
        by_contra h'
        simp [h'] at h)
    have hrr : ∀ μ, algebraMap R S (rr μ) = algebraMap R S m * a' μ := by
      intro μ
      by_cases hμ : μ ∈ a'.support
      · simp only [rr, Finsupp.onFinset_apply, if_pos hμ]
        rw [hr μ hμ, Algebra.smul_def]
      · simp only [rr, Finsupp.onFinset_apply, if_neg hμ, map_zero]
        rw [Finsupp.notMem_support_iff.mp hμ, mul_zero]
    have hrs : ∀ μ ∈ rr.support, μ ∈ a'.support := by
      intro μ hμ
      by_contra h'
      have : rr μ = 0 := by simp only [rr, Finsupp.onFinset_apply, if_neg h']
      exact (Finsupp.mem_support_iff.mp hμ) this
    have h1 : algebraMap R S (PBasis.combination p b rr) = 0 := by
      have := hmul 1 rr
      rw [one_pow, one_mul] at this
      rw [← this]
      have e : Finsupp.mapRange (fun c => algebraMap R S c * 1) (by simp) rr =
          Finsupp.mapRange (algebraMap R S m * ·) (mul_zero _) a' := by
        ext μ
        simp [hrr]
      rw [e, PBasis.combination_mapRange_mul, h0, mul_zero]
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M S _).mp h1
    have h2 : Finsupp.mapRange ((t : R) * ·) (mul_zero _) rr = 0 := by
      refine hb.1 _ (fun μ hμ => ha' μ (hrs μ (Finsupp.support_mapRange hμ))) ?_
      rw [PBasis.combination_mapRange_mul]
      calc (t : R) ^ p * PBasis.combination p b rr
          = (t : R) ^ (p - 1) * ((t : R) * PBasis.combination p b rr) := by
            rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
        _ = 0 := by rw [ht, mul_zero]
    ext μ
    have e1 := congrArg (fun f => algebraMap R S (f μ)) h2
    simp only [Finsupp.mapRange_apply, map_mul, Finsupp.coe_zero, Pi.zero_apply, map_zero,
      hrr] at e1
    have ut := IsLocalization.map_units S t
    have um := IsLocalization.map_units S m
    rw [← mul_assoc] at e1
    exact (((ut.mul um).mul_right_eq_zero).mp e1)
  · intro y
    obtain ⟨⟨x, m⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    obtain ⟨a, ha, hax⟩ := hb.2 (x * (m : R) ^ (p - 1))
    refine ⟨Finsupp.mapRange (fun c => algebraMap R S c * IsLocalization.mk' S (1 : R) m)
      (by simp) a, fun μ hμ => ha μ (Finsupp.support_mapRange hμ), ?_⟩
    rw [hmul, hax, map_mul, map_pow]
    show _ = IsLocalization.mk' S x m
    rw [IsLocalization.mk'_eq_mul_mk'_one (M := M) (S := S) x m]
    have hu : IsLocalization.mk' S (1 : R) m * algebraMap R S m = 1 := by
      rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_self]
    have key : IsLocalization.mk' S (1 : R) m ^ p * algebraMap R S m ^ (p - 1) =
        IsLocalization.mk' S (1 : R) m := by
      calc IsLocalization.mk' S (1 : R) m ^ p * algebraMap R S m ^ (p - 1)
          = IsLocalization.mk' S (1 : R) m *
              (IsLocalization.mk' S (1 : R) m * algebraMap R S m) ^ (p - 1) := by
            rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
        _ = IsLocalization.mk' S (1 : R) m := by rw [hu, one_pow, mul_one]
    rw [mul_left_comm, key]

theorem PBasis.isPBasis_mvPolynomial {k : Type*} [Field k] [Fact p.Prime] [CharP k p]
    {b : ι → k} (hb : IsPBasis p b) (τ : Type*) :
    IsPBasis p (Sum.elim (fun i => MvPolynomial.C (b i)) MvPolynomial.X :
      ι ⊕ τ → MvPolynomial τ k) := by
  classical
  have hp := (Fact.out : p.Prime)
  have _ : ExpChar k p := ExpChar.prime hp
  set fam : ι ⊕ τ → MvPolynomial τ k := Sum.elim (fun i => MvPolynomial.C (b i)) MvPolynomial.X
    with hfam
  have hsplit : ∀ (μ : ι →₀ ℕ) (ν : τ →₀ ℕ),
      Finsupp.sumElim μ ν = Finsupp.mapDomain Sum.inl μ + Finsupp.mapDomain Sum.inr ν := by
    intro μ ν
    ext x
    cases x with
    | inl i =>
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
      rfl
    | inr t =>
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]
      rfl
  have hmono : ∀ (μ : ι →₀ ℕ) (ν : τ →₀ ℕ), PBasis.monomial fam (Finsupp.sumElim μ ν) =
      MvPolynomial.C (PBasis.monomial b μ) * MvPolynomial.monomial ν 1 := by
    intro μ ν
    rw [hsplit, PBasis.monomial_add, PBasis.monomial_mapDomain Sum.inl_injective,
      PBasis.monomial_mapDomain Sum.inr_injective, MvPolynomial.monomial_eq, map_one, one_mul]
    congr 1
    unfold PBasis.monomial Finsupp.prod
    rw [map_prod]
    simp [fam]
  have hpowp : ∀ f : MvPolynomial τ k, f ^ p =
      ∑ γ ∈ f.support, MvPolynomial.monomial (p • γ) (MvPolynomial.coeff γ f ^ p) := by
    intro f
    rw [← MvPolynomial.map_frobenius_expand p]
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [MvPolynomial.expand_monomial, MvPolynomial.map_monomial, frobenius_def]
  constructor
  · intro A hA h0
    let μf : ((ι ⊕ τ) →₀ ℕ) → (ι →₀ ℕ) := fun l => l.comapDomain Sum.inl Sum.inl_injective.injOn
    let νf : ((ι ⊕ τ) →₀ ℕ) → (τ →₀ ℕ) := fun l => l.comapDomain Sum.inr Sum.inr_injective.injOn
    have hlsum : ∀ l, Finsupp.sumElim (μf l) (νf l) = l := by
      intro l
      ext x
      cases x <;> rfl
    have hνr : ∀ l ∈ A.support, ∀ t, νf l t < p := fun l hlA t => hA l hlA (Sum.inr t)
    have hμr : ∀ l ∈ A.support, PBasis.IsRestricted p (μf l) := fun l hlA i =>
      hA l hlA (Sum.inl i)
    have hrel : ∑ l ∈ A.support, ∑ γ ∈ (A l).support, MvPolynomial.monomial (p • γ + νf l)
        (MvPolynomial.coeff γ (A l) ^ p * PBasis.monomial b (μf l)) = 0 := by
      rw [← h0]
      unfold PBasis.combination
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e1 : PBasis.monomial fam l =
          MvPolynomial.C (PBasis.monomial b (μf l)) * MvPolynomial.monomial (νf l) 1 := by
        rw [← hmono, hlsum]
      rw [e1, hpowp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← mul_assoc, MvPolynomial.C_apply, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
        add_zero, mul_one]
    have hcoef : ∀ (γ0 : τ →₀ ℕ) (l0 : (ι ⊕ τ) →₀ ℕ), l0 ∈ A.support →
        MvPolynomial.coeff γ0 (A l0) = 0 := by
      intro γ0 l0 hl0
      set ν0 := νf l0 with hν0
      have heq : ∀ l ∈ A.support, ∀ γ : τ →₀ ℕ,
          (p • γ + νf l = p • γ0 + ν0 ↔ γ = γ0 ∧ νf l = ν0) := by
        intro l hl γ
        constructor
        · intro h
          have key : ∀ t, γ t = γ0 t ∧ νf l t = ν0 t := by
            intro t
            have ht := congrArg (fun f => f t) h
            simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at ht
            have h1 := hνr l hl t
            have h2 := hνr l0 hl0 t
            have m1 : (p * γ t + νf l t) % p = νf l t := by
              rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
            have m2 : (p * γ0 t + ν0 t) % p = ν0 t := by
              rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
            have eν : νf l t = ν0 t := by rw [← m1, ← m2, ht]
            refine ⟨?_, eν⟩
            rw [eν] at ht
            exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel ht)
          exact ⟨Finsupp.ext fun t => (key t).1, Finsupp.ext fun t => (key t).2⟩
        · rintro ⟨rfl, h⟩
          rw [h]
      have hc := congrArg (MvPolynomial.coeff (p • γ0 + ν0)) hrel
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_zero_apply] at hc
      have hc' : ∑ l ∈ A.support.filter (fun l => νf l = ν0),
          MvPolynomial.coeff γ0 (A l) ^ p * PBasis.monomial b (μf l) = 0 := by
        rw [← hc, Finset.sum_filter]
        refine Finset.sum_congr rfl fun l hl => ?_
        split_ifs with hν
        · rw [Finset.sum_eq_single γ0]
          · rw [if_pos (by rw [hν])]
          · intro γ _ hγ
            rw [if_neg]
            intro h
            exact hγ ((heq l hl γ).mp h).1
          · intro hγ0
            rw [if_pos (by rw [hν]), MvPolynomial.notMem_support_iff.mp hγ0,
              zero_pow hp.ne_zero, zero_mul]
        · symm
          refine Finset.sum_eq_zero fun γ _ => ?_
          rw [if_neg]
          intro h
          exact hν ((heq l hl γ).mp h).2
      let F : (ι →₀ ℕ) →₀ k := ∑ l ∈ A.support.filter (fun l => νf l = ν0),
        Finsupp.single (μf l) (MvPolynomial.coeff γ0 (A l))
      have hF : F = 0 := by
        refine hb.1 F (fun μ hμ => ?_) ?_
        · obtain ⟨l, hl, hμl⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hμ)
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hμl)]
          exact hμr l (Finset.mem_filter.mp hl).1
        · rw [PBasis.combination_finset_sum, ← hc']
          exact Finset.sum_congr rfl fun l _ => PBasis.combination_single hp.ne_zero _ _ _
      have hval : F (μf l0) = MvPolynomial.coeff γ0 (A l0) := by
        simp only [F, Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single l0]
        · simp
        · intro l hl hne
          rw [Finsupp.single_apply, if_neg]
          intro h
          apply hne
          rw [← hlsum l, ← hlsum l0, h, (Finset.mem_filter.mp hl).2]
        · intro h
          exact (h (Finset.mem_filter.mpr ⟨hl0, rfl⟩)).elim
      rw [← hval, hF, Finsupp.coe_zero, Pi.zero_apply]
    refine Finsupp.ext fun l => ?_
    by_cases hl : l ∈ A.support
    · refine MvPolynomial.ext _ _ fun γ => ?_
      rw [hcoef γ l hl]
      simp
    · exact Finsupp.notMem_support_iff.mp hl
  · intro f
    choose! α hαr hαc using fun γ (_ : γ ∈ f.support) => hb.2 (MvPolynomial.coeff γ f)
    let gm : (τ →₀ ℕ) → (τ →₀ ℕ) := fun γ => Finsupp.mapRange (· / p) (Nat.zero_div p) γ
    let rm : (τ →₀ ℕ) → (τ →₀ ℕ) := fun γ => Finsupp.mapRange (· % p) (Nat.zero_mod p) γ
    refine ⟨∑ γ ∈ f.support, ∑ μ ∈ (α γ).support, Finsupp.single (Finsupp.sumElim μ (rm γ))
      (MvPolynomial.C (α γ μ) * MvPolynomial.monomial (gm γ) 1), fun l hl => ?_, ?_⟩
    · obtain ⟨γ, hγ, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hl)
      obtain ⟨μ, hμ, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]
      intro x
      cases x with
      | inl i => exact hαr γ hγ μ hμ i
      | inr t => exact PBasis.isRestricted_mod hp.pos γ t
    · rw [PBasis.combination_finset_sum]
      conv_rhs => rw [MvPolynomial.as_sum f]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [PBasis.combination_finset_sum]
      have hγsplit : p • gm γ + rm γ = γ := by
        ext t
        simp only [gm, rm, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.mapRange_apply]
        exact Nat.div_add_mod (γ t) p
      calc ∑ μ ∈ (α γ).support, PBasis.combination p fam
            (Finsupp.single (Finsupp.sumElim μ (rm γ))
              (MvPolynomial.C (α γ μ) * MvPolynomial.monomial (gm γ) 1))
          = ∑ μ ∈ (α γ).support, MvPolynomial.monomial γ (α γ μ ^ p * PBasis.monomial b μ) := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [PBasis.combination_single hp.ne_zero, hmono, mul_pow, ← map_pow,
              MvPolynomial.monomial_pow, one_pow, MvPolynomial.C_mul_monomial,
              MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, hγsplit, mul_one, mul_one]
        _ = MvPolynomial.monomial γ (MvPolynomial.coeff γ f) := by
            rw [← map_sum, ← hαc γ hγ, PBasis.combination, Finsupp.sum]

end Remaining

section SeparableRemaining

variable {k k' : Type*} [Field k] [Field k']

theorem isPSeparable_iff_exists_isPBasis [Fact p.Prime] [CharP k p] [CharP k' p]
    (j : k →+* k') :
    IsPSeparable p j ↔
      ∃ B : Set k, IsPBasis p (Subtype.val : B → k) ∧ IsPIndependent p (fun x : B => j x) := by
  classical
  have hp := (Fact.out : p.Prime)
  constructor
  · intro h
    obtain ⟨B, -, hB⟩ := PBasis.exists_isPBasis_superset (p := p) (s := (∅ : Set k))
      (isPIndependent_of_isEmpty hp.ne_zero _)
    exact ⟨B, hB, h B hB.1⟩
  · rintro ⟨B, hB, hjB⟩ s hs a ha h0
    set N := a.support with hN
    choose! lam hlr hlc using fun ν (_ : ν ∈ N) =>
      hB.2 (PBasis.monomial (Subtype.val : s → k) ν)
    set M : Finset (B →₀ ℕ) := N.biUnion fun ν => (lam ν).support with hM
    let v : N → M → k := fun ν μ => lam ν μ
    have hv : LinearIndependent k v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hΛ : ∑ ν : N, Finsupp.mapRange (g ν * ·) (mul_zero _) (lam ν) = 0 := by
        ext μ
        rw [Finsupp.finsetSum_apply]
        simp only [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hμ : μ ∈ M
        · have := congrArg (fun f => f ⟨μ, hμ⟩) hg
          simpa [v, Finset.sum_apply] using this
        · refine Finset.sum_eq_zero fun ν _ => ?_
          have : lam ν μ = 0 := Finsupp.notMem_support_iff.mp fun h =>
            hμ (Finset.mem_biUnion.mpr ⟨ν, ν.2, h⟩)
          rw [this, mul_zero]
      have hG : ∑ ν : N, Finsupp.single (ν : s →₀ ℕ) (g ν) = 0 := by
        refine hs _ (fun μ hμ => ?_) ?_
        · obtain ⟨ν, -, hμν⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hμ)
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hμν)]
          exact ha ν ν.2
        · rw [PBasis.combination_finset_sum]
          have e := congrArg (PBasis.combination p (Subtype.val : B → k)) hΛ
          rw [PBasis.combination_finset_sum, PBasis.combination_zero'] at e
          rw [← e]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [PBasis.combination_single hp.ne_zero, PBasis.combination_mapRange_mul, hlc ν ν.2]
      intro ν
      have := congrArg (fun f => f (ν : s →₀ ℕ)) hG
      simp only [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at this
      rw [Finset.sum_eq_single ν] at this
      · simpa using this
      · intro ν' _ hne
        rw [Finsupp.single_apply, if_neg]
        exact fun h => hne (Subtype.ext h)
      · intro h
        exact absurd (Finset.mem_univ ν) h
    let _ : Algebra k k' := j.toAlgebra
    have _ : FaithfulSMul k k' := (faithfulSMul_iff_algebraMap_injective k k').mpr j.injective
    have hw := (linearIndependent_algebraMap_comp_iff (S := k')).mpr hv
    have hmonoj : ∀ ν : s →₀ ℕ, PBasis.monomial (fun x : s => j x) ν =
        j (PBasis.monomial (Subtype.val : s → k) ν) := fun ν => by
      unfold PBasis.monomial Finsupp.prod
      rw [map_prod]
      simp [map_pow]
    have hΛ' : ∑ ν : N, Finsupp.mapRange (a ν * ·) (mul_zero _)
        (Finsupp.mapRange j (map_zero j) (lam ν)) = 0 := by
      refine hjB _ (fun μ hμ => ?_) ?_
      · obtain ⟨ν, -, hμν⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hμ)
        exact hlr ν ν.2 μ (Finsupp.support_mapRange (Finsupp.support_mapRange hμν))
      · rw [PBasis.combination_finset_sum, ← h0]
        conv_rhs => rw [PBasis.combination, Finsupp.sum, ← Finset.sum_coe_sort]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [PBasis.combination_mapRange_mul, ← PBasis.map_combination hp.ne_zero, hlc ν ν.2,
          hmonoj]
    have hcoef : ∀ ν : N, a ν = 0 := by
      refine Fintype.linearIndependent_iff.mp hw (fun ν => a ν) ?_
      funext μ
      have := congrArg (fun f => f (μ : B →₀ ℕ)) hΛ'
      simp only [Finsupp.finsetSum_apply, Finsupp.mapRange_apply, Finsupp.coe_zero,
        Pi.zero_apply] at this
      simpa [v, Finset.sum_apply, RingHom.algebraMap_toAlgebra] using this
    ext ν
    by_cases hν : ν ∈ N
    · exact hcoef ⟨ν, hν⟩
    · exact Finsupp.notMem_support_iff.mp hν

theorem IsPBasis.algebraMap_of_isSeparable [Fact p.Prime] [CharP k p] [Algebra k k']
    [Algebra.IsSeparable k k'] {ι : Type*} {b : ι → k} (hb : IsPBasis p b) :
    IsPBasis p (fun i => algebraMap k k' (b i)) := by
  classical
  have hp := (Fact.out : p.Prime)
  have _ : CharP k' p := charP_of_injective_algebraMap (algebraMap k k').injective p
  have _ : ExpChar k p := ExpChar.prime hp
  have hmonoalg : ∀ μ : ι →₀ ℕ, PBasis.monomial (fun i => algebraMap k k' (b i)) μ =
      algebraMap k k' (PBasis.monomial b μ) := fun μ => by
    unfold PBasis.monomial Finsupp.prod
    rw [map_prod]
    simp [map_pow]
  have hmul : ∀ (u : k') (a : (ι →₀ ℕ) →₀ k),
      PBasis.combination p (fun i => algebraMap k k' (b i))
        (Finsupp.mapRange (fun c => algebraMap k k' c * u) (by simp) a) =
        u ^ p * algebraMap k k' (PBasis.combination p b a) := by
    intro u a
    have : Finsupp.mapRange (fun c => algebraMap k k' c * u) (by simp) a =
        Finsupp.mapRange (u * ·) (mul_zero u)
          (Finsupp.mapRange (algebraMap k k') (map_zero _) a) := by
      ext μ
      simp [mul_comm]
    rw [this, PBasis.combination_mapRange_mul, PBasis.map_combination hp.ne_zero]
  constructor
  · intro a ha h0
    set W := a.support with hW
    let V := Submodule.span k (Set.range (fun μ : W => a μ))
    have _ : FiniteDimensional k V := FiniteDimensional.span_of_finite k (Set.finite_range _)
    let bs := Module.finBasis k V
    let e : Fin (Module.finrank k V) → k' := fun i => (bs i : k')
    have he : LinearIndependent k e :=
      bs.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
    have hep : LinearIndependent k (fun i => e i ^ p) := by
      simpa using he.map_pow_expChar_pow_of_isSeparable p 1
    have hmem : ∀ μ ∈ W, a μ ∈ V := fun μ hμ => Submodule.subset_span ⟨⟨μ, hμ⟩, rfl⟩
    let α : (ι →₀ ℕ) → Fin (Module.finrank k V) → k := fun μ =>
      if h : μ ∈ W then bs.repr ⟨a μ, hmem μ h⟩ else 0
    have hα : ∀ μ ∈ W, a μ = ∑ i, α μ i • e i := by
      intro μ hμ
      have := congrArg Subtype.val (bs.sum_repr ⟨a μ, hmem μ hμ⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      simp only [α, dif_pos hμ, e]
      exact this.symm
    have hαz : ∀ μ i, μ ∉ W → α μ i = 0 := fun μ i h => by simp [α, h]
    let β : Fin (Module.finrank k V) → (ι →₀ ℕ) →₀ k := fun i =>
      Finsupp.onFinset W (fun μ => α μ i) (by
        intro μ h
        by_contra h'
        exact h (hαz μ i h'))
    have hβsupp : ∀ i, (β i).support ⊆ W := fun i => Finsupp.support_onFinset_subset
    have hc : ∀ i, PBasis.combination p b (β i) = ∑ μ ∈ W, α μ i ^ p * PBasis.monomial b μ := by
      intro i
      unfold PBasis.combination
      rw [Finsupp.sum_of_support_subset _ (hβsupp i) _
        (fun μ _ => by simp [zero_pow hp.ne_zero])]
      rfl
    have key : ∑ i, (PBasis.combination p b (β i)) • (e i ^ p) = 0 := by
      rw [← h0]
      simp_rw [hc]
      calc ∑ i, (∑ μ ∈ W, α μ i ^ p * PBasis.monomial b μ) • e i ^ p
          = ∑ i, ∑ μ ∈ W, algebraMap k k' (α μ i) ^ p * e i ^ p *
              algebraMap k k' (PBasis.monomial b μ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Algebra.smul_def, map_mul, map_pow]
            ring
        _ = ∑ μ ∈ W, ∑ i, algebraMap k k' (α μ i) ^ p * e i ^ p *
              algebraMap k k' (PBasis.monomial b μ) := Finset.sum_comm
        _ = ∑ μ ∈ W, a μ ^ p * PBasis.monomial (fun i => algebraMap k k' (b i)) μ := by
            refine Finset.sum_congr rfl fun μ hμ => ?_
            rw [hα μ hμ, sum_pow_char, Finset.sum_mul, hmonoalg μ]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Algebra.smul_def, mul_pow]
        _ = PBasis.combination p (fun i => algebraMap k k' (b i)) a := by
            rw [PBasis.combination, Finsupp.sum]
    have hg := Fintype.linearIndependent_iff.mp hep _ key
    have hβ0 : ∀ i, β i = 0 := fun i =>
      hb.1 (β i) (fun μ hμ => ha μ (hβsupp i hμ)) (hg i)
    ext μ
    by_cases hμ : μ ∈ W
    · rw [hα μ hμ]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : α μ i = 0 := by
        have := congrArg (fun f => f μ) (hβ0 i)
        simpa [β] using this
      rw [this, zero_smul]
    · exact Finsupp.notMem_support_iff.mp hμ
  · intro x
    have hspan : Submodule.span k (Set.range (fun y : k' => y ^ p ^ 1)) = ⊤ :=
      Field.span_map_pow_expChar_pow_eq_top_of_isSeparable p 1 (by simp)
    have hx : x ∈ Submodule.span k (Set.range (fun y : k' => y ^ p ^ 1)) := hspan ▸ trivial
    obtain ⟨c, hcx⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx
    choose! α hαr hαc using fun y (_ : y ∈ c.support) => hb.2 (c y)
    refine ⟨∑ y ∈ c.support,
      Finsupp.mapRange (fun t => algebraMap k k' t * y) (by simp) (α y), fun μ hμ => ?_, ?_⟩
    · obtain ⟨y, hy, hμy⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hμ)
      exact hαr y hy μ (Finsupp.support_mapRange hμy)
    · rw [PBasis.combination_finset_sum, ← hcx, Finsupp.sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hmul, hαc y hy, Algebra.smul_def, pow_one]
      ring

end SeparableRemaining

end LargeCharacteristic
