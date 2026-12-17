import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.PBasis

namespace LargeCharacteristic

open Function

section Reindex

variable {R : Type*} [CommRing R] {p : ℕ} {ι ι' : Type*}

theorem PBasis.monomial_mapDomain {f : ι → ι'} (hf : Injective f) (b : ι' → R) (μ : ι →₀ ℕ) :
    PBasis.monomial b (Finsupp.mapDomain f μ) = PBasis.monomial (b ∘ f) μ := by
  unfold PBasis.monomial
  exact Finsupp.prod_mapDomain_index_inj hf

theorem PBasis.combination_mapDomain {f : ι → ι'} (hf : Injective f) (b : ι' → R)
    (a : (ι →₀ ℕ) →₀ R) :
    PBasis.combination p b (a.mapDomain (Finsupp.mapDomain f)) =
      PBasis.combination p (b ∘ f) a := by
  unfold PBasis.combination
  rw [Finsupp.sum_mapDomain_index_inj (Finsupp.mapDomain_injective hf)]
  simp only [PBasis.monomial_mapDomain hf]

theorem PBasis.eq_zero_of_comp {f : ι → ι'} (hf : Injective f) {b : ι' → R}
    (h : IsPIndependent p (b ∘ f)) (a : (ι' →₀ ℕ) →₀ R)
    (hsupp : ∀ μ ∈ a.support, ↑μ.support ⊆ Set.range f)
    (hr : ∀ μ ∈ a.support, PBasis.IsRestricted p μ) (h0 : PBasis.combination p b a = 0) :
    a = 0 := by
  have hg : Injective (Finsupp.mapDomain f : (ι →₀ ℕ) → (ι' →₀ ℕ)) :=
    Finsupp.mapDomain_injective hf
  have hsub : ↑a.support ⊆ Set.range (Finsupp.mapDomain f : (ι →₀ ℕ) → (ι' →₀ ℕ)) :=
    fun μ hμ => ⟨Finsupp.comapDomain f μ hf.injOn,
      Finsupp.mapDomain_comapDomain f hf μ (hsupp μ hμ)⟩
  set a' := Finsupp.comapDomain (Finsupp.mapDomain f) a hg.injOn with ha'
  have ha : a'.mapDomain (Finsupp.mapDomain f) = a :=
    Finsupp.mapDomain_comapDomain _ hg a hsub
  have hr' : ∀ μ ∈ a'.support, PBasis.IsRestricted p μ := by
    intro μ hμ i
    have hμ' : Finsupp.mapDomain f μ ∈ a.support := by
      rw [Finsupp.mem_support_iff] at hμ ⊢
      simpa [ha', Finsupp.comapDomain_apply] using hμ
    have := hr _ hμ' (f i)
    rwa [Finsupp.mapDomain_apply_of_injective hf] at this
  have h0' : PBasis.combination p (b ∘ f) a' = 0 := by
    rw [← PBasis.combination_mapDomain hf, ha, h0]
  rw [← ha, h a' hr' h0', Finsupp.mapDomain_zero]

theorem IsPIndependent.comp_equiv (e : ι ≃ ι') {b : ι' → R} (h : IsPIndependent p (b ∘ e)) :
    IsPIndependent p b := fun a hr h0 =>
  PBasis.eq_zero_of_comp e.injective h a (fun _ _ => by simp) hr h0

end Reindex

section Chain

variable {k : Type*} [Field k] {p : ℕ}

theorem PBasis.isPIndependent_sUnion {c : Set (Set k)} (hc : IsChain (· ⊆ ·) c)
    (hne : c.Nonempty) (h : ∀ C ∈ c, IsPIndependent p (Subtype.val : C → k)) :
    IsPIndependent p (Subtype.val : ⋃₀ c → k) := by
  classical
  intro a hr h0
  let F : Finset k := a.support.biUnion fun μ => μ.support.image Subtype.val
  have hF : ↑F ⊆ ⋃ C ∈ c, C := by
    intro y hy
    simp only [F, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image,
      Finset.mem_coe] at hy
    obtain ⟨μ, -, i, -, rfl⟩ := hy
    obtain ⟨C, hC, hiC⟩ := Set.mem_sUnion.mp i.2
    exact Set.mem_biUnion hC hiC
  obtain ⟨C, hC, hFC⟩ := hc.directedOn.exists_mem_subset_of_finset_subset_biUnion hne hF
  have hCU : C ⊆ ⋃₀ c := Set.subset_sUnion_of_mem hC
  refine PBasis.eq_zero_of_comp (Set.inclusion_injective hCU) (h C hC) a ?_ hr h0
  intro μ hμ i hi
  have hiF : i.1 ∈ F := Finset.mem_biUnion.mpr ⟨μ, hμ, Finset.mem_image_of_mem _ hi⟩
  exact ⟨⟨i.1, hFC hiF⟩, rfl⟩

end Chain

section Combinations

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] {ι : Type*} (b : ι → R)

theorem PBasis.monomial_add (μ ν : ι →₀ ℕ) :
    PBasis.monomial b (μ + ν) = PBasis.monomial b μ * PBasis.monomial b ν := by
  unfold PBasis.monomial
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

def PBasis.combinations : AddSubmonoid R where
  carrier := {x | ∃ a : (ι →₀ ℕ) →₀ R, (∀ μ ∈ a.support, PBasis.IsRestricted p μ) ∧
    PBasis.combination p b a = x}
  zero_mem' := ⟨0, by simp, by simp [PBasis.combination]⟩
  add_mem' := by
    classical
    rintro _ _ ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩
    refine ⟨a + a', fun μ hμ => ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finsupp.support_add hμ) with h | h
      exacts [ha μ h, ha' μ h]
    · unfold PBasis.combination
      rw [Finsupp.sum_add_index']
      · intro μ; rw [zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]
      · intro μ c₁ c₂; rw [add_pow_char, add_mul]

variable {p b}

theorem PBasis.pow_mul_monomial_mem (c : R) (ν : ι →₀ ℕ) :
    c ^ p * PBasis.monomial b ν ∈ PBasis.combinations p b := by
  have hp := (Fact.out : p.Prime)
  let κ : ι →₀ ℕ := ν.mapRange (· / p) (Nat.zero_div p)
  let ρ : ι →₀ ℕ := ν.mapRange (· % p) (Nat.zero_mod p)
  have hmono : PBasis.monomial b ν = PBasis.monomial b κ ^ p * PBasis.monomial b ρ := by
    unfold PBasis.monomial
    have hκ : κ.support ⊆ ν.support := Finsupp.support_mapRange
    have hρ : ρ.support ⊆ ν.support := Finsupp.support_mapRange
    rw [Finsupp.prod_of_support_subset ν subset_rfl _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset κ hκ _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset ρ hρ _ (fun _ _ => pow_zero _),
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [κ, ρ, Finsupp.mapRange_apply]
    rw [← pow_mul, ← pow_add, mul_comm, Nat.div_add_mod]
  refine ⟨Finsupp.single ρ (c * PBasis.monomial b κ), fun μ hμ => ?_, ?_⟩
  · have : μ = ρ := by
      by_contra hne
      exact (Finsupp.mem_support_iff.mp hμ) (Finsupp.single_eq_of_ne hne)
    subst this
    intro i
    simp only [ρ, Finsupp.mapRange_apply]
    exact Nat.mod_lt _ hp.pos
  · rw [PBasis.combination_single hp.ne_zero, hmono, mul_pow]
    ring

theorem PBasis.mul_mem {x y : R} (hx : x ∈ PBasis.combinations p b)
    (hy : y ∈ PBasis.combinations p b) : x * y ∈ PBasis.combinations p b := by
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨a', -, rfl⟩ := hy
  unfold PBasis.combination
  simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
  refine sum_mem fun μ _ => sum_mem fun ν _ => ?_
  have h : a ν ^ p * PBasis.monomial b ν * (a' μ ^ p * PBasis.monomial b μ) =
      (a ν * a' μ) ^ p * PBasis.monomial b (ν + μ) := by
    rw [PBasis.monomial_add, mul_pow]
    ring
  rw [h]
  exact PBasis.pow_mul_monomial_mem _ _

theorem PBasis.pow_mem (c : R) : c ^ p ∈ PBasis.combinations p b := by
  simpa [PBasis.monomial_zero] using PBasis.pow_mul_monomial_mem (b := b) c 0

theorem PBasis.mem_combinations (i : ι) : b i ∈ PBasis.combinations p b := by
  have h := PBasis.pow_mul_monomial_mem (b := b) 1 (Finsupp.single i 1)
  simpa [PBasis.monomial, Finsupp.prod_single_index] using h

end Combinations

section Subfield

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {ι : Type*}

def PBasis.combSubfield (b : ι → k) : Subfield k where
  carrier := PBasis.combinations p b
  zero_mem' := (PBasis.combinations p b).zero_mem
  add_mem' := (PBasis.combinations p b).add_mem
  one_mem' := by simpa using PBasis.pow_mem (p := p) (b := b) (1 : k)
  mul_mem' := PBasis.mul_mem
  neg_mem' := fun {x} hx => by
    have hp := (Fact.out : p.Prime)
    have h : -x = (p - 1) • x := by
      rw [nsmul_eq_mul, Nat.cast_sub hp.one_le, CharP.cast_eq_zero, Nat.cast_one, zero_sub,
        neg_one_mul]
    rw [h]
    exact AddSubmonoid.nsmul_mem _ hx _
  inv_mem' := fun x hx => by
    have hp := (Fact.out : p.Prime)
    by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact (PBasis.combinations p b).zero_mem
    have hpow : ∀ n : ℕ, x ^ n ∈ PBasis.combinations p b := by
      intro n
      induction n with
      | zero => simpa using PBasis.pow_mem (p := p) (b := b) (1 : k)
      | succ n ih => rw [pow_succ]; exact PBasis.mul_mem ih hx
    have hp1 : x ^ p = x ^ (p - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
    have h : x⁻¹ = x ^ (p - 1) * x⁻¹ ^ p := by
      rw [inv_pow, hp1, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [h]
    exact PBasis.mul_mem (hpow _) (PBasis.pow_mem _)

theorem PBasis.mem_combSubfield_iff (b : ι → k) {x : k} :
    x ∈ PBasis.combSubfield (p := p) b ↔ x ∈ PBasis.combinations p b := Iff.rfl

end Subfield

section Degree

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem PBasis.eq_zero_of_sum_pow (W : Subfield k) {x : k} (hx : x ∉ W) (hxp : x ^ p ∈ W)
    (c : Fin p → W) (h : ∑ j : Fin p, (c j : k) * x ^ (j : ℕ) = 0) : c = 0 := by
  have hp := (Fact.out : p.Prime)
  have hW : ∀ w : W, algebraMap W k w = w := fun _ => rfl
  set q : Polynomial W := ∑ j : Fin p, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) with hq
  have hq0 : Polynomial.aeval x q = 0 := by
    simpa [hq, map_sum, hW] using h
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hxp⟩ : W)) := by
    apply X_pow_sub_C_irreducible_of_prime hp
    intro y hy
    apply hx
    have h1 : (y : k) ^ p = x ^ p := by
      have := congrArg Subtype.val hy
      simpa using this
    have h2 : (y : k) = x := frobenius_inj k p (by simpa [frobenius_def] using h1)
    rw [← h2]
    exact y.2
  have hmin : Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hxp⟩ : W) = minpoly W x := by
    apply minpoly.eq_of_irreducible_of_monic hirr
    · simp [hW]
    · exact Polynomial.monic_X_pow_sub_C _ hp.ne_zero
  by_contra hc
  have hq_ne : q ≠ 0 := by
    intro hq'
    apply hc
    funext j
    have := congrArg (fun f => Polynomial.coeff f (j : ℕ)) hq'
    simpa [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using this
  have hdeg := minpoly.degree_le_of_ne_zero W x hq_ne hq0
  rw [← hmin, Polynomial.degree_X_pow_sub_C hp.pos] at hdeg
  exact absurd (lt_of_le_of_lt hdeg (Polynomial.degree_sum_fin_lt fun j => c j)) (lt_irrefl _)

end Degree

section Insert

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem PBasis.isPIndependent_sumElim {ι : Type*} {b : ι → k} (hb : IsPIndependent p b) {x : k}
    (hx : x ∉ PBasis.combSubfield (p := p) b) :
    IsPIndependent p (Sum.elim b (fun _ : PUnit => x)) := by
  classical
  have hp := (Fact.out : p.Prime)
  set b' : ι ⊕ PUnit → k := Sum.elim b (fun _ : PUnit => x) with hb'
  intro a hr h0
  let e : ℕ → (ι →₀ ℕ) → (ι ⊕ PUnit →₀ ℕ) := fun j μ =>
    μ.mapDomain Sum.inl + Finsupp.single (Sum.inr PUnit.unit) j
  have e_inl : ∀ j μ i, e j μ (Sum.inl i) = μ i := by
    intro j μ i
    simp [e, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  have e_inr : ∀ j μ (u : PUnit), e j μ (Sum.inr u) = j := by
    intro j μ u
    have h1 : Finsupp.mapDomain Sum.inl μ (Sum.inr u : ι ⊕ PUnit) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    simp [e, h1]
  have he : ∀ j, Function.Injective (e j) := by
    intro j μ ν h
    ext i
    rw [← e_inl j μ i, ← e_inl j ν i, h]
  have e_comap : ∀ ν : ι ⊕ PUnit →₀ ℕ,
      e (ν (Sum.inr PUnit.unit)) (ν.comapDomain Sum.inl Sum.inl_injective.injOn) = ν := by
    intro ν
    ext i
    rcases i with i | u
    · rw [e_inl, Finsupp.comapDomain_apply]
    · rw [e_inr]
  have hmono : ∀ j μ, PBasis.monomial b' (e j μ) = PBasis.monomial b μ * x ^ j := by
    intro j μ
    rw [PBasis.monomial_add, PBasis.monomial_mapDomain Sum.inl_injective]
    congr 1
    simp [PBasis.monomial, Finsupp.prod_single_index, hb']
  let A : Fin p → (ι →₀ ℕ) →₀ k := fun j => a.comapDomain (e j) (he j).injOn
  have hA : ∀ j μ, A j μ = a (e j μ) := fun _ _ => rfl
  have hAr : ∀ j, ∀ μ ∈ (A j).support, PBasis.IsRestricted p μ := by
    intro j μ hμ i
    have hμ' : e j μ ∈ a.support := by
      rw [Finsupp.mem_support_iff] at hμ ⊢
      rwa [hA] at hμ
    have := hr _ hμ' (Sum.inl i)
    rwa [e_inl] at this
  have hsum : PBasis.combination p b' a =
      ∑ j : Fin p, PBasis.combination p b (A j) * x ^ (j : ℕ) := by
    unfold PBasis.combination
    simp only [Finsupp.sum, Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun ν => ⟨⟨ν (Sum.inr PUnit.unit) % p, Nat.mod_lt _ hp.pos⟩,
        ν.comapDomain Sum.inl Sum.inl_injective.injOn⟩)
      (fun s => e s.1 s.2) ?_ ?_ ?_ ?_ ?_
    · intro ν hν
      have hlt : ν (Sum.inr PUnit.unit) % p = ν (Sum.inr PUnit.unit) :=
        Nat.mod_eq_of_lt (hr ν hν _)
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and,
        Finsupp.mem_support_iff]
      rw [hA]
      simp only [hlt, e_comap]
      exact Finsupp.mem_support_iff.mp hν
    · rintro ⟨j, μ⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and,
        Finsupp.mem_support_iff] at hs ⊢
      rwa [hA] at hs
    · intro ν hν
      have hlt : ν (Sum.inr PUnit.unit) % p = ν (Sum.inr PUnit.unit) :=
        Nat.mod_eq_of_lt (hr ν hν _)
      simp only [hlt, e_comap]
    · rintro ⟨j, μ⟩ _
      have h1 : e j μ (Sum.inr PUnit.unit) % p = j := by
        rw [e_inr]; exact Nat.mod_eq_of_lt j.2
      have h2 : (e j μ).comapDomain Sum.inl Sum.inl_injective.injOn = μ := by
        ext i; rw [Finsupp.comapDomain_apply, e_inl]
      exact Sigma.ext (Fin.ext h1) (heq_of_eq h2)
    · intro ν hν
      have hlt : ν (Sum.inr PUnit.unit) % p = ν (Sum.inr PUnit.unit) :=
        Nat.mod_eq_of_lt (hr ν hν _)
      simp only [hA, hlt, e_comap]
      rw [mul_assoc, ← hmono, e_comap]
  have hc : (fun j : Fin p => (⟨PBasis.combination p b (A j), ⟨A j, hAr j, rfl⟩⟩ :
      PBasis.combSubfield (p := p) b)) = 0 := by
    apply PBasis.eq_zero_of_sum_pow _ hx (PBasis.pow_mem x)
    rw [← hsum, h0]
  have hA0 : ∀ j, A j = 0 := by
    intro j
    have := congrArg Subtype.val (congrFun hc j)
    exact hb (A j) (hAr j) this
  ext ν
  by_contra hne
  have hν : ν ∈ a.support := Finsupp.mem_support_iff.mpr hne
  have hlt := hr ν hν (Sum.inr PUnit.unit)
  have := hA ⟨_, hlt⟩ (ν.comapDomain Sum.inl Sum.inl_injective.injOn)
  rw [hA0, e_comap] at this
  exact hne this.symm

theorem PBasis.isPIndependent_insert {B : Set k} (hB : IsPIndependent p (Subtype.val : B → k))
    {x : k} (hx : x ∉ PBasis.combSubfield (p := p) (Subtype.val : B → k)) :
    IsPIndependent p (Subtype.val : ↥(insert x B) → k) := by
  classical
  have hxB : x ∉ B := fun h => hx (PBasis.mem_combinations (⟨x, h⟩ : B))
  apply IsPIndependent.comp_equiv (Equiv.Set.insert hxB).symm
  have h := PBasis.isPIndependent_sumElim hB hx
  convert h using 1
  funext s
  rcases s with s | u
  · simp [Equiv.Set.insert_symm_apply_inl]
  · simp [Equiv.Set.insert_symm_apply_inr]

end Insert

section Existence

variable (k : Type*) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem PBasis.exists_isPBasis : ∃ B : Set k, IsPBasis p (Subtype.val : B → k) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨B, hB⟩ := zorn_subset {B : Set k | IsPIndependent p (Subtype.val : B → k)}
    (by
      intro c hcS hc
      by_cases hne : c.Nonempty
      · exact ⟨⋃₀ c, PBasis.isPIndependent_sUnion hc hne hcS,
          fun s hs => Set.subset_sUnion_of_mem hs⟩
      · refine ⟨∅, isPIndependent_of_isEmpty hp.ne_zero _, fun s hs => ?_⟩
        exact absurd ⟨s, hs⟩ hne)
  refine ⟨B, hB.1, fun y => ?_⟩
  by_contra hy
  have hy' : y ∉ PBasis.combSubfield (p := p) (Subtype.val : B → k) := hy
  have hins := PBasis.isPIndependent_insert hB.1 hy'
  have hsub : insert y B ⊆ B := hB.2 hins (Set.subset_insert y B)
  exact hy' (PBasis.mem_combinations (⟨y, hsub (Set.mem_insert y B)⟩ : B))

end Existence

end LargeCharacteristic
