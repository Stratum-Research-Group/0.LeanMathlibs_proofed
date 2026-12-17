import LargeCharacteristic.PBasisExistence

namespace LargeCharacteristic

section Family

variable {K : Type*} [Field K] {p : ℕ} {ι : Type*} (f : ι → K)

theorem PBasis.isPIndependent_sUnion_restrict {c : Set (Set ι)} (hc : IsChain (· ⊆ ·) c)
    (hne : c.Nonempty) (h : ∀ C ∈ c, IsPIndependent p fun i : C => f i) :
    IsPIndependent p fun i : ⋃₀ c => f i := by
  classical
  intro a hr h0
  let F : Finset ι := a.support.biUnion fun μ => μ.support.image Subtype.val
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

variable [Fact p.Prime] [CharP K p] {f}

theorem PBasis.isPIndependent_insert_restrict {B : Set ι} (hB : IsPIndependent p fun i : B => f i)
    {i : ι} (hi : f i ∉ PBasis.combSubfield (p := p) fun j : B => f j) :
    IsPIndependent p fun j : ↥(insert i B) => f j := by
  classical
  have hiB : i ∉ B := fun h => hi (PBasis.mem_combinations (⟨i, h⟩ : B))
  apply IsPIndependent.comp_equiv (Equiv.Set.insert hiB).symm
  have h := PBasis.isPIndependent_sumElim hB hi
  convert h using 1
  funext s
  rcases s with s | u
  · simp [Equiv.Set.insert_symm_apply_inl]
  · simp [Equiv.Set.insert_symm_apply_inr]

theorem PBasis.isPGenerating_restrict (hf : IsPGenerating p f) (B : Set ι)
    (h : ∀ i, f i ∈ PBasis.combSubfield (p := p) fun j : B => f j) :
    IsPGenerating p fun j : B => f j := by
  intro y
  obtain ⟨a, -, rfl⟩ := hf y
  change PBasis.combination p f a ∈ PBasis.combSubfield (p := p) fun j : B => f j
  unfold PBasis.combination PBasis.monomial
  refine sum_mem fun μ _ => MulMemClass.mul_mem (PBasis.pow_mem _)
    (_root_.prod_mem fun i _ => _root_.pow_mem (h i) _)

theorem PBasis.exists_isPBasis_restrict (hf : IsPGenerating p f) :
    ∃ B : Set ι, IsPBasis p fun j : B => f j := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨B, hB⟩ := zorn_subset {B : Set ι | IsPIndependent p fun j : B => f j}
    (by
      intro c hcS hc
      by_cases hne : c.Nonempty
      · exact ⟨⋃₀ c, PBasis.isPIndependent_sUnion_restrict f hc hne hcS,
          fun s hs => Set.subset_sUnion_of_mem hs⟩
      · refine ⟨∅, isPIndependent_of_isEmpty hp.ne_zero _, fun s hs => ?_⟩
        exact absurd ⟨s, hs⟩ hne)
  refine ⟨B, hB.1, PBasis.isPGenerating_restrict hf B fun i => ?_⟩
  by_contra hi
  have hins := PBasis.isPIndependent_insert_restrict hB.1 hi
  have hsub : insert i B ⊆ B := hB.2 hins (Set.subset_insert i B)
  exact hi (PBasis.mem_combinations (⟨i, hsub (Set.mem_insert i B)⟩ : B))

end Family

section Residue

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] {ι : Type*} {b : ι → R}

omit [Fact p.Prime] [CharP R p] in
theorem PBasis.map_monomial {S : Type*} [CommRing S] (φ : R →+* S) (c : ι → R) (μ : ι →₀ ℕ) :
    φ (PBasis.monomial c μ) = PBasis.monomial (φ ∘ c) μ := by
  simp only [PBasis.monomial, Finsupp.prod, map_prod, map_pow, Function.comp]

theorem PBasis.charP_residueField (x : Ideal R) [x.IsPrime] : CharP x.ResidueField p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (algebraMap R _),
    CharP.cast_eq_zero, map_zero]

theorem PBasis.isPGenerating_residueField (hb : IsPGenerating p b) (x : Ideal R) [x.IsPrime] :
    IsPGenerating p fun i => algebraMap R x.ResidueField (b i) := by
  have := PBasis.charP_residueField (p := p) x
  set W := PBasis.combSubfield (p := p) fun i => algebraMap R x.ResidueField (b i)
  have hR : ∀ r : R, algebraMap R x.ResidueField r ∈ W := by
    intro r
    obtain ⟨a, -, rfl⟩ := hb r
    change _ ∈ PBasis.combinations p _
    unfold PBasis.combination
    rw [Finsupp.sum, map_sum]
    refine sum_mem fun μ _ => ?_
    rw [map_mul, map_pow, PBasis.map_monomial]
    exact PBasis.pow_mul_monomial_mem _ _
  intro z
  obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (R ⧸ x) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  have ha : algebraMap (R ⧸ x) x.ResidueField (Ideal.Quotient.mk x a) = algebraMap R _ a := rfl
  have hs : algebraMap (R ⧸ x) x.ResidueField (Ideal.Quotient.mk x s) = algebraMap R _ s := rfl
  change _ ∈ W
  rw [ha, hs, div_eq_mul_inv]
  exact MulMemClass.mul_mem (hR a) (InvMemClass.inv_mem (hR s))

theorem PBasis.exists_residueField_isPBasis (hb : IsPBasis p b) (x : Ideal R) [x.IsPrime] :
    ∃ B₀ : Set ι, IsPBasis p fun i : B₀ => algebraMap R x.ResidueField (b i) := by
  have := PBasis.charP_residueField (p := p) x
  exact PBasis.exists_isPBasis_restrict (PBasis.isPGenerating_residueField hb.isPGenerating x)

end Residue

end LargeCharacteristic
