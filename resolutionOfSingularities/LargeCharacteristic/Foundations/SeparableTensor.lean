import LargeCharacteristic.Foundations.PBasisFacts

namespace LargeCharacteristic

open scoped TensorProduct

variable {p : ℕ}

section SeparableTensorHelpers

variable {R : Type*} [CommRing R] {ι : Type*}

private theorem separableTensor_combination_sum_single [Fact p.Prime] [CharP R p] (b : ι → R)
    {κ : Type*} (s : Finset κ) (e : κ → (ι →₀ ℕ)) (y : κ → R) :
    PBasis.combination p b (∑ t ∈ s, Finsupp.single (e t) (y t)) =
      ∑ t ∈ s, y t ^ p * PBasis.monomial b (e t) := by
  have hp := (Fact.out : p.Prime)
  unfold PBasis.combination
  rw [← Finsupp.sum_finsetSum_index (fun μ => by rw [zero_pow hp.ne_zero, zero_mul])
    (fun μ c₁ c₂ => by rw [add_pow_char, add_mul])]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finsupp.sum_single_index (by rw [zero_pow hp.ne_zero, zero_mul])]

private theorem separableTensor_eq_zero_of_sum [Fact p.Prime] [CharP R p] {b : ι → R}
    (hb : IsPIndependent p b) {κ : Type*} (s : Finset κ) (e : κ → (ι →₀ ℕ))
    (he : Set.InjOn e s) (hr : ∀ t ∈ s, PBasis.IsRestricted p (e t)) (y : κ → R)
    (h : ∑ t ∈ s, y t ^ p * PBasis.monomial b (e t) = 0) : ∀ t ∈ s, y t = 0 := by
  classical
  have hsupp : ∀ μ ∈ (∑ t ∈ s, Finsupp.single (e t) (y t)).support,
      PBasis.IsRestricted p μ := by
    intro μ hμ
    obtain ⟨t, ht, hμt⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hμ)
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hμt)]
    exact hr t ht
  have h0 := hb _ hsupp (by rw [separableTensor_combination_sum_single, h])
  intro t ht
  have h1 := congrArg (fun a => a (e t)) h0
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.coe_zero,
    Pi.zero_apply] at h1
  rwa [Finset.sum_eq_single t (fun t' ht' hne => if_neg (fun heq => hne (he ht' ht heq)))
    (fun hn => absurd ht hn), if_pos rfl] at h1

private theorem separableTensor_monomial_map {S : Type*} [CommRing S] (φ : R →+* S)
    (b : ι → R) (μ : ι →₀ ℕ) :
    PBasis.monomial (fun i => φ (b i)) μ = φ (PBasis.monomial b μ) := by
  unfold PBasis.monomial
  rw [map_finsuppProd]
  simp only [map_pow]

private theorem separableTensor_monomial_sumElim {α β : Type*} (f : α ⊕ β → R) (μ : α →₀ ℕ)
    (ν : β →₀ ℕ) : PBasis.monomial f (μ.sumElim ν) =
      PBasis.monomial (fun i => f (Sum.inl i)) μ * PBasis.monomial (fun i => f (Sum.inr i)) ν := by
  unfold PBasis.monomial
  rw [Finsupp.prod_sumElim]
  rfl

private theorem separableTensor_isRestricted_sumElim {α β : Type*} {μ : α →₀ ℕ}
    {ν : β →₀ ℕ} :
    PBasis.IsRestricted p (μ.sumElim ν) ↔ PBasis.IsRestricted p μ ∧ PBasis.IsRestricted p ν := by
  constructor
  · intro h
    exact ⟨fun i => h (Sum.inl i), fun i => h (Sum.inr i)⟩
  · rintro ⟨h₁, h₂⟩ (i | i)
    · exact h₁ i
    · exact h₂ i

private theorem separableTensor_combination_mapDomain {ι' : Type*} {f : ι' → ι}
    (hf : Function.Injective f) (b : ι → R) (a : (ι' →₀ ℕ) →₀ R) :
    PBasis.combination p b (Finsupp.mapDomain (Finsupp.mapDomain f) a) =
      PBasis.combination p (b ∘ f) a := by
  unfold PBasis.combination
  rw [Finsupp.sum_mapDomain_index_inj (Finsupp.mapDomain_injective hf)]
  refine Finsupp.sum_congr fun μ _ => ?_
  unfold PBasis.monomial
  rw [Finsupp.prod_mapDomain_index_inj hf]
  rfl

private theorem separableTensor_isRestricted_mapDomain (hp : 0 < p) {ι' : Type*} {f : ι' → ι}
    (hf : Function.Injective f) {μ : ι' →₀ ℕ} (hμ : PBasis.IsRestricted p μ) :
    PBasis.IsRestricted p (Finsupp.mapDomain f μ) := by
  intro i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hi
    rw [Finsupp.mapDomain_apply_of_injective hf]
    exact hμ j
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hi]
    exact hp

private theorem separableTensor_isPIndependent_comp (hp : 0 < p) {ι' : Type*} {b : ι → R}
    (hb : IsPIndependent p b) {f : ι' → ι} (hf : Function.Injective f) :
    IsPIndependent p (b ∘ f) := by
  classical
  intro a ha h0
  have hsupp : ∀ μ ∈ (Finsupp.mapDomain (Finsupp.mapDomain f) a).support,
      PBasis.IsRestricted p μ := by
    intro μ hμ
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ)
    exact separableTensor_isRestricted_mapDomain hp hf (ha ν hν)
  have key := hb _ hsupp (by rw [separableTensor_combination_mapDomain hf, h0])
  exact Finsupp.mapDomain_injective (Finsupp.mapDomain_injective hf)
    (by rw [key, Finsupp.mapDomain_zero])

private theorem separableTensor_isPGenerating_comp_equiv (hp : p ≠ 0) {ι' : Type*} {b : ι → R}
    (hb : IsPGenerating p b) (e : ι' ≃ ι) : IsPGenerating p (b ∘ e) := by
  classical
  intro x
  obtain ⟨a, ha, rfl⟩ := hb x
  refine ⟨Finsupp.mapDomain (Finsupp.mapDomain e.symm) a, fun μ hμ => ?_, ?_⟩
  · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ)
    exact separableTensor_isRestricted_mapDomain (Nat.pos_of_ne_zero hp) e.symm.injective
      (ha ν hν)
  · rw [← separableTensor_combination_mapDomain e.injective, ← Finsupp.mapDomain_comp]
    have : (Finsupp.mapDomain e ∘ Finsupp.mapDomain e.symm : (ι →₀ ℕ) → (ι →₀ ℕ)) = id := by
      funext μ
      simp [← Finsupp.mapDomain_comp]
    rw [this, Finsupp.mapDomain_id]

private theorem separableTensor_isPBasis_comp_equiv [Fact p.Prime] {ι' : Type*} {b : ι → R}
    (hb : IsPBasis p b) (e : ι' ≃ ι) : IsPBasis p (b ∘ e) :=
  ⟨separableTensor_isPIndependent_comp (Fact.out : p.Prime).pos hb.1 e.injective,
    separableTensor_isPGenerating_comp_equiv (Fact.out : p.Prime).ne_zero hb.2 e⟩

private theorem separableTensor_monomial_split {α β : Type*} (f : α ⊕ β → R)
    (ρ : α ⊕ β →₀ ℕ) : PBasis.monomial f ρ =
      PBasis.monomial (fun i => f (Sum.inl i)) (ρ.comapDomain Sum.inl Sum.inl_injective.injOn) *
        PBasis.monomial (fun i => f (Sum.inr i)) (ρ.comapDomain Sum.inr Sum.inr_injective.injOn) := by
  conv_lhs => rw [← Finsupp.comapDomain_sumElim_comapDomain ρ]
  exact separableTensor_monomial_sumElim f _ _

private theorem separableTensor_isRestricted_split {α β : Type*} {ρ : α ⊕ β →₀ ℕ}
    (h : PBasis.IsRestricted p ρ) :
    PBasis.IsRestricted p (ρ.comapDomain Sum.inl Sum.inl_injective.injOn) ∧
      PBasis.IsRestricted p (ρ.comapDomain Sum.inr Sum.inr_injective.injOn) :=
  ⟨fun i => by simpa using h (Sum.inl i), fun i => by simpa using h (Sum.inr i)⟩

private theorem separableTensor_combination_add [Fact p.Prime] [CharP R p] (b : ι → R)
    (a a' : (ι →₀ ℕ) →₀ R) :
    PBasis.combination p b (a + a') = PBasis.combination p b a + PBasis.combination p b a' := by
  have hp := (Fact.out : p.Prime)
  unfold PBasis.combination
  exact Finsupp.sum_add_index' (fun μ => by rw [zero_pow hp.ne_zero, zero_mul])
    (fun μ c₁ c₂ => by rw [add_pow_char, add_mul])

private theorem separableTensor_isComb_add [Fact p.Prime] [CharP R p] (b : ι → R) {x y : R}
    (hx : ∃ a : (ι →₀ ℕ) →₀ R, (∀ μ ∈ a.support, PBasis.IsRestricted p μ) ∧
      PBasis.combination p b a = x)
    (hy : ∃ a : (ι →₀ ℕ) →₀ R, (∀ μ ∈ a.support, PBasis.IsRestricted p μ) ∧
      PBasis.combination p b a = y) :
    ∃ a : (ι →₀ ℕ) →₀ R, (∀ μ ∈ a.support, PBasis.IsRestricted p μ) ∧
      PBasis.combination p b a = x + y := by
  classical
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨a', ha', rfl⟩ := hy
  refine ⟨a + a', fun μ hμ => ?_, separableTensor_combination_add b a a'⟩
  rcases Finset.mem_union.mp (Finsupp.support_add hμ) with h | h
  exacts [ha μ h, ha' μ h]

private theorem separableTensor_isComb_single [Fact p.Prime] (b : ι → R) {μ : ι →₀ ℕ}
    (hμ : PBasis.IsRestricted p μ) (c : R) :
    ∃ a : (ι →₀ ℕ) →₀ R, (∀ μ ∈ a.support, PBasis.IsRestricted p μ) ∧
      PBasis.combination p b a = c ^ p * PBasis.monomial b μ := by
  classical
  refine ⟨Finsupp.single μ c, fun ν hν => ?_,
    PBasis.combination_single (Fact.out : p.Prime).ne_zero b μ c⟩
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hν)]
  exact hμ

private theorem separableTensor_isComb_sum [Fact p.Prime] [CharP R p] (b : ι → R) {κ : Type*}
    (s : Finset κ) (f : κ → R)
    (hf : ∀ t ∈ s, ∃ a : (ι →₀ ℕ) →₀ R, (∀ μ ∈ a.support, PBasis.IsRestricted p μ) ∧
      PBasis.combination p b a = f t) :
    ∃ a : (ι →₀ ℕ) →₀ R, (∀ μ ∈ a.support, PBasis.IsRestricted p μ) ∧
      PBasis.combination p b a = ∑ t ∈ s, f t := by
  classical
  refine Finset.sum_induction f (fun x => ∃ a : (ι →₀ ℕ) →₀ R,
    (∀ μ ∈ a.support, PBasis.IsRestricted p μ) ∧ PBasis.combination p b a = x) (fun x y hx hy => separableTensor_isComb_add b hx hy) ?_ hf
  exact ⟨0, fun μ hμ => by simp at hμ, by simp [PBasis.combination]⟩

private theorem separableTensor_map_combination (hp : p ≠ 0) {S : Type*} [CommRing S]
    (φ : R →+* S) (b : ι → R) (a : (ι →₀ ℕ) →₀ R) :
    φ (PBasis.combination p b a) =
      PBasis.combination p (fun i => φ (b i)) (Finsupp.mapRange φ (map_zero φ) a) := by
  unfold PBasis.combination
  rw [Finsupp.sum_mapRange_index (fun μ => by rw [zero_pow hp, zero_mul]), map_finsuppSum]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [map_mul, map_pow, separableTensor_monomial_map]

private theorem separableTensor_isPIndependent_ringEquiv (hp : p ≠ 0) {S : Type*} [CommRing S]
    {b : ι → R} (hb : IsPIndependent p b) (e : R ≃+* S) :
    IsPIndependent p (fun i => e (b i)) := by
  classical
  intro a ha h0
  have h2 : Finsupp.mapRange (e : R →+* S) (map_zero _)
      (Finsupp.mapRange (e.symm : S →+* R) (map_zero _) a) = a := by
    ext μ
    simp
  have h1 := hb (Finsupp.mapRange (e.symm : S →+* R) (map_zero _) a)
    (fun μ hμ => ha μ (Finsupp.support_mapRange hμ)) (by
      apply e.injective
      have h3 := separableTensor_map_combination hp (e : R →+* S) b
        (Finsupp.mapRange (e.symm : S →+* R) (map_zero _) a)
      rw [h2] at h3
      simpa using h3.trans h0)
  rw [← h2, h1]
  simp

end SeparableTensorHelpers

section SeparableTensorFamilies

universe v

variable {k : Type*} {K : Type v} [Field k] [Field K] [Algebra k K]

private theorem separableTensor_exists_family [Fact p.Prime] [CharP k p] [CharP K p]
    (hsep : IsPSeparable p (algebraMap k K)) {B : Set k}
    (hB : IsPBasis p (Subtype.val : B → k)) :
    ∃ S : Set K,
      IsPBasis p (Sum.elim (fun i : B => algebraMap k K i)
        (Subtype.val : ↥(S \ algebraMap k K '' B) → K)) ∧
      ∀ (L : Type v) [Field L] [CharP L p] (φ : K →+* L),
        IsPIndependent p (fun i => φ (Sum.elim (fun i : B => algebraMap k K i)
          (Subtype.val : ↥(S \ algebraMap k K '' B) → K) i)) → IsPSeparable p φ := by
  classical
  have hp := (Fact.out : p.Prime)
  let e₀ : B ≃ (algebraMap k K '' B) :=
    Equiv.Set.image (algebraMap k K) B (algebraMap k K).injective
  have he₀ : ∀ x : B, ((e₀ x : algebraMap k K '' B) : K) = algebraMap k K x := fun x => rfl
  have hs : IsPIndependent p (Subtype.val : (algebraMap k K '' B) → K) := by
    have h1 := separableTensor_isPIndependent_comp hp.pos (hsep B hB.1) e₀.symm.injective
    convert h1 using 1
    funext y
    simp only [Function.comp_apply]
    rw [← he₀, Equiv.apply_symm_apply]
  obtain ⟨S, hsS, hS⟩ := PBasis.exists_isPBasis_superset hs
  have hdisj : Disjoint (algebraMap k K '' B) (S \ algebraMap k K '' B) :=
    Set.disjoint_sdiff_right
  let E : B ⊕ ↥(S \ algebraMap k K '' B) ≃ S :=
    ((Equiv.sumCongr e₀ (Equiv.refl _)).trans (Equiv.Set.union hdisj).symm).trans
      (Set.equivOfEq (Set.union_sdiff_cancel hsS))
  have hE : (Subtype.val : S → K) ∘ E =
      Sum.elim (fun i : B => algebraMap k K i) (Subtype.val : ↥(S \ algebraMap k K '' B) → K) := by
    funext i
    rcases i with i | i
    · rfl
    · rfl
  refine ⟨S, ?_, ?_⟩
  · rw [← hE]
    exact separableTensor_isPBasis_comp_equiv hS E
  · intro L _ _ φ hφ
    refine (isPSeparable_iff_exists_isPBasis (p := p) φ).mpr ⟨S, hS, ?_⟩
    have h1 := separableTensor_isPIndependent_comp hp.pos hφ E.symm.injective
    convert h1 using 1
    funext y
    simp only [Function.comp_apply]
    rw [← congrFun hE (E.symm y)]
    simp

end SeparableTensorFamilies

section SeparableTensorBasis

variable {k Ω₂ : Type*} [Field k] [Field Ω₂] [Algebra k Ω₂]

private theorem separableTensor_linearIndependent [Fact p.Prime] [CharP k p] [CharP Ω₂ p]
    {ι ι₂ κ : Type*} {b : ι → k} {b₂ : ι₂ → Ω₂} (hb : IsPGenerating p b)
    (h₂ : IsPIndependent p (Sum.elim (fun i => algebraMap k Ω₂ (b i)) b₂))
    (g : Module.Basis κ k Ω₂) :
    LinearIndependent k (fun x : κ × {ν : ι₂ →₀ ℕ // PBasis.IsRestricted p ν} =>
      g x.1 ^ p * PBasis.monomial b₂ x.2.1) := by
  classical
  have hp := (Fact.out : p.Prime)
  rw [linearIndependent_iff']
  intro F w hw
  choose d hd hdw using fun x => hb (w x)
  let Λ := F.biUnion (fun x => (d x).support)
  let N := F.image (fun x => x.2)
  let y : (ι →₀ ℕ) × {ν : ι₂ →₀ ℕ // PBasis.IsRestricted p ν} → Ω₂ := fun q =>
    ∑ x ∈ F with x.2 = q.2, algebraMap k Ω₂ (d x q.1) * g x.1
  have e1 : ∀ x ∈ F, w x • (g x.1 ^ p * PBasis.monomial b₂ x.2.1) =
      ∑ l ∈ Λ, (algebraMap k Ω₂ (d x l) * g x.1) ^ p *
        (algebraMap k Ω₂ (PBasis.monomial b l) * PBasis.monomial b₂ x.2.1) := by
    intro x hx
    rw [← hdw x, Algebra.smul_def]
    unfold PBasis.combination
    rw [Finsupp.sum_of_support_subset (d x)
      (Finset.subset_biUnion_of_mem (fun x => (d x).support) hx) _
      (fun l _ => by rw [zero_pow hp.ne_zero, zero_mul]), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_pow, mul_pow]
    ring
  have e2 : ∀ l ∈ Λ, ∑ ν ∈ N, y (l, ν) ^ p *
      PBasis.monomial (Sum.elim (fun i => algebraMap k Ω₂ (b i)) b₂) (l.sumElim ν.1) =
      ∑ x ∈ F, (algebraMap k Ω₂ (d x l) * g x.1) ^ p *
        (algebraMap k Ω₂ (PBasis.monomial b l) * PBasis.monomial b₂ x.2.1) := by
    intro l _
    rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := N)
      (g := fun x : κ × {ν : ι₂ →₀ ℕ // PBasis.IsRestricted p ν} => x.2)
      (fun x hx => Finset.mem_image_of_mem (fun x : κ × {ν : ι₂ →₀ ℕ // PBasis.IsRestricted p ν} => x.2) hx)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [y]
    rw [sum_pow_char, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2, separableTensor_monomial_sumElim]
    rw [← separableTensor_monomial_map]
    rfl
  have key : ∑ q ∈ Λ ×ˢ N, y q ^ p *
      PBasis.monomial (Sum.elim (fun i => algebraMap k Ω₂ (b i)) b₂) (q.1.sumElim q.2.1) = 0 := by
    rw [Finset.sum_product, Finset.sum_congr rfl e2, Finset.sum_comm, ← hw]
    exact (Finset.sum_congr rfl e1).symm
  have hinj : Set.InjOn (fun q : (ι →₀ ℕ) × {ν : ι₂ →₀ ℕ // PBasis.IsRestricted p ν} =>
      q.1.sumElim q.2.1) (Λ ×ˢ N : Finset _) := by
    rintro ⟨l, ν⟩ _ ⟨l', ν'⟩ _ h
    have h1 := congrArg (fun ρ => Finsupp.comapDomain Sum.inl ρ Sum.inl_injective.injOn) h
    have h2 := congrArg (fun ρ => Finsupp.comapDomain Sum.inr ρ Sum.inr_injective.injOn) h
    simp only [Finsupp.comapDomain_inl_sumElim, Finsupp.comapDomain_inr_sumElim] at h1 h2
    rw [h1, Subtype.ext h2]
  have hres : ∀ q ∈ Λ ×ˢ N, PBasis.IsRestricted p (q.1.sumElim q.2.1) := by
    rintro ⟨l, ν⟩ hq
    obtain ⟨hl, -⟩ := Finset.mem_product.mp hq
    obtain ⟨x, -, hlx⟩ := Finset.mem_biUnion.mp hl
    exact separableTensor_isRestricted_sumElim.mpr ⟨hd x l hlx, ν.2⟩
  have hy := separableTensor_eq_zero_of_sum h₂ (Λ ×ˢ N) _ hinj hres y key
  intro x hx
  have hdx : d x = 0 := by
    ext l
    by_cases hl : l ∈ (d x).support
    · have hq : (l, x.2) ∈ Λ ×ˢ N := Finset.mem_product.mpr
        ⟨Finset.mem_biUnion.mpr ⟨x, hx, hl⟩, Finset.mem_image_of_mem _ hx⟩
      have h0 := congrArg (fun v => g.repr v x.1) (hy _ hq)
      simp only [y, map_sum, ← Algebra.smul_def, map_smul, Module.Basis.repr_self,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
        map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
      rw [Finset.sum_eq_single x] at h0
      · simpa using h0
      · intro x' hx' hne
        have h2 := (Finset.mem_filter.mp hx').2
        rw [if_neg (fun h1 => hne (Prod.ext h1 h2)), mul_zero]
      · intro hn
        exact absurd (Finset.mem_filter.mpr ⟨hx, rfl⟩ : x ∈ F.filter (fun x' => x'.2 = x.2)) hn
    · simpa using hl
  rw [← hdw x, hdx]
  simp [PBasis.combination]

private theorem separableTensor_span [Fact p.Prime] [CharP k p] [CharP Ω₂ p]
    {ι ι₂ κ : Type*} {b : ι → k} {b₂ : ι₂ → Ω₂}
    (h₂ : IsPGenerating p (Sum.elim (fun i => algebraMap k Ω₂ (b i)) b₂))
    (g : Module.Basis κ k Ω₂) :
    ⊤ ≤ Submodule.span k (Set.range (fun x : κ × {ν : ι₂ →₀ ℕ // PBasis.IsRestricted p ν} =>
      g x.1 ^ p * PBasis.monomial b₂ x.2.1)) := by
  classical
  rintro z -
  obtain ⟨a, ha, rfl⟩ := h₂ z
  unfold PBasis.combination
  rw [Finsupp.sum]
  refine Submodule.sum_mem _ fun ρ hρ => ?_
  have hr := separableTensor_isRestricted_split (ha ρ hρ)
  rw [separableTensor_monomial_split]
  change a ρ ^ p * (PBasis.monomial (fun i => algebraMap k Ω₂ (b i)) _ * PBasis.monomial b₂ _) ∈ _
  rw [separableTensor_monomial_map, ← g.linearCombination_repr (a ρ), Finsupp.linearCombination_apply,
    Finsupp.sum, sum_pow_char, Finset.sum_mul]
  refine Submodule.sum_mem _ fun s _ => ?_
  have : (g.repr (a ρ) s • g s) ^ p *
      (algebraMap k Ω₂ (PBasis.monomial b (ρ.comapDomain Sum.inl Sum.inl_injective.injOn)) *
        PBasis.monomial b₂ (ρ.comapDomain Sum.inr Sum.inr_injective.injOn)) =
      (g.repr (a ρ) s ^ p * PBasis.monomial b (ρ.comapDomain Sum.inl Sum.inl_injective.injOn)) •
        (g s ^ p * PBasis.monomial b₂ (ρ.comapDomain Sum.inr Sum.inr_injective.injOn)) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, mul_pow]
    ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(s, ⟨_, hr.2⟩), rfl⟩)

end SeparableTensorBasis

section Tensor

universe u

variable {k Ω₁ Ω₂ : Type u} [Field k] [Field Ω₁] [Field Ω₂] [Algebra k Ω₁] [Algebra k Ω₂]

private theorem separableTensor_charP [Fact p.Prime] [CharP k p] : CharP (Ω₁ ⊗[k] Ω₂) p := by
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k Ω₁ Ω₂
    (algebraMap k Ω₁).injective (algebraMap k Ω₂).injective
  exact charP_of_injective_algebraMap (algebraMap k (Ω₁ ⊗[k] Ω₂)).injective p

theorem separable_tensor_isPBasis [Fact p.Prime] [CharP k p] [CharP Ω₁ p] [CharP Ω₂ p]
    {ι ι₁ ι₂ : Type*} {b : ι → k} {b₁ : ι₁ → Ω₁} {b₂ : ι₂ → Ω₂} (hb : IsPBasis p b)
    (h₁ : IsPBasis p (Sum.elim (fun i => algebraMap k Ω₁ (b i)) b₁))
    (h₂ : IsPBasis p (Sum.elim (fun i => algebraMap k Ω₂ (b i)) b₂)) :
    IsPBasis p (Sum.elim (Sum.elim (fun i => algebraMap k (Ω₁ ⊗[k] Ω₂) (b i))
      (fun i => b₁ i ⊗ₜ[k] (1 : Ω₂))) (fun i => (1 : Ω₁) ⊗ₜ[k] b₂ i)) := by
  classical
  have hp := (Fact.out : p.Prime)
  have : CharP (Ω₁ ⊗[k] Ω₂) p := separableTensor_charP
  set f₁ : ι ⊕ ι₁ → Ω₁ := Sum.elim (fun i => algebraMap k Ω₁ (b i)) b₁ with hf₁
  set c : (ι ⊕ ι₁) ⊕ ι₂ → Ω₁ ⊗[k] Ω₂ := Sum.elim (Sum.elim
    (fun i => algebraMap k (Ω₁ ⊗[k] Ω₂) (b i)) (fun i => b₁ i ⊗ₜ[k] (1 : Ω₂)))
    (fun i => (1 : Ω₁) ⊗ₜ[k] b₂ i) with hc
  have hcl : (fun i => c (Sum.inl i)) =
      fun i => Algebra.TensorProduct.includeLeftRingHom (f₁ i) := by
    funext i
    rcases i with i | i
    · simp [c, f₁, Algebra.TensorProduct.algebraMap_apply]
    · simp [c, f₁]
  have hcr : (fun i => c (Sum.inr i)) =
      fun i => (Algebra.TensorProduct.includeRight : Ω₂ →ₐ[k] Ω₁ ⊗[k] Ω₂).toRingHom (b₂ i) := by
    funext i
    simp [c]
  have hmono : ∀ ρ : (ι ⊕ ι₁) ⊕ ι₂ →₀ ℕ, PBasis.monomial c ρ =
      PBasis.monomial f₁ (ρ.comapDomain Sum.inl Sum.inl_injective.injOn) ⊗ₜ[k]
        PBasis.monomial b₂ (ρ.comapDomain Sum.inr Sum.inr_injective.injOn) := by
    intro ρ
    rw [separableTensor_monomial_split, hcl, hcr, separableTensor_monomial_map,
      separableTensor_monomial_map]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  let g := Module.Basis.ofVectorSpace k Ω₂
  let G := Module.Basis.mk (separableTensor_linearIndependent hb.2 h₂.1 g)
    (separableTensor_span h₂.2 g)
  have hG : ∀ x, G x = g x.1 ^ p * PBasis.monomial b₂ x.2.1 := fun x =>
    Module.Basis.mk_apply _ _ _
  let β' := Algebra.TensorProduct.basis Ω₁ G
  have hβ' : ∀ x, β' x = 1 ⊗ₜ G x := Algebra.TensorProduct.basis_apply G
  have hgen : IsPGenerating p c := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, fun μ hμ => by simp at hμ, by simp [PBasis.combination]⟩
    | add t t' ht ht' => exact separableTensor_isComb_add c ht ht'
    | tmul x y =>
      rw [← G.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum,
        TensorProduct.tmul_sum]
      refine separableTensor_isComb_sum c _ _ fun z _ => ?_
      rw [← TensorProduct.smul_tmul]
      obtain ⟨u, hu, hux⟩ := h₁.2 (G.repr y z • x)
      rw [← hux]
      unfold PBasis.combination
      rw [Finsupp.sum, TensorProduct.sum_tmul]
      refine separableTensor_isComb_sum c _ _ fun μ hμ => ?_
      refine (separableTensor_isComb_single c
        (separableTensor_isRestricted_sumElim.mpr ⟨hu μ hμ, z.2.2⟩)
        (u μ ⊗ₜ[k] g z.1)).imp fun a ha => ⟨ha.1, ha.2.trans ?_⟩
      rw [hmono, Finsupp.comapDomain_inl_sumElim, Finsupp.comapDomain_inr_sumElim,
        Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, hG]
  have hind : IsPIndependent p c := by
    intro a ha h0
    let β := Algebra.TensorProduct.basis Ω₁ g
    let A := a.support
    let S := A.biUnion (fun ρ => (β.repr (a ρ)).support)
    let rr : (ι₂ →₀ ℕ) → {ν : ι₂ →₀ ℕ // PBasis.IsRestricted p ν} := fun ν =>
      if h : PBasis.IsRestricted p ν then ⟨ν, h⟩ else ⟨0, PBasis.isRestricted_zero hp.pos⟩
    have hrr : ∀ ν (h : PBasis.IsRestricted p ν), rr ν = ⟨ν, h⟩ := fun ν h => dif_pos h
    have hexp : ∀ ρ ∈ A, a ρ = ∑ s ∈ S, β.repr (a ρ) s ⊗ₜ[k] g s := by
      intro ρ hρ
      conv_lhs => rw [← β.linearCombination_repr (a ρ), Finsupp.linearCombination_apply]
      rw [Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun ρ => (β.repr (a ρ)).support) hρ)
        (fun s c => c • β s) (fun s _ => zero_smul _ _)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hsum : PBasis.combination p c a = ∑ ρ ∈ A, ∑ s ∈ S,
        (β.repr (a ρ) s ^ p * PBasis.monomial f₁ (ρ.comapDomain Sum.inl Sum.inl_injective.injOn)) •
          β' (s, rr (ρ.comapDomain Sum.inr Sum.inr_injective.injOn)) := by
      unfold PBasis.combination
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hr := separableTensor_isRestricted_split (ha ρ hρ)
      conv_lhs => rw [hexp ρ hρ]
      rw [sum_pow_char, Finset.sum_mul, hmono]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hβ', hrr _ hr.2, hG, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hzero : ∀ ρ₀ ∈ A, ∀ s₀ ∈ S, β.repr (a ρ₀) s₀ = 0 := by
      intro ρ₀ hρ₀ s₀ hs₀
      set ν₀ := rr (ρ₀.comapDomain Sum.inr Sum.inr_injective.injOn) with hν₀
      have h1 := congrArg (fun t => β'.repr t (s₀, ν₀)) (hsum.symm.trans h0)
      simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, map_zero, Finsupp.coe_zero,
        Pi.zero_apply, Prod.mk.injEq] at h1
      have h2 : ∑ ρ ∈ A with rr (ρ.comapDomain Sum.inr Sum.inr_injective.injOn) = ν₀,
          β.repr (a ρ) s₀ ^ p * PBasis.monomial f₁ (ρ.comapDomain Sum.inl Sum.inl_injective.injOn)
            = 0 := by
        refine Eq.trans ?_ h1
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.sum_eq_single s₀]
        · by_cases h : rr (ρ.comapDomain Sum.inr Sum.inr_injective.injOn) = ν₀ <;> simp [h]
        · intro s _ hs
          simp [hs]
        · intro h
          exact absurd hs₀ h
      have h3 := separableTensor_eq_zero_of_sum h₁.1
        (A.filter (fun ρ => rr (ρ.comapDomain Sum.inr Sum.inr_injective.injOn) = ν₀))
        (fun ρ => ρ.comapDomain Sum.inl Sum.inl_injective.injOn) ?_ ?_
        (fun ρ => β.repr (a ρ) s₀) h2
      · exact h3 ρ₀ (Finset.mem_filter.mpr ⟨hρ₀, rfl⟩)
      · intro ρ hρ ρ' hρ' h
        obtain ⟨hρA, hρν⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hρA', hρν'⟩ := Finset.mem_filter.mp hρ'
        have e2 : ρ.comapDomain Sum.inr Sum.inr_injective.injOn =
            ρ'.comapDomain Sum.inr Sum.inr_injective.injOn := by
          have := hρν.trans hρν'.symm
          rw [hrr _ (separableTensor_isRestricted_split (ha ρ hρA)).2,
            hrr _ (separableTensor_isRestricted_split (ha ρ' hρA')).2] at this
          exact congrArg Subtype.val this
        ext (i | i)
        · simpa using DFunLike.congr_fun h i
        · simpa using DFunLike.congr_fun e2 i
      · intro ρ hρ
        exact (separableTensor_isRestricted_split (ha ρ (Finset.mem_filter.mp hρ).1)).1
    ext ρ₀
    by_cases hρ₀ : ρ₀ ∈ A
    · rw [hexp ρ₀ hρ₀, Finsupp.coe_zero, Pi.zero_apply]
      exact Finset.sum_eq_zero fun s hs => by rw [hzero ρ₀ hρ₀ s hs, TensorProduct.zero_tmul]
    · simpa [A] using hρ₀
  exact ⟨hind, hgen⟩

end Tensor

section TensorField

universe u

variable {k Ω₁ Ω₂ : Type u} [Field k] [Field Ω₁] [Field Ω₂] [Algebra k Ω₁] [Algebra k Ω₂]

private theorem separableTensor_exists_pBasis [Fact p.Prime] [CharP k p] :
    ∃ B : Set k, IsPBasis p (Subtype.val : B → k) := by
  have h0 : IsPIndependent p (Subtype.val : (∅ : Set k) → k) :=
    isPIndependent_of_isEmpty (Fact.out : p.Prime).ne_zero _
  obtain ⟨B, -, hB⟩ := PBasis.exists_isPBasis_superset h0
  exact ⟨B, hB⟩

theorem separable_tensor_isReduced [Fact p.Prime] [CharP k p] [CharP Ω₁ p] [CharP Ω₂ p]
    (h₁ : IsPSeparable p (algebraMap k Ω₁)) (h₂ : IsPSeparable p (algebraMap k Ω₂)) :
    IsReduced (Ω₁ ⊗[k] Ω₂) := by
  obtain ⟨B, hB⟩ := separableTensor_exists_pBasis (p := p) (k := k)
  obtain ⟨S₁, hS₁, -⟩ := separableTensor_exists_family h₁ hB
  obtain ⟨S₂, hS₂, -⟩ := separableTensor_exists_family h₂ hB
  exact (separable_tensor_isPBasis hB hS₁ hS₂).1.isReduced (Fact.out : p.Prime).two_le

theorem separable_tensor_exists_field [Fact p.Prime] [CharP k p] [CharP Ω₁ p] [CharP Ω₂ p]
    (h₁ : IsPSeparable p (algebraMap k Ω₁)) (h₂ : IsPSeparable p (algebraMap k Ω₂))
    (n : Ideal (Ω₁ ⊗[k] Ω₂)) (hn : n ∈ minimalPrimes (Ω₁ ⊗[k] Ω₂)) :
    ∃ (L : Type u) (_ : Field L) (f : Ω₁ ⊗[k] Ω₂ →+* L), RingHom.ker f = n ∧
      IsPSeparable p (f.comp Algebra.TensorProduct.includeLeftRingHom) ∧
      IsPSeparable p (f.comp
        (Algebra.TensorProduct.includeRight : Ω₂ →ₐ[k] Ω₁ ⊗[k] Ω₂).toRingHom) := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨B, hB⟩ := separableTensor_exists_pBasis (p := p) (k := k)
  obtain ⟨S₁, hS₁, hsep₁⟩ := separableTensor_exists_family h₁ hB
  obtain ⟨S₂, hS₂, hsep₂⟩ := separableTensor_exists_family h₂ hB
  have hT := separable_tensor_isPBasis hB hS₁ hS₂
  have : CharP (Ω₁ ⊗[k] Ω₂) p := separableTensor_charP
  have hred : IsReduced (Ω₁ ⊗[k] Ω₂) := hT.1.isReduced hp.two_le
  have hnp : n.IsPrime := hn.1.1
  have hLred : IsReduced (Localization.AtPrime n) := inferInstance
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime n) = ⊥ := by
    have h1 := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
      (A := Localization.AtPrime n) n ⊥ hn
    rw [Ideal.map_bot, Ideal.radical_bot_of_isReduced,
      Localization.AtPrime.map_eq_maximalIdeal] at h1
    exact h1.symm
  have hbij : Function.Bijective (IsLocalRing.residue (Localization.AtPrime n)) :=
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (by rw [IsLocalRing.ker_residue, hmax]),
      IsLocalRing.residue_surjective⟩
  let eK := RingEquiv.ofBijective (IsLocalRing.residue (Localization.AtPrime n)) hbij
  have hTL := hT.isLocalization n.primeCompl (Localization.AtPrime n)
  have hK := separableTensor_isPIndependent_ringEquiv hp.ne_zero hTL.1 eK
  let f : Ω₁ ⊗[k] Ω₂ →+* IsLocalRing.ResidueField (Localization.AtPrime n) :=
    (IsLocalRing.residue (Localization.AtPrime n)).comp
      (algebraMap (Ω₁ ⊗[k] Ω₂) (Localization.AtPrime n))
  have hinjk : Function.Injective (f.comp (algebraMap k (Ω₁ ⊗[k] Ω₂))) := RingHom.injective _
  have : CharP (IsLocalRing.ResidueField (Localization.AtPrime n)) p :=
    charP_of_injective_ringHom hinjk p
  refine ⟨IsLocalRing.ResidueField (Localization.AtPrime n), inferInstance, f, ?_, ?_, ?_⟩
  · rw [← RingHom.comap_ker, IsLocalRing.ker_residue]
    exact Localization.AtPrime.under_maximalIdeal
  · refine hsep₁ _ _ ?_
    have h3 := separableTensor_isPIndependent_comp hp.pos hK Sum.inl_injective
    convert h3 using 1
    all_goals try rfl
    all_goals (funext i; rcases i with i | i <;> simp [f, eK])
  · refine hsep₂ _ _ ?_
    have hinj : Function.Injective (Sum.elim (fun x => Sum.inl (Sum.inl x)) Sum.inr :
        B ⊕ ↥(S₂ \ algebraMap k Ω₂ '' B) → (B ⊕ ↥(S₁ \ algebraMap k Ω₁ '' B)) ⊕
          ↥(S₂ \ algebraMap k Ω₂ '' B)) := by
      rintro (x | x) (y | y) h <;> simp_all
    have h3 := separableTensor_isPIndependent_comp hp.pos hK hinj
    convert h3 using 1
    all_goals try rfl
    all_goals (funext i; rcases i with i | i <;> simp [f, eK])

end TensorField

section Descent

universe u

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

theorem tensor_mem_range_of_tmul_one_eq {a : Ω} (h : a ⊗ₜ[k] (1 : Ω) = (1 : Ω) ⊗ₜ[k] a) :
    a ∈ (algebraMap k Ω).range := by
  classical
  by_contra ha
  have hli : LinearIndepOn k id ({1, a} : Set Ω) :=
    linearIndepOn_id_pair one_ne_zero
      (fun c hc => ha ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc⟩)
  let v := Module.Basis.extend hli
  have h1v : (1 : Ω) ∈ hli.extend (Set.subset_univ _) :=
    Module.Basis.subset_extend hli (by simp)
  have hav : a ∈ hli.extend (Set.subset_univ _) := Module.Basis.subset_extend hli (by simp)
  have key : (((⟨a, hav⟩ : hli.extend (Set.subset_univ _)),
      (⟨1, h1v⟩ : hli.extend (Set.subset_univ _))) : _ × _) = (⟨1, h1v⟩, ⟨a, hav⟩) :=
    (v.tensorProduct v).injective (by
      rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply]
      simpa [v] using h)
  have ha1 : a = 1 := congrArg (fun x => ((x.1 : _) : Ω)) key
  exact ha ⟨1, by rw [ha1, map_one]⟩

theorem separable_mem_range_of_forall_eq [Fact p.Prime] [CharP k p] [CharP Ω p]
    (hsep : IsPSeparable p (algebraMap k Ω)) (a : Ω)
    (h : ∀ (L : Type u) (_ : Field L) (i₁ i₂ : Ω →+* L), IsPSeparable p i₁ → IsPSeparable p i₂ →
      i₁.comp (algebraMap k Ω) = i₂.comp (algebraMap k Ω) → i₁ a = i₂ a) :
    a ∈ (algebraMap k Ω).range := by
  classical
  apply tensor_mem_range_of_tmul_one_eq
  have hred := separable_tensor_isReduced (p := p) hsep hsep
  have hmem : a ⊗ₜ[k] (1 : Ω) - (1 : Ω) ⊗ₜ[k] a ∈ sInf (minimalPrimes (Ω ⊗[k] Ω)) := by
    refine Ideal.mem_sInf.mpr fun n hn => ?_
    obtain ⟨L, _, f, hker, hf₁, hf₂⟩ := separable_tensor_exists_field hsep hsep n hn
    rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero]
    have hagree : (f.comp Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap k Ω) =
        (f.comp (Algebra.TensorProduct.includeRight : Ω →ₐ[k] Ω ⊗[k] Ω).toRingHom).comp
          (algebraMap k Ω) := by
      ext x
      simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    simpa using h L _ _ _ hf₁ hf₂ hagree
  rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hmem
  obtain ⟨m, hm⟩ := hmem
  exact sub_eq_zero.mp (IsReduced.eq_zero _ ⟨m, by simpa using hm⟩)

end Descent

section DescentSubspace

universe u

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

private theorem separableDescent_graph {K : Type*} [Field K] {n : ℕ}
    (V : Submodule K (Fin n → K)) :
    ∃ (J : Finset (Fin n)) (w : Fin n → Fin n → K), (∀ j ∈ J, w j ∈ V) ∧
      (∀ j ∈ J, ∀ j' ∈ J, w j j' = if j = j' then 1 else 0) ∧
      ∀ x ∈ V, x = ∑ j ∈ J, x j • w j := by
  classical
  let P : Finset (Fin n) → Prop := fun J => ∀ y : Fin n → K, ∃ v ∈ V, ∀ j ∈ J, v j = y j
  have hP0 : P ∅ := fun y => ⟨0, V.zero_mem, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Fin n))).filter P) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0⟩⟩
  have hPJ : P J := (Finset.mem_filter.mp hJ).2
  have hinj : ∀ x ∈ V, (∀ j ∈ J, x j = 0) → x = 0 := by
    intro x hx hxJ
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hne
    have hiJ : i ∉ J := fun h => hi (hxJ i h)
    have hPi : P (insert i J) := by
      intro y
      obtain ⟨v, hv, hvy⟩ := hPJ y
      refine ⟨v + ((y i - v i) / x i) • x, V.add_mem hv (V.smul_mem _ hx), fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [hvy j hj, hxJ j hj]
    have := hmax (insert i J) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi⟩)
    rw [Finset.card_insert_of_notMem hiJ] at this
    omega
  choose w hwV hw using hPJ
  refine ⟨J, fun j => w (fun j' => if j = j' then 1 else 0), fun j _ => hwV _,
    fun j _ j' hj' => hw _ j' hj', ?_⟩
  intro x hx
  have hz := hinj (x - ∑ j ∈ J, x j • w (fun j' => if j = j' then 1 else 0))
    (V.sub_mem hx (V.sum_mem fun j _ => V.smul_mem _ (hwV _))) ?_
  · exact sub_eq_zero.mp hz
  · intro j' hj'
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j']
    · rw [hw _ j' hj', if_pos rfl, mul_one, sub_self]
    · intro j _ hne
      rw [hw _ j' hj', if_neg hne, mul_zero]
    · intro h
      exact absurd hj' h

private theorem separableDescent_map_span {n : ℕ} (V : Submodule Ω (Fin n → Ω))
    (T : Set (Fin n → k)) (hT : ∀ z ∈ T, ⇑(algebraMap k Ω) ∘ z ∈ V) :
    ∀ z ∈ Submodule.span k T, ⇑(algebraMap k Ω) ∘ z ∈ V := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact hT z hz
  | zero =>
    have : ⇑(algebraMap k Ω) ∘ (0 : Fin n → k) = 0 := by
      funext m
      simp
    rw [this]
    exact V.zero_mem
  | add y z _ _ hy hz =>
    have : ⇑(algebraMap k Ω) ∘ (y + z) = ⇑(algebraMap k Ω) ∘ y + ⇑(algebraMap k Ω) ∘ z := by
      funext m
      simp
    rw [this]
    exact V.add_mem hy hz
  | smul c y _ hy =>
    have : ⇑(algebraMap k Ω) ∘ (c • y) = algebraMap k Ω c • (⇑(algebraMap k Ω) ∘ y) := by
      funext m
      simp
    rw [this]
    exact V.smul_mem _ hy

theorem separable_descent_submodule [Fact p.Prime] [CharP k p] [CharP Ω p]
    (hsep : IsPSeparable p (algebraMap k Ω)) {n : ℕ} (W : Submodule Ω (Fin n → Ω))
    (h : ∀ (L : Type u) (_ : Field L) (i₁ i₂ : Ω →+* L), IsPSeparable p i₁ → IsPSeparable p i₂ →
      i₁.comp (algebraMap k Ω) = i₂.comp (algebraMap k Ω) →
      Submodule.span L ((fun x => ⇑i₁ ∘ x) '' (W : Set (Fin n → Ω))) =
        Submodule.span L ((fun x => ⇑i₂ ∘ x) '' (W : Set (Fin n → Ω)))) :
    ∃ W₀ : Submodule k (Fin n → k),
      W = Submodule.span Ω ((fun x => ⇑(algebraMap k Ω) ∘ x) '' (W₀ : Set (Fin n → k))) := by
  classical
  obtain ⟨J, w, hwW, hwδ, hrepr⟩ := separableDescent_graph W
  have hent : ∀ j ∈ J, ∀ m, w j m ∈ (algebraMap k Ω).range := by
    intro j hj m
    refine separable_mem_range_of_forall_eq hsep _ fun L _ i₁ i₂ hs₁ hs₂ hagree => ?_
    have hspan := h L _ i₁ i₂ hs₁ hs₂ hagree
    have key : ∀ y ∈ Submodule.span L ((fun x => ⇑i₂ ∘ x) '' (W : Set (Fin n → Ω))),
        y = ∑ j' ∈ J, y j' • (⇑i₂ ∘ w j') := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        conv_lhs => rw [hrepr x hx]
        funext m'
        simp [Finset.sum_apply, map_sum]
      | zero => simp
      | add y z _ _ hy hz =>
        conv_lhs => rw [hy, hz]
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      | smul c y _ hy =>
        conv_lhs => rw [hy]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    have h1 : ⇑i₁ ∘ w j ∈ Submodule.span L ((fun x => ⇑i₂ ∘ x) '' (W : Set (Fin n → Ω))) := by
      rw [← hspan]
      exact Submodule.subset_span ⟨w j, hwW j hj, rfl⟩
    have h3 : ∑ j' ∈ J, (⇑i₁ ∘ w j) j' • (⇑i₂ ∘ w j') = ⇑i₂ ∘ w j := by
      rw [Finset.sum_eq_single j]
      · simp [hwδ j hj j hj]
      · intro j' hj' hne
        simp [hwδ j hj j' hj', Ne.symm hne]
      · intro hn
        exact absurd hj hn
    exact congrFun ((key _ h1).trans h3) m
  have hent' : ∀ j ∈ J, ∀ m, ∃ c : k, algebraMap k Ω c = w j m :=
    fun j hj m => RingHom.mem_range.mp (hent j hj m)
  choose! w₀ hw₀ using hent'
  have hw₀' : ∀ j ∈ J, ⇑(algebraMap k Ω) ∘ w₀ j = w j := fun j hj => funext (hw₀ j hj)
  refine ⟨Submodule.span k ((fun j => w₀ j) '' (J : Set (Fin n))), le_antisymm ?_ ?_⟩
  · intro x hx
    rw [hrepr x hx]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨w₀ j, Submodule.subset_span ⟨j, hj, rfl⟩, hw₀' j hj⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    refine separableDescent_map_span W _ ?_ z hz
    rintro _ ⟨j, hj, rfl⟩
    rw [hw₀' j hj]
    exact hwW j hj

theorem separable_descent_affineSubspace [Fact p.Prime] [CharP k p] [CharP Ω p]
    (hsep : IsPSeparable p (algebraMap k Ω)) {n : ℕ} (S : AffineSubspace Ω (Fin n → Ω))
    (hS : (S : Set (Fin n → Ω)).Nonempty)
    (h : ∀ (L : Type u) (_ : Field L) (i₁ i₂ : Ω →+* L), IsPSeparable p i₁ → IsPSeparable p i₂ →
      i₁.comp (algebraMap k Ω) = i₂.comp (algebraMap k Ω) →
      affineSpan L ((fun x => ⇑i₁ ∘ x) '' (S : Set (Fin n → Ω))) =
        affineSpan L ((fun x => ⇑i₂ ∘ x) '' (S : Set (Fin n → Ω)))) :
    ∃ S₀ : AffineSubspace k (Fin n → k),
      S = affineSpan Ω ((fun x => ⇑(algebraMap k Ω) ∘ x) '' (S₀ : Set (Fin n → k))) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨J, w, hwV, hwδ, hrepr⟩ := separableDescent_graph S.direction
  set s : Fin n → Ω := x₀ - ∑ j ∈ J, x₀ j • w j with hs_def
  have hsS : s ∈ S := by
    have hs' : s = (-(∑ j ∈ J, x₀ j • w j)) +ᵥ x₀ := by
      rw [vadd_eq_add, hs_def]
      abel
    rw [hs']
    exact AffineSubspace.vadd_mem_of_mem_direction (S.direction.neg_mem
      (S.direction.sum_mem fun j hj => S.direction.smul_mem _ (hwV j hj))) hx₀
  have hsJ : ∀ j ∈ J, s j = 0 := by
    intro j hj
    simp only [hs_def, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [hwδ j hj j hj, if_pos rfl, mul_one, sub_self]
    · intro j' hj' hne
      rw [hwδ j' hj' j hj, if_neg hne, mul_zero]
    · intro hn
      exact absurd hj hn
  have hSrepr : ∀ x ∈ S, x = s + ∑ j ∈ J, x j • w j := by
    intro x hx
    have hxs : x - s ∈ S.direction := by
      rw [← vsub_eq_sub]
      exact AffineSubspace.vsub_mem_direction hx hsS
    have h1 := hrepr _ hxs
    have h2 : ∑ j ∈ J, (x - s) j • w j = ∑ j ∈ J, x j • w j :=
      Finset.sum_congr rfl fun j hj => by rw [Pi.sub_apply, hsJ j hj, sub_zero]
    rw [h2] at h1
    rw [← h1]
    abel
  have hswS : ∀ j ∈ J, s + w j ∈ S := by
    intro j hj
    have h1 := AffineSubspace.vadd_mem_of_mem_direction (hwV j hj) hsS
    rwa [vadd_eq_add, add_comm] at h1
  have main : ∀ (L : Type u) (_ : Field L) (i₁ i₂ : Ω →+* L), IsPSeparable p i₁ →
      IsPSeparable p i₂ → i₁.comp (algebraMap k Ω) = i₂.comp (algebraMap k Ω) →
      ⇑i₁ ∘ s = ⇑i₂ ∘ s ∧ ∀ j ∈ J, ⇑i₁ ∘ w j = ⇑i₂ ∘ w j := by
    intro L _ i₁ i₂ hs₁ hs₂ hagree
    have hspan := h L _ i₁ i₂ hs₁ hs₂ hagree
    let ℓ : (Fin n → L) →ₗ[L] (Fin n → L) := LinearMap.id -
      ∑ j ∈ J, (LinearMap.proj j : (Fin n → L) →ₗ[L] L).smulRight (⇑i₂ ∘ w j)
    have hℓ : ∀ y, ℓ y = y - ∑ j ∈ J, y j • (⇑i₂ ∘ w j) := by
      intro y
      simp [ℓ]
    have key : ∀ y ∈ affineSpan L ((fun x => ⇑i₂ ∘ x) '' (S : Set (Fin n → Ω))),
        ℓ y = ⇑i₂ ∘ s := by
      intro y hy
      refine affineSpan_induction hy ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        rw [hℓ, sub_eq_iff_eq_add]
        conv_lhs => rw [hSrepr x hx]
        funext m
        simp [Finset.sum_apply, map_sum]
      · intro c u v w' hu hv hw'
        rw [vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, hu, hv, hw', sub_self,
          smul_zero, zero_add]
    have hmem : ∀ x ∈ S, ⇑i₁ ∘ x ∈ affineSpan L ((fun x => ⇑i₂ ∘ x) '' (S : Set (Fin n → Ω))) := by
      intro x hx
      rw [← hspan]
      exact subset_affineSpan L _ ⟨x, hx, rfl⟩
    have hs1 : ⇑i₁ ∘ s = ⇑i₂ ∘ s := by
      have h1 := key _ (hmem s hsS)
      rw [hℓ] at h1
      have h2 : ∑ j ∈ J, (⇑i₁ ∘ s) j • (⇑i₂ ∘ w j) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [hsJ j hj]
      rw [h2, sub_zero] at h1
      exact h1
    refine ⟨hs1, fun j hj => ?_⟩
    have h2 := key _ (hmem _ (hswS j hj))
    rw [hℓ] at h2
    have h3 : ∑ j' ∈ J, (⇑i₁ ∘ (s + w j)) j' • (⇑i₂ ∘ w j') = ⇑i₂ ∘ w j := by
      rw [Finset.sum_eq_single j]
      · simp [hsJ j hj, hwδ j hj j hj]
      · intro j' hj' hne
        simp [hsJ j' hj', hwδ j hj j' hj', Ne.symm hne]
      · intro hn
        exact absurd hj hn
    have h4 : ⇑i₁ ∘ (s + w j) = ⇑i₁ ∘ s + ⇑i₁ ∘ w j := by
      funext m
      simp
    rw [h3, h4, hs1] at h2
    linear_combination h2
  have hent : ∀ m, s m ∈ (algebraMap k Ω).range ∧
      ∀ j ∈ J, w j m ∈ (algebraMap k Ω).range := fun m =>
    ⟨separable_mem_range_of_forall_eq hsep _ fun L _ i₁ i₂ h1 h2 h3 =>
      congrFun (main L _ i₁ i₂ h1 h2 h3).1 m,
    fun j hj => separable_mem_range_of_forall_eq hsep _ fun L _ i₁ i₂ h1 h2 h3 =>
      congrFun ((main L _ i₁ i₂ h1 h2 h3).2 j hj) m⟩
  choose s₀ hs₀ using fun m => RingHom.mem_range.mp (hent m).1
  have hent' : ∀ j ∈ J, ∀ m, ∃ c : k, algebraMap k Ω c = w j m :=
    fun j hj m => RingHom.mem_range.mp ((hent m).2 j hj)
  choose! w₀ hw₀ using hent'
  have hs₀' : ⇑(algebraMap k Ω) ∘ s₀ = s := funext hs₀
  have hw₀' : ∀ j ∈ J, ⇑(algebraMap k Ω) ∘ w₀ j = w j := fun j hj => funext (hw₀ j hj)
  have hdir := separableDescent_map_span S.direction ((fun j => w₀ j) '' (J : Set (Fin n)))
    (by
      rintro _ ⟨j, hj, rfl⟩
      rw [hw₀' j hj]
      exact hwV j hj)
  refine ⟨AffineSubspace.mk' s₀ (Submodule.span k ((fun j => w₀ j) '' (J : Set (Fin n)))),
    le_antisymm ?_ ?_⟩
  · intro x hx
    rw [hSrepr x hx]
    have hsA : s ∈ affineSpan Ω ((fun x => ⇑(algebraMap k Ω) ∘ x) ''
        (AffineSubspace.mk' s₀ (Submodule.span k ((fun j => w₀ j) '' (J : Set (Fin n)))) :
          Set (Fin n → k))) :=
      subset_affineSpan Ω _ ⟨s₀, AffineSubspace.self_mem_mk' _ _, hs₀'⟩
    have hwA : ∀ j ∈ J, s + w j ∈ affineSpan Ω ((fun x => ⇑(algebraMap k Ω) ∘ x) ''
        (AffineSubspace.mk' s₀ (Submodule.span k ((fun j => w₀ j) '' (J : Set (Fin n)))) :
          Set (Fin n → k))) := by
      intro j hj
      refine subset_affineSpan Ω _ ⟨s₀ + w₀ j, ?_, ?_⟩
      · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
        exact Submodule.subset_span ⟨j, hj, rfl⟩
      · rw [← hs₀', ← hw₀' j hj]
        funext m
        simp
    have hdirA : ∑ j ∈ J, x j • w j ∈ (affineSpan Ω ((fun x => ⇑(algebraMap k Ω) ∘ x) ''
        (AffineSubspace.mk' s₀ (Submodule.span k ((fun j => w₀ j) '' (J : Set (Fin n)))) :
          Set (Fin n → k)))).direction :=
      Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (by
        have h1 := AffineSubspace.vsub_mem_direction (hwA j hj) hsA
        rwa [vsub_eq_sub, add_sub_cancel_left] at h1)
    have h1 := AffineSubspace.vadd_mem_of_mem_direction hdirA hsA
    rwa [vadd_eq_add, add_comm] at h1
  · rw [affineSpan_le]
    rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hz
    have h1 := hdir _ hz
    have h2 : ⇑(algebraMap k Ω) ∘ z = (⇑(algebraMap k Ω) ∘ (z -ᵥ s₀)) +ᵥ s := by
      rw [← hs₀']
      funext m
      simp
    show ⇑(algebraMap k Ω) ∘ z ∈ S
    rw [h2]
    exact AffineSubspace.vadd_mem_of_mem_direction h1 hsS

end DescentSubspace

end LargeCharacteristic
