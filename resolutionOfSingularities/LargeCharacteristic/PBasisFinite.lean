import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.PBasisResidue

namespace LargeCharacteristic

open Function

universe u

section Restrict

variable {R : Type*} [CommRing R] {p : ℕ} {ι ι' : Type*}

theorem PBasisFinite.isRestricted_mapDomain (hp : 0 < p) {f : ι → ι'} (hf : Injective f)
    {μ : ι →₀ ℕ} (hμ : PBasis.IsRestricted p μ) :
    PBasis.IsRestricted p (Finsupp.mapDomain f μ) := by
  intro i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hi
    rw [Finsupp.mapDomain_apply_of_injective hf]
    exact hμ j
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hi]
    exact hp

theorem PBasisFinite.isPIndependent_comp (hp : 0 < p) {f : ι → ι'} (hf : Injective f)
    {b : ι' → R} (hb : IsPIndependent p b) : IsPIndependent p (b ∘ f) := by
  classical
  intro a hr h0
  have hg : Injective (Finsupp.mapDomain f : (ι →₀ ℕ) → (ι' →₀ ℕ)) :=
    Finsupp.mapDomain_injective hf
  have hr' : ∀ μ ∈ (a.mapDomain (Finsupp.mapDomain f)).support, PBasis.IsRestricted p μ := by
    intro μ hμ
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ)
    exact PBasisFinite.isRestricted_mapDomain hp hf (hr ν hν)
  have h0' : PBasis.combination p b (a.mapDomain (Finsupp.mapDomain f)) = 0 := by
    rw [PBasis.combination_mapDomain hf, h0]
  apply Finsupp.mapDomain_injective hg
  rw [hb _ hr' h0', Finsupp.mapDomain_zero]

variable [Fact p.Prime] [CharP R p]

theorem PBasisFinite.mem_combinations_comp {f : ι → ι'} (hf : Injective f) (b : ι' → R)
    (a : (ι' →₀ ℕ) →₀ R) (hsupp : ∀ μ ∈ a.support, ↑μ.support ⊆ Set.range f)
    (hr : ∀ μ ∈ a.support, PBasis.IsRestricted p μ) :
    PBasis.combination p b a ∈ PBasis.combinations p (b ∘ f) := by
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
  refine ⟨a', hr', ?_⟩
  rw [← PBasis.combination_mapDomain hf, ha]

end Restrict

section Fraction

variable {p : ℕ} {ι : Type*} {A : Type*} [CommRing A] [IsDomain A] {F : Type*} [Field F]
  [Algebra A F] [IsFractionRing A F]

theorem PBasisFinite.isPIndependent_fraction (hp : p ≠ 0) {c : ι → A} (hc : IsPIndependent p c) :
    IsPIndependent p fun i => algebraMap A F (c i) := by
  classical
  intro a hr h0
  have hinj := IsFractionRing.injective A F
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    (a.support.image a)
  have hint : ∀ μ, ∃ y : A, algebraMap A F y = (d : A) • a μ := by
    intro μ
    by_cases hμ : μ ∈ a.support
    · exact hd _ (Finset.mem_image_of_mem a hμ)
    · exact ⟨0, by rw [Finsupp.notMem_support_iff.mp hμ, smul_zero, map_zero]⟩
  choose y hy using hint
  have hy0 : ∀ μ, y μ ≠ 0 → μ ∈ a.support := by
    intro μ hμ
    by_contra h
    apply hμ
    apply hinj
    rw [hy, Finsupp.notMem_support_iff.mp h, smul_zero, map_zero]
  let a' : (ι →₀ ℕ) →₀ A := Finsupp.onFinset a.support y hy0
  have hmono : ∀ μ, algebraMap A F (PBasis.monomial c μ) =
      PBasis.monomial (fun i => algebraMap A F (c i)) μ := fun μ =>
    PBasis.map_monomial (algebraMap A F) c μ
  have hcomb : algebraMap A F (PBasis.combination p c a') =
      algebraMap A F (d : A) ^ p * PBasis.combination p (fun i => algebraMap A F (c i)) a := by
    unfold PBasis.combination
    rw [Finsupp.onFinset_sum _ (fun μ => by rw [zero_pow hp, zero_mul]), map_sum, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_mul, map_pow, hy, hmono, Algebra.smul_def, mul_pow, mul_assoc]
  have hc0 : PBasis.combination p c a' = 0 := by
    apply hinj
    rw [hcomb, h0, mul_zero, map_zero]
  have hr' : ∀ μ ∈ a'.support, PBasis.IsRestricted p μ := fun μ hμ =>
    hr μ (Finsupp.support_onFinset_subset hμ)
  have ha0 := hc a' hr' hc0
  have hd0 : algebraMap A F (d : A) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero d.2)
  ext μ
  have h1 : y μ = 0 := by
    have := congrArg (fun f => f μ) ha0
    simpa [a'] using this
  have h2 := hy μ
  rw [h1, map_zero, Algebra.smul_def] at h2
  rw [Finsupp.coe_zero, Pi.zero_apply]
  exact (mul_eq_zero.mp h2.symm).resolve_left hd0

end Fraction

section Polynomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] {ι : Type*} {σ : Type*}

theorem PBasisFinite.coeff_pow_char (f : MvPolynomial σ k) (ν : σ →₀ ℕ) :
    (f ^ p).coeff (p • ν) = f.coeff ν ^ p := by
  rw [← MvPolynomial.map_frobenius_expand p, MvPolynomial.coeff_map,
    MvPolynomial.coeff_expand_smul p (Fact.out : p.Prime).ne_zero, frobenius_def]

theorem PBasisFinite.isPIndependent_C {b : ι → k} (hb : IsPIndependent p b) :
    IsPIndependent p fun i => (MvPolynomial.C (b i) : MvPolynomial σ k) := by
  classical
  have hp := (Fact.out : p.Prime)
  intro a hr h0
  ext μ ν
  let a' : (ι →₀ ℕ) →₀ k := a.mapRange (MvPolynomial.coeff ν) (MvPolynomial.coeff_zero_apply ν)
  have hr' : ∀ μ ∈ a'.support, PBasis.IsRestricted p μ := fun μ hμ =>
    hr μ (Finsupp.support_mapRange hμ)
  have hc : PBasis.combination p b a' = 0 := by
    have h1 := congrArg (MvPolynomial.coeff (p • ν)) h0
    rw [MvPolynomial.coeff_zero_apply] at h1
    rw [← h1]
    unfold PBasis.combination
    rw [Finsupp.sum_mapRange_index (fun μ => by rw [zero_pow hp.ne_zero, zero_mul]),
      Finsupp.sum, Finsupp.sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun μ' _ => ?_
    have hm : PBasis.monomial (fun i => (MvPolynomial.C (b i) : MvPolynomial σ k)) μ' =
        MvPolynomial.C (PBasis.monomial b μ') := (PBasis.map_monomial _ _ _).symm
    rw [hm, mul_comm (a μ' ^ p), MvPolynomial.coeff_C_mul, PBasisFinite.coeff_pow_char, mul_comm]
  have := congrArg (fun f => f μ) (hb a' hr' hc)
  simpa [a'] using this

end Polynomial

section Normalization

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {ι : Type*} {b : ι → k}

theorem PBasisFinite.exists_finite_over (hb : IsPIndependent p b)
    (C : Type*) [CommRing C] [IsDomain C] [Algebra k C] [Algebra.FiniteType k C] :
    ∃ (L : Type u) (_ : Field L) (φ : L →+* FractionRing C) (n : ℕ) (e : Fin n → FractionRing C),
      (∀ x : FractionRing C, ∃ c : Fin n → L, x = ∑ r, φ (c r) * e r) ∧
      ∃ b' : ι → L, IsPIndependent p b' ∧
        ∀ i, φ (b' i) = algebraMap k (FractionRing C) (b i) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k C
  let _ : Algebra (MvPolynomial (Fin s) k) C := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin s) k) C := hfin
  have : IsScalarTower k (MvPolynomial (Fin s) k) C :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : FaithfulSMul (MvPolynomial (Fin s) k) (FractionRing C) := by
    rw [faithfulSMul_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) k) C (FractionRing C)]
    exact (IsFractionRing.injective C (FractionRing C)).comp hinj
  have : Module.IsTorsionFree (MvPolynomial (Fin s) k) C :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  let _ := FractionRing.liftAlgebra (MvPolynomial (Fin s) k) (FractionRing C)
  have : FiniteDimensional (FractionRing (MvPolynomial (Fin s) k)) (FractionRing C) :=
    inferInstance
  obtain ⟨n, e, he⟩ := Module.Finite.exists_fin (R := FractionRing (MvPolynomial (Fin s) k))
    (M := FractionRing C)
  refine ⟨FractionRing (MvPolynomial (Fin s) k), inferInstance, algebraMap _ _, n, e, ?_, ?_⟩
  · intro x
    have hx : x ∈ Submodule.span (FractionRing (MvPolynomial (Fin s) k)) (Set.range e) := by
      rw [he]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
    exact ⟨c, by rw [← hc]; simp only [Algebra.smul_def]⟩
  · refine ⟨fun i => algebraMap k _ (b i), ?_, fun i => ?_⟩
    · have h1 := PBasisFinite.isPIndependent_C (σ := Fin s) hb
      have h2 := PBasisFinite.isPIndependent_fraction
        (F := FractionRing (MvPolynomial (Fin s) k)) hp.ne_zero h1
      convert h2 using 2 with i
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k)
        (FractionRing (MvPolynomial (Fin s) k))]
      rfl
    · dsimp only
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k)
          (FractionRing (MvPolynomial (Fin s) k)),
        ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin s) k)
          (FractionRing (MvPolynomial (Fin s) k)) (FractionRing C),
        IsScalarTower.algebraMap_apply (MvPolynomial (Fin s) k) C (FractionRing C),
        ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k) C,
        ← IsScalarTower.algebraMap_apply k C (FractionRing C)]

end Normalization

section Count

variable {p : ℕ} [Fact p.Prime] {L K : Type*} [Field L] [Field K] [CharP K p]

theorem PBasisFinite.card_le {φ : L →+* K} {n : ℕ} {e : Fin n → K}
    (he : ∀ x : K, ∃ c : Fin n → L, x = ∑ r, φ (c r) * e r)
    {N T : Type*} [Fintype N] [Fintype T] {v : N → L} (hv : IsPIndependent p v) {w : T → K}
    (hvw : ∀ i, φ (v i) ∈ PBasis.combSubfield (p := p) w) :
    p ^ Fintype.card N ≤ n * p ^ Fintype.card T := by
  classical
  have hp := (Fact.out : p.Prime)
  let _ : Module L K := Module.compHom K ((frobenius K p).comp φ)
  have hsmul : ∀ (c : L) (x : K), c • x = φ c ^ p * x := fun _ _ => rfl
  let eN : {μ : N →₀ ℕ // PBasis.IsRestricted p μ} ≃ (N → Fin p) :=
    { toFun := fun μ i => ⟨μ.1 i, μ.2 i⟩
      invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ), fun i => by simp⟩
      left_inv := fun μ => by ext i; simp
      right_inv := fun f => by ext i; simp }
  let eT : {ν : T →₀ ℕ // PBasis.IsRestricted p ν} ≃ (T → Fin p) :=
    { toFun := fun μ i => ⟨μ.1 i, μ.2 i⟩
      invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ), fun i => by simp⟩
      left_inv := fun μ => by ext i; simp
      right_inv := fun f => by ext i; simp }
  let _ : Fintype {μ : N →₀ ℕ // PBasis.IsRestricted p μ} := Fintype.ofEquiv _ eN.symm
  let _ : Fintype {ν : T →₀ ℕ // PBasis.IsRestricted p ν} := Fintype.ofEquiv _ eT.symm
  have hcardN : Fintype.card {μ : N →₀ ℕ // PBasis.IsRestricted p μ} = p ^ Fintype.card N := by
    rw [Fintype.card_congr eN, Fintype.card_fun, Fintype.card_fin]
  have hcardT : Fintype.card {ν : T →₀ ℕ // PBasis.IsRestricted p ν} = p ^ Fintype.card T := by
    rw [Fintype.card_congr eT, Fintype.card_fun, Fintype.card_fin]
  let u : {μ : N →₀ ℕ // PBasis.IsRestricted p μ} → K := fun μ => φ (PBasis.monomial v μ.1)
  let w' : Fin n × {ν : T →₀ ℕ // PBasis.IsRestricted p ν} → K :=
    fun rν => e rν.1 ^ p * PBasis.monomial w rν.2.1
  have hli : LinearIndependent L u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg μ
    let a : (N →₀ ℕ) →₀ L := Finsupp.onFinset (Finset.univ.image Subtype.val)
      (fun ν => if h : PBasis.IsRestricted p ν then g ⟨ν, h⟩ else 0) (by
        intro ν hν
        by_cases h : PBasis.IsRestricted p ν
        · exact Finset.mem_image.mpr ⟨⟨ν, h⟩, Finset.mem_univ _, rfl⟩
        · exact absurd (dif_neg h) hν)
    have hr : ∀ ν ∈ a.support, PBasis.IsRestricted p ν := by
      intro ν hν
      by_contra h
      exact (Finsupp.mem_support_iff.mp hν) (by simp [a, h])
    have hcomb : PBasis.combination p v a = 0 := by
      apply φ.injective
      rw [map_zero, ← hg]
      unfold PBasis.combination
      rw [Finsupp.onFinset_sum _ (fun ν => by rw [zero_pow hp.ne_zero, zero_mul]),
        Finset.sum_image (fun x _ y _ h => Subtype.ext h), map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [dif_pos ν.2, hsmul, map_mul, map_pow]
    have := congrArg (fun f => f μ.1) (hv a hr hcomb)
    simpa [a, dif_pos μ.2] using this
  have hspan : Set.range u ≤ Submodule.span L (Set.range w') := by
    rintro _ ⟨μ, rfl⟩
    have hmem : u μ ∈ PBasis.combinations p w := by
      show φ (PBasis.monomial v μ.1) ∈ PBasis.combSubfield (p := p) w
      rw [PBasis.map_monomial]
      unfold PBasis.monomial
      exact _root_.prod_mem fun i _ => _root_.pow_mem (hvw i) _
    obtain ⟨a, har, hax⟩ := hmem
    rw [← hax]
    unfold PBasis.combination
    refine Submodule.sum_mem _ fun ν hν => ?_
    obtain ⟨c, hc⟩ := he (a ν)
    show a ν ^ p * PBasis.monomial w ν ∈ _
    rw [hc, sum_pow_char, Finset.sum_mul]
    refine Submodule.sum_mem _ fun r _ => ?_
    have h1 : (φ (c r) * e r) ^ p * PBasis.monomial w ν = c r • w' (r, ⟨ν, har ν hν⟩) := by
      rw [hsmul, mul_pow, mul_assoc]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hle := linearIndependent_le_span_aux' u hli (Set.range w') hspan
  have hrange := Fintype.card_range_le w'
  rw [Fintype.card_prod, Fintype.card_fin, hcardT] at hrange
  rw [hcardN] at hle
  exact hle.trans hrange

end Count

section Main

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

theorem PBasisFinite.finite_compl {L K : Type*} [Field L] [Field K] [CharP K p] {φ : L →+* K}
    {n : ℕ} {e : Fin n → K} (he : ∀ x : K, ∃ c : Fin n → L, x = ∑ r, φ (c r) * e r)
    {bK : ι → K} {b' : ι → L} (hb' : IsPIndependent p b') (hφ : ∀ i, φ (b' i) = bK i)
    {B₀ : Set ι} (hB₀ : Maximal (fun B : Set ι => IsPIndependent p fun i : B => bK i) B₀) :
    B₀ᶜ.Finite := by
  classical
  have hp := (Fact.out : p.Prime)
  have hmem : ∀ i, ∃ a : (B₀ →₀ ℕ) →₀ K, (∀ μ ∈ a.support, PBasis.IsRestricted p μ) ∧
      PBasis.combination p (fun j : B₀ => bK j) a = bK i := by
    intro i
    by_contra hi
    have hi' : bK i ∉ PBasis.combSubfield (p := p) fun j : B₀ => bK j := hi
    have hins := PBasis.isPIndependent_insert_restrict (f := bK) (B := B₀) hB₀.1 hi'
    have hsub : insert i B₀ ⊆ B₀ := hB₀.2 hins (Set.subset_insert i B₀)
    exact hi' (PBasis.mem_combinations (⟨i, hsub (Set.mem_insert i B₀)⟩ : B₀))
  choose a ha using hmem
  by_contra hinf
  obtain ⟨S, hSB, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf n
  let T : Finset ι := S.biUnion fun i =>
    (a i).support.biUnion fun μ => μ.support.map (Function.Embedding.subtype _)
  have hTB : ∀ j ∈ T, j ∈ B₀ := by
    intro j hj
    simp only [T, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coe_subtype] at hj
    obtain ⟨_, _, _, _, x, _, rfl⟩ := hj
    exact x.2
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro j hjS hjT
    exact hSB hjS (hTB j hjT)
  have hv : IsPIndependent p fun j : ↥(S ∪ T) => b' j :=
    PBasisFinite.isPIndependent_comp hp.pos Subtype.val_injective hb'
  have hvw : ∀ j : ↥(S ∪ T), φ (b' j) ∈ PBasis.combSubfield (p := p) fun j : ↥T => bK j := by
    rintro ⟨j, hj⟩
    rw [hφ]
    rcases Finset.mem_union.mp hj with hjS | hjT
    · obtain ⟨hr, hcomb⟩ := ha j
      rw [← hcomb]
      have hTsub : ∀ x : ↥T, (x : ι) ∈ B₀ := fun x => hTB x.1 x.2
      have hf : Injective (fun x : ↥T => (⟨x.1, hTsub x⟩ : B₀)) := by
        intro x y hxy
        have h := congrArg Subtype.val hxy
        exact Subtype.ext h
      have hsupp : ∀ μ ∈ (a j).support,
          ↑μ.support ⊆ Set.range (fun x : ↥T => (⟨x.1, hTsub x⟩ : B₀)) := by
        intro μ hμ x hx
        have hxT : (x : ι) ∈ T := Finset.mem_biUnion.mpr
          ⟨j, hjS, Finset.mem_biUnion.mpr ⟨μ, hμ, Finset.mem_map_of_mem _ hx⟩⟩
        exact ⟨⟨x.1, hxT⟩, rfl⟩
      have hc := PBasisFinite.mem_combinations_comp (p := p) hf (fun j : B₀ => bK j) (a j) hsupp hr
      have hfun : ((fun j : B₀ => bK j) ∘ fun x : ↥T => (⟨x.1, hTsub x⟩ : B₀)) =
          fun j : ↥T => bK j := rfl
      rw [hfun] at hc
      exact (PBasis.mem_combSubfield_iff _).mpr hc
    · exact PBasis.mem_combinations (⟨j, hjT⟩ : ↥T)
  have hcount := PBasisFinite.card_le he hv hvw
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_union_of_disjoint hST, hScard,
    pow_add] at hcount
  have h1 : p ^ n ≤ n := Nat.le_of_mul_le_mul_right hcount (pow_pos hp.pos _)
  exact absurd h1 (not_le.mpr (Nat.lt_pow_self hp.one_lt))

end Main

variable {p : ℕ} {k : Type*} [Field k] {ι : Type*} {b : ι → k}

theorem PBasis.finite_compl_of_maximal [Fact p.Prime] [CharP k p] (hb : IsPBasis p b)
    {C : Type*} [CommRing C] [IsDomain C] [Algebra k C] [Algebra.FiniteType k C] (B₀ : Set ι)
    (hB₀ : Maximal (fun B : Set ι => IsPIndependent p fun i : B =>
      algebraMap k (FractionRing C) (b i)) B₀) : B₀ᶜ.Finite := by
  have : CharP (FractionRing C) p :=
    charP_of_injective_algebraMap (algebraMap k (FractionRing C)).injective p
  obtain ⟨L, _, φ, n, e, he, b', hb', hφ⟩ := PBasisFinite.exists_finite_over hb.isPIndependent C
  exact PBasisFinite.finite_compl he hb' hφ hB₀

end LargeCharacteristic
