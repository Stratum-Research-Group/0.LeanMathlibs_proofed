import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Invariant.TayAdmissible
import LargeCharacteristic.Invariant.Jets

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal

universe u

variable {p N : ℕ} [Fact p.Prime] {ζ ι : Type*} {k : Type u} [Fintype ζ] [Field k] [CharP k p]
  (F : MonicSystem (MvPowerSeries ζ k) ι)

omit [CharP k p] in

theorem tayFiniteField_isPIndependent_of_injective {R S κ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Injective φ) {f : κ → R}
    (h : IsPIndependent p (fun i => φ (f i))) : IsPIndependent p f := by
  classical
  intro a ha h0
  have hsupp : (Finsupp.mapRange φ (map_zero φ) a).support = a.support := by
    ext μ
    simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq]
    exact (map_eq_zero_iff φ hφ).not
  have hcomb : PBasis.combination p (fun i => φ (f i)) (Finsupp.mapRange φ (map_zero φ) a) =
      φ (PBasis.combination p f a) := by
    unfold PBasis.combination
    rw [Finsupp.sum_mapRange_index (fun μ => by simp [zero_pow (Fact.out : p.Prime).ne_zero]), Finsupp.sum,
      Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_mul, map_pow]
    congr 1
    unfold PBasis.monomial Finsupp.prod
    rw [map_prod]
    simp [map_pow]
  have := h (Finsupp.mapRange φ (map_zero φ) a) (by rw [hsupp]; exact ha)
    (by rw [hcomb, h0, map_zero])
  ext μ
  have hμ := congrArg (fun x => x μ) this
  simp only [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] at hμ
  exact (map_eq_zero_iff φ hφ).mp hμ

section Coefficients

variable {β σ' : Type*} {k' : Type u} [Field k'] {j : k →+* k'} {b : β → k}
    {s : Set β} [Fintype s] [Fintype σ']
    {θ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) k'}

omit [Fact p.Prime] [CharP k p] in

private def tayFiniteField_subring (K : Subfield k') : Subring (MvPowerSeries (ζ ⊕ (s ⊕ σ')) k') where
  carrier := {y | ∀ e, MvPowerSeries.coeff e y ∈ K}
  mul_mem' := fun {x y} hx hy e => by
    classical
    rw [MvPowerSeries.coeff_mul]
    exact sum_mem fun q _ => mul_mem (hx _) (hy _)
  one_mem' := fun e => by
    classical
    rw [MvPowerSeries.coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' := fun {x y} hx hy e => by
    rw [map_add]
    exact add_mem (hx e) (hy e)
  zero_mem' := fun e => by simp
  neg_mem' := fun {x} hx e => by
    rw [map_neg]
    exact neg_mem (hx e)

omit [Fact p.Prime] [CharP k p] in

theorem tayFiniteField_coeff_mem_fieldRange (hθ : IsTayMap p j b s θ) (x : MvPowerSeries ζ k)
    (e : (ζ ⊕ (s ⊕ σ')) →₀ ℕ) : MvPowerSeries.coeff e (θ x) ∈ j.fieldRange := by
  classical
  obtain ⟨T, hT, hθC⟩ := hθ.exists_taylor
  have hpoly : ∀ P : MvPolynomial ζ k, θ (P : MvPowerSeries ζ k) ∈ tayFiniteField_subring (s := s) (σ' := σ') j.fieldRange := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.coe_C, hθC]
      intro e
      rw [MvPowerSeries.coeff_map]
      exact ⟨_, rfl⟩
    | add P Q hP hQ =>
      rw [MvPolynomial.coe_add, map_add]
      exact add_mem hP hQ
    | mul_X P z hP =>
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hθ.apply_X]
      refine mul_mem hP fun e => ?_
      rw [MvPowerSeries.coeff_X]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  set n := e.degree + 1
  have hr : x - ((MvPowerSeries.truncTotal n x : MvPolynomial ζ k) : MvPowerSeries ζ k) ∈
      seriesMaximalIdeal ζ k ^ n := by
    rw [← le_seriesOrder_iff_mem_pow]
    refine MvPowerSeries.nat_le_order fun d hd => ?_
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hd, sub_self]
  have hmax : Ideal.map θ (seriesMaximalIdeal ζ k) ≤ seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) k' := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, mem_seriesMaximalIdeal, riTay_constantCoeff_map hθ,
      mem_seriesMaximalIdeal.1 hg, map_zero]
  have hθr : θ (x - ((MvPowerSeries.truncTotal n x : MvPolynomial ζ k) : MvPowerSeries ζ k)) ∈
      seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) k' ^ n := by
    have hle : Ideal.map θ (seriesMaximalIdeal ζ k ^ n) ≤ seriesMaximalIdeal (ζ ⊕ (s ⊕ σ')) k' ^ n := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono hmax n
    exact hle (Ideal.mem_map_of_mem θ hr)
  have hc0 : MvPowerSeries.coeff e
      (θ (x - ((MvPowerSeries.truncTotal n x : MvPolynomial ζ k) : MvPowerSeries ζ k))) = 0 := by
    refine MvPowerSeries.coeff_of_lt_order ?_
    have h1 := (le_seriesOrder_iff_mem_pow _ n).2 hθr
    refine lt_of_lt_of_le ?_ h1
    exact_mod_cast Nat.lt_succ_self _
  have hx : θ x = θ (x - ((MvPowerSeries.truncTotal n x : MvPolynomial ζ k) : MvPowerSeries ζ k)) +
      θ ((MvPowerSeries.truncTotal n x : MvPolynomial ζ k) : MvPowerSeries ζ k) := by
    rw [← map_add, sub_add_cancel]
  rw [hx, map_add, hc0, zero_add]
  exact hpoly _ e

omit [Fact p.Prime] [CharP k p] in
private theorem tayFiniteField_map_subtype_injective (K : Subfield k') :
    Function.Injective (MvPowerSeries.map (σ := ζ ⊕ (s ⊕ σ')) K.subtype) := by
  intro x y h
  ext e
  have := congrArg (MvPowerSeries.coeff e) h
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at this
  exact this

private def tayFiniteField_fun (hθ : IsTayMap p j b s θ) (K : Subfield k') (hK : j.fieldRange ≤ K)
    (x : MvPowerSeries ζ k) : MvPowerSeries (ζ ⊕ (s ⊕ σ')) K :=
  fun e => ⟨MvPowerSeries.coeff e (θ x), hK (tayFiniteField_coeff_mem_fieldRange hθ x e)⟩

omit [Fact p.Prime] [CharP k p] in
private theorem tayFiniteField_map_fun (hθ : IsTayMap p j b s θ) (K : Subfield k') (hK : j.fieldRange ≤ K)
    (x : MvPowerSeries ζ k) : MvPowerSeries.map K.subtype (tayFiniteField_fun hθ K hK x) = θ x := by
  ext e
  rw [MvPowerSeries.coeff_map]
  rfl

def tayFiniteField_restrict (hθ : IsTayMap p j b s θ) (K : Subfield k') (hK : j.fieldRange ≤ K) :
    MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) K where
  toFun := tayFiniteField_fun hθ K hK
  map_one' := tayFiniteField_map_subtype_injective K (by rw [tayFiniteField_map_fun, map_one, map_one])
  map_mul' x y := tayFiniteField_map_subtype_injective K (by
    rw [map_mul, tayFiniteField_map_fun, tayFiniteField_map_fun, tayFiniteField_map_fun, map_mul])
  map_zero' := tayFiniteField_map_subtype_injective K (by rw [tayFiniteField_map_fun, map_zero, map_zero])
  map_add' x y := tayFiniteField_map_subtype_injective K (by
    rw [map_add, tayFiniteField_map_fun, tayFiniteField_map_fun, tayFiniteField_map_fun, map_add])

omit [Fact p.Prime] [CharP k p] in
theorem tayFiniteField_map_subtype_restrict (hθ : IsTayMap p j b s θ) (K : Subfield k')
    (hK : j.fieldRange ≤ K) (x : MvPowerSeries ζ k) :
    MvPowerSeries.map K.subtype (tayFiniteField_restrict hθ K hK x) = θ x :=
  tayFiniteField_map_fun hθ K hK x

omit [CharP k p] in

theorem tayFiniteField_isTayMap_restrict (hθ : IsTayMap p j b s θ) (K : Subfield k')
    (hK : j.fieldRange ≤ K) :
    IsTayMap p (j.codRestrict K fun x => hK ⟨x, rfl⟩) b s (tayFiniteField_restrict hθ K hK) where
  isPBasis := hθ.isPBasis
  isPIndependent_compl := tayFiniteField_isPIndependent_of_injective K.subtype K.subtype_injective
    hθ.isPIndependent_compl
  apply_X z := tayFiniteField_map_subtype_injective K (by
    rw [tayFiniteField_map_subtype_restrict, hθ.apply_X, MvPowerSeries.map_X])
  exists_taylor := by
    obtain ⟨T, hT, hθC⟩ := hθ.exists_taylor
    refine ⟨T, hT, fun c => tayFiniteField_map_subtype_injective K ?_⟩
    rw [tayFiniteField_map_subtype_restrict, hθC, MvPowerSeries.map_map]
    rfl

end Coefficients

section PBasisChoice

variable {Kf : Type*} [Field Kf] [CharP Kf p]

omit [Fintype ζ] in

theorem tayFiniteField_map_mem_of_pBasis {β : Type*} (jj : k →+* Kf) {b : β → k} (hb : IsPBasis p b)
    (W : Subfield Kf) (hpow : ∀ y : Kf, y ^ p ∈ W) (hbW : ∀ i, jj (b i) ∈ W) (x : k) :
    jj x ∈ W := by
  classical
  obtain ⟨a, -, rfl⟩ := hb.isPGenerating x
  unfold PBasis.combination PBasis.monomial
  rw [map_finsuppSum]
  refine Subfield.sum_mem _ fun μ _ => ?_
  show jj (a μ ^ p * μ.prod fun i n => b i ^ n) ∈ W
  rw [map_mul, map_pow, map_finsuppProd]
  refine W.mul_mem (hpow _) (Subfield.prod_mem _ fun i _ => ?_)
  show jj (b i ^ μ i) ∈ W
  rw [map_pow]
  exact W.pow_mem (hbW i) _

omit [Fintype ζ] in

theorem tayFiniteField_exists_pBasis_union {β : Type*} (jj : k →+* Kf) {b : β → k} (hb : IsPBasis p b)
    (s : Set β) [Fintype s] (P0 : Set Kf)
    (hP0 : ∀ i, i ∉ s → jj (b i) ∈ P0)
    (hind : IsPIndependent p (Subtype.val : P0 → Kf)) (A : Finset Kf)
    (hgen : Subfield.closure (Set.range jj ∪ (A : Set Kf)) = ⊤) :
    ∃ B' : Finset Kf, Disjoint (B' : Set Kf) P0 ∧
      IsPBasis p (Subtype.val : ↥(P0 ∪ (B' : Set Kf)) → Kf) := by
  classical
  let Cands : Finset Kf := (s.toFinset.image fun i => jj (b i)) ∪ A
  let good : Finset (Finset Kf) := Cands.powerset.filter fun S =>
    IsPIndependent p (Subtype.val : ↥(P0 ∪ (S : Set Kf)) → Kf)
  have hcongr : ∀ {T T' : Set Kf}, T = T' → IsPIndependent p (Subtype.val : T → Kf) →
      IsPIndependent p (Subtype.val : T' → Kf) := by
    rintro T T' rfl h
    exact h
  have hne : good.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, hcongr (by simp) hind⟩⟩
  obtain ⟨S, hS, hSmax⟩ := good.exists_max_image Finset.card hne
  obtain ⟨hSC, hQind⟩ := Finset.mem_filter.mp hS
  set Q : Set Kf := P0 ∪ (S : Set Kf) with hQ
  have hcand : ∀ x ∈ Cands, x ∈ PBasis.combSubfield (p := p) (Subtype.val : Q → Kf) := by
    intro x hx
    by_contra hxn
    have hxQ : x ∉ Q := fun h => hxn (PBasis.mem_combinations (⟨x, h⟩ : Q))
    have hxS : x ∉ S := fun h => hxQ (Or.inr h)
    have hins := PBasis.isPIndependent_insert hQind hxn
    have hgood : insert x S ∈ good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_iff.mpr ⟨hx, Finset.mem_powerset.mp hSC⟩), ?_⟩
      have he : P0 ∪ ((insert x S : Finset Kf) : Set Kf) = insert x Q := by
        rw [Finset.coe_insert, hQ]
        ext y
        simp only [Set.mem_union, Set.mem_insert_iff]
        tauto
      exact hcongr he.symm hins
    have := hSmax _ hgood
    rw [Finset.card_insert_of_notMem hxS] at this
    omega
  have hpowQ : ∀ y : Kf, y ^ p ∈ PBasis.combSubfield (p := p) (Subtype.val : Q → Kf) :=
    fun y => PBasis.pow_mem y
  have hbQ : ∀ i, jj (b i) ∈ PBasis.combSubfield (p := p) (Subtype.val : Q → Kf) := by
    intro i
    by_cases hi : i ∈ s
    · exact hcand _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hi)))
    · exact PBasis.mem_combinations (⟨jj (b i), Or.inl (hP0 i hi)⟩ : Q)
  have hall : ∀ y : Kf, y ∈ PBasis.combSubfield (p := p) (Subtype.val : Q → Kf) := by
    have hle : Subfield.closure (Set.range jj ∪ (A : Set Kf)) ≤
        PBasis.combSubfield (p := p) (Subtype.val : Q → Kf) := by
      rw [Subfield.closure_le]
      rintro _ (⟨x, rfl⟩ | hxA)
      · exact tayFiniteField_map_mem_of_pBasis jj hb _ hpowQ hbQ x
      · exact hcand _ (Finset.mem_union_right _ hxA)
    intro y
    exact hle (hgen ▸ Subfield.mem_top y)
  refine ⟨S.filter (· ∉ P0), ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro y hy
    exact (Finset.mem_filter.mp hy).2
  · have he : P0 ∪ ((S.filter (· ∉ P0) : Finset Kf) : Set Kf) = Q := by
      ext y
      simp only [Set.mem_union, Finset.coe_filter, Set.mem_ofPred_eq, hQ, Finset.mem_coe]
      tauto
    rw [he]
    exact ⟨hQind, fun y => hall y⟩

omit [Fintype ζ] [CharP k p] in

theorem tayFiniteField_isPIndependent_comp {R κ κ' : Type*} [CommRing R] {b : κ → R}
    (hb : IsPIndependent p b) {f : κ' → κ} (hf : Function.Injective f) :
    IsPIndependent p (b ∘ f) := by
  classical
  intro a ha h0
  have hinj : Function.Injective (Finsupp.mapDomain f : (κ' →₀ ℕ) → (κ →₀ ℕ)) :=
    Finsupp.mapDomain_injective hf
  have h := hb (a.mapDomain (Finsupp.mapDomain f)) (fun μ hμ i => ?_)
    (by rw [PBasis.combination_mapDomain hf, h0])
  · have : a.mapDomain (Finsupp.mapDomain f) = (0 : (κ' →₀ ℕ) →₀ R).mapDomain
        (Finsupp.mapDomain f) := by rw [h, Finsupp.mapDomain_zero]
    exact Finsupp.mapDomain_injective hinj this
  · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ)
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      rw [Finsupp.mapDomain_apply_of_injective hf]
      exact ha ν hν j
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hi]
      exact (Fact.out : p.Prime).pos

omit [Fintype ζ] [CharP k p] in

theorem tayFiniteField_isPBasis_comp_equiv {R κ κ' : Type*} [CommRing R] {b : κ → R}
    (hb : IsPBasis p b) (e : κ' ≃ κ) : IsPBasis p (b ∘ e) := by
  classical
  refine ⟨tayFiniteField_isPIndependent_comp hb.isPIndependent e.injective, fun x => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hb.isPGenerating x
  refine ⟨a.mapDomain (Finsupp.mapDomain e.symm), fun μ hμ i => ?_, ?_⟩
  · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ)
    rw [show i = e.symm (e i) by simp, Finsupp.mapDomain_apply_of_injective e.symm.injective]
    exact ha ν hν (e i)
  · rw [← PBasis.combination_mapDomain e.injective, Finsupp.mapDomain_comp.symm]
    congr 1
    have : (Finsupp.mapDomain e ∘ Finsupp.mapDomain e.symm : (κ →₀ ℕ) → (κ →₀ ℕ)) = id := by
      funext μ
      rw [Function.comp_apply, ← Finsupp.mapDomain_comp]
      simp
    rw [this, Finsupp.mapDomain_id]

omit [Fintype ζ] [CharP k p] in

theorem tayFiniteField_injective_of_isPIndependent {R κ : Type*} [CommRing R] [Nontrivial R] [CharP R p]
    {b : κ → R}
    (hb : IsPIndependent p b) : Function.Injective b := by
  classical
  intro i i' hii
  by_contra hne
  have hp := (Fact.out : p.Prime)
  let a : (κ →₀ ℕ) →₀ R := Finsupp.single (Finsupp.single i 1) 1 - Finsupp.single (Finsupp.single i' 1) 1
  have hsi : Finsupp.single i 1 ≠ Finsupp.single i' 1 := fun h =>
    hne (Finsupp.single_left_injective one_ne_zero h)
  have h := hb a (fun μ hμ j => ?_) ?_
  · have := congrArg (fun f => f (Finsupp.single i 1)) h
    simp [a, hsi] at this
  · rcases Finset.mem_union.mp (Finsupp.support_sub hμ) with h1 | h1 <;>
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1), Finsupp.single_apply]
      split_ifs
      · exact hp.one_lt
      · exact hp.pos
  · unfold PBasis.combination
    rw [Finsupp.sum_sub_index (fun μ c c' => by rw [sub_pow_char]; ring),
      Finsupp.sum_single_index (by simp [zero_pow hp.ne_zero]),
      Finsupp.sum_single_index (by simp [zero_pow hp.ne_zero])]
    simp [PBasis.monomial, Finsupp.prod_single_index, hii]

omit [Fintype ζ] [CharP k p] in

theorem tayFiniteField_subset_of_isPBasis {P Q : Set Kf} (hQP : Q ⊆ P)
    (hP : IsPBasis p (Subtype.val : P → Kf)) (hQ : IsPGenerating p (Subtype.val : Q → Kf)) :
    P ⊆ Q := by
  classical
  have hp := (Fact.out : p.Prime)
  intro x hxP
  by_contra hxQ
  obtain ⟨a, ha, hax⟩ := hQ x
  let incl : Q → P := fun q => ⟨q, hQP q.2⟩
  have hinj : Function.Injective incl := fun q q' h => Subtype.ext (by
    have := congrArg Subtype.val h
    exact this)
  obtain ⟨a0, -, huniq⟩ := hP.existsUnique_combination_pow 1 x
  have e1 := huniq (Finsupp.single (Finsupp.single ⟨x, hxP⟩ 1) 1) ⟨fun μ hμ i => by
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hμ), Finsupp.single_apply, pow_one]
      split_ifs
      · exact hp.one_lt
      · exact hp.pos, by
      unfold PBasis.combination
      rw [Finsupp.sum_single_index (by simp [hp.ne_zero])]
      simp [PBasis.monomial, Finsupp.prod_single_index]⟩
  have e2 := huniq (a.mapDomain (Finsupp.mapDomain incl)) ⟨fun μ hμ i => by
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ)
      rw [pow_one]
      by_cases hi : i ∈ Set.range incl
      · obtain ⟨j, rfl⟩ := hi
        rw [Finsupp.mapDomain_apply_of_injective hinj]
        exact ha ν hν j
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hi]
        exact hp.pos, by
      rw [pow_one, PBasis.combination_mapDomain hinj]
      exact hax⟩
  have hx_notin : Finsupp.single (⟨x, hxP⟩ : P) 1 ∉ Set.range (Finsupp.mapDomain incl) := by
    rintro ⟨ν, hν⟩
    have h1 := congrArg (fun f => f (⟨x, hxP⟩ : P)) hν
    simp only [Finsupp.single_eq_same] at h1
    by_cases hi : (⟨x, hxP⟩ : P) ∈ Set.range incl
    · obtain ⟨q, hq⟩ := hi
      exact hxQ (by rw [show x = ((incl q : P) : Kf) by rw [hq]]; exact q.2)
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hi] at h1
      exact one_ne_zero h1.symm
  have := congrArg (fun f => f (Finsupp.single (⟨x, hxP⟩ : P) 1)) (e1.trans e2.symm)
  simp only [Finsupp.single_eq_same] at this
  rw [Finsupp.mapDomain_of_notMem_range _ _ hx_notin] at this
  exact one_ne_zero this

theorem tayFiniteField_exists_subfield {Kf : Type u} [Field Kf] [CharP Kf p] {β : Type*} (jj : k →+* Kf)
    {b : β → k} (hb : IsPBasis p b) (s : Set β) [Fintype s]
    (hind : IsPIndependent p (fun i : {i // i ∉ s} => jj (b i))) (A : Finset Kf)
    (hgen : Subfield.closure (Set.range jj ∪ (A : Set Kf)) = ⊤) :
    ∃ (e : ℕ) (B' : Fin e → Kf) (k₃ : Subfield Kf) (hj : ∀ x, jj x ∈ k₃)
      (hB : ∀ m, B' m ∈ k₃),
      IsPBasis p (Sum.elim (fun i : {i // i ∉ s} => (⟨jj (b i), hj _⟩ : k₃))
        (fun m => (⟨B' m, hB m⟩ : k₃))) ∧
      Subfield.closure (Set.range (fun x => (⟨jj x, hj x⟩ : k₃)) ∪
        Set.range (fun m => (⟨B' m, hB m⟩ : k₃))) = ⊤ ∧
      IsPSeparable p k₃.subtype := by
  classical
  have hp := (Fact.out : p.Prime)
  set f0 : {i // i ∉ s} → Kf := fun i => jj (b i) with hf0
  have hf0inj : Function.Injective f0 := tayFiniteField_injective_of_isPIndependent hind
  set P0 : Set Kf := Set.range f0 with hP0
  have hP0ind : IsPIndependent p (Subtype.val : P0 → Kf) :=
    IsPIndependent.comp_equiv (Equiv.ofInjective f0 hf0inj) (by
      convert hind using 1
      funext i
      simp)
  obtain ⟨B's, hdisj, hQ⟩ := tayFiniteField_exists_pBasis_union jj hb s P0 (fun i hi => ⟨⟨i, hi⟩, rfl⟩)
    hP0ind A hgen
  set Q : Set Kf := P0 ∪ (B's : Set Kf) with hQdef
  let e := B's.card
  let B' : Fin e → Kf := fun m => (B's.equivFin.symm m : Kf)
  have hrangeB' : Set.range B' = (B's : Set Kf) := by
    ext y
    constructor
    · rintro ⟨m, rfl⟩
      exact (B's.equivFin.symm m).2
    · intro hy
      exact ⟨B's.equivFin ⟨y, hy⟩, by simp [B']⟩
  set k₃ : Subfield Kf := Subfield.closure (Set.range jj ∪ Set.range B') with hk₃
  have hj : ∀ x, jj x ∈ k₃ := fun x => Subfield.subset_closure (Or.inl ⟨x, rfl⟩)
  have hB : ∀ m, B' m ∈ k₃ := fun m => Subfield.subset_closure (Or.inr ⟨m, rfl⟩)
  have hQk : ∀ q ∈ Q, q ∈ k₃ := by
    rintro q (⟨i, rfl⟩ | hq)
    · exact hj _
    · rw [← hrangeB'] at hq
      obtain ⟨m, rfl⟩ := hq
      exact hB m

  have hadj : IntermediateField.adjoin k₃ (A : Set Kf) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hle : Subfield.closure (Set.range jj ∪ (A : Set Kf)) ≤
        (IntermediateField.adjoin k₃ (A : Set Kf)).toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨x, rfl⟩ | hxA)
      · exact (IntermediateField.adjoin k₃ (A : Set Kf)).algebraMap_mem ⟨jj x, hj x⟩
      · exact IntermediateField.subset_adjoin _ _ hxA
    exact hle (hgen ▸ Subfield.mem_top y)
  have hfg : (⊤ : IntermediateField k₃ Kf).FG := ⟨A, hadj⟩
  have hpowtop : IntermediateField.adjoin k₃ (Set.range fun x : Kf => x ^ p) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have := tayFiniteField_map_mem_of_pBasis (p := p) (RingHom.id Kf) hQ
      (IntermediateField.adjoin k₃ (Set.range fun x : Kf => x ^ p)).toSubfield
      (fun z => IntermediateField.subset_adjoin _ _ ⟨z, rfl⟩)
      (fun q => (IntermediateField.adjoin k₃ _).algebraMap_mem ⟨q, hQk q q.2⟩) y
    exact this
  have hcharp : CharP k₃ p := inferInstance
  obtain ⟨-, hsep⟩ := finite_isSeparable_of_adjoin_pow_eq_top (p := p) hfg hpowtop

  set Q3 : Set k₃ := {y | (y : Kf) ∈ Q} with hQ3
  let g3 : Q3 → Q := fun y => ⟨(y : k₃), y.2⟩
  have hg3 : Function.Injective g3 := fun y y' h => by
    have := congrArg (fun z : Q => (z : Kf)) h
    exact Subtype.ext (Subtype.ext this)
  have hQ3img : IsPIndependent p (fun y : Q3 => ((y : k₃) : Kf)) :=
    tayFiniteField_isPIndependent_comp hQ.isPIndependent hg3
  have hQ3ind : IsPIndependent p (Subtype.val : Q3 → k₃) :=
    tayFiniteField_isPIndependent_of_injective k₃.subtype k₃.subtype_injective hQ3img
  obtain ⟨Pk, hQ3Pk, hPk⟩ := PBasis.exists_isPBasis_superset (p := p) hQ3ind
  have hPkKf : IsPBasis p (fun y : Pk => algebraMap k₃ Kf y) :=
    hPk.algebraMap_of_isSeparable
  set PK : Set Kf := (fun y : k₃ => (y : Kf)) '' Pk with hPK
  let ePK : Pk ≃ PK := Equiv.Set.image (fun y : k₃ => (y : Kf)) Pk k₃.subtype_injective
  have hPKbasis : IsPBasis p (Subtype.val : PK → Kf) := by
    have := tayFiniteField_isPBasis_comp_equiv hPkKf ePK.symm
    convert this using 1
    funext z
    obtain ⟨y, rfl⟩ := ePK.surjective z
    simp only [Function.comp_apply, Equiv.symm_apply_apply, ePK]
    rfl
  have hQPK : Q ⊆ PK := fun q hq => ⟨⟨q, hQk q hq⟩, hQ3Pk hq, rfl⟩
  have hPKQ := tayFiniteField_subset_of_isPBasis hQPK hPKbasis hQ.isPGenerating
  have hPkQ3 : Pk = Q3 := by
    refine le_antisymm (fun y hy => hPKQ ⟨y, hy, rfl⟩) hQ3Pk
  subst hPkQ3
  have hB'mem : ∀ m, B' m ∈ (B's : Set Kf) := fun m => (B's.equivFin.symm m).2
  have hB'inj : Function.Injective B' := fun m m' h =>
    B's.equivFin.symm.injective (Subtype.ext h)
  refine ⟨e, B', k₃, hj, hB, ?_, ?_, ?_⟩
  · let F : {i // i ∉ s} ⊕ Fin e → k₃ :=
      Sum.elim (fun i => ⟨jj (b i), hj _⟩) (fun m => ⟨B' m, hB m⟩)
    have hFQ3 : ∀ x, F x ∈ Q3 := by
      rintro (i | m)
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr (hB'mem m)
    have hFinj : Function.Injective F := by
      rintro (i | m) (i' | m') h
      · exact congrArg Sum.inl (hf0inj (congrArg Subtype.val h))
      · exfalso
        have h' : jj (b i) = B' m' := congrArg Subtype.val h
        exact Set.disjoint_left.mp hdisj (hB'mem m') (h' ▸ ⟨i, rfl⟩)
      · exfalso
        have h' : B' m = jj (b i') := congrArg Subtype.val h
        exact Set.disjoint_left.mp hdisj (hB'mem m) (h'.symm ▸ ⟨i', rfl⟩)
      · refine congrArg Sum.inr (hB'inj ?_)
        have h' := congrArg Subtype.val h
        exact h'
    have hFsurj : ∀ y ∈ Q3, ∃ x, F x = y := by
      intro y hy
      rcases hy with ⟨i, hi⟩ | hy
      · exact ⟨Sum.inl i, Subtype.ext hi⟩
      · rw [← hrangeB'] at hy
        obtain ⟨m, hm⟩ := hy
        exact ⟨Sum.inr m, Subtype.ext hm⟩
    let eF : ({i // i ∉ s} ⊕ Fin e) ≃ Q3 :=
      Equiv.ofBijective (fun x => ⟨F x, hFQ3 x⟩) ⟨fun x x' h => hFinj (congrArg Subtype.val h),
        fun y => by
          obtain ⟨x, hx⟩ := hFsurj y y.2
          exact ⟨x, Subtype.ext hx⟩⟩
    have := tayFiniteField_isPBasis_comp_equiv hPk eF
    convert this using 1
    funext x
    rfl
  · rw [eq_top_iff]
    intro y _
    set S' : Set k₃ := Set.range (fun x => (⟨jj x, hj x⟩ : k₃)) ∪
      Set.range (fun m => (⟨B' m, hB m⟩ : k₃)) with hS'
    have himg : k₃.subtype '' S' = Set.range jj ∪ Set.range B' := by
      ext z
      constructor
      · rintro ⟨w, (⟨x, rfl⟩ | ⟨m, rfl⟩), rfl⟩
        · exact Or.inl ⟨x, rfl⟩
        · exact Or.inr ⟨m, rfl⟩
      · rintro (⟨x, rfl⟩ | ⟨m, rfl⟩)
        · exact ⟨_, Or.inl ⟨x, rfl⟩, rfl⟩
        · exact ⟨_, Or.inr ⟨m, rfl⟩, rfl⟩
    have hmap : (Subfield.closure S').map k₃.subtype = k₃ := by
      rw [RingHom.map_field_closure, himg]
    have hy : (y : Kf) ∈ (Subfield.closure S').map k₃.subtype := by
      rw [hmap]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := Subfield.mem_map.mp hy
    have hzy' : z = y := Subtype.ext hzy
    rw [← hzy']
    exact hz
  · exact (isPSeparable_iff_exists_isPBasis (p := p) k₃.subtype).mpr ⟨Q3, hPk, hQ3img⟩

end PBasisChoice

section Descent

variable {V : Type*} [Fintype V] [DecidableEq V] {k' : Type u} [Field k']

omit [Fact p.Prime] in

theorem tayFiniteField_admissible_raise (G : MonicSystem (MvPowerSeries V k') ι)
    {c : ι → MvPowerSeries V k'} {v : Centre V k'} (hv : G.Admissible c v) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    G.Admissible c ⟨v.Y, fun t => max (v.w t) ε, v.isParameters, fun _ => hε.trans (le_max_right _ _)⟩ := by
  refine ⟨fun t => max_le (hv.1 t) hε1, fun i l hl hlμ => ?_⟩
  refine (Ideal.span_mono ?_) (hv.2 i l hl hlμ)
  rintro _ ⟨e, he, rfl⟩
  refine ⟨e, he.trans ?_, rfl⟩
  unfold exponentWeight
  exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)

theorem tayFiniteField_psi_raise_le {N : ℕ} (g : Gauge N) (w : V → ℝ) (hw : ∀ t, 0 ≤ w t) {ε : ℝ}
    (hε : 0 ≤ ε) : g.psi (fun t => max (w t) ε) ≤ g.psi w + ε * ∑ i, g.c i := by
  classical
  have hcsum : 0 ≤ ∑ i, g.c i := Finset.sum_nonneg fun i _ => (g.pos i).le
  refine Real.iSup_le (fun κ => ?_) (add_nonneg (g.psi_nonneg hw) (mul_nonneg hε hcsum))
  have h1 : ∑ t, g.c (κ t) * max (w t) ε ≤ ∑ t, g.c (κ t) * w t + ε * ∑ t, g.c (κ t) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [mul_comm ε, ← mul_add]
    exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right hε)
      (le_add_of_nonneg_left (hw t))) (g.pos _).le
  have h2 : ∑ t, g.c (κ t) ≤ ∑ i, g.c i := by
    rw [← Finset.sum_map Finset.univ κ g.c]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => (g.pos i).le
  calc ∑ t, g.c (κ t) * max (w t) ε ≤ ∑ t, g.c (κ t) * w t + ε * ∑ t, g.c (κ t) := h1
    _ ≤ g.psi w + ε * ∑ i, g.c i :=
      add_le_add (g.sum_le_psi w κ) (mul_le_mul_of_nonneg_left h2 hε)

theorem tayFiniteField_exists_finset [Finite ι] (K0 : Subfield k') (G : MonicSystem (MvPowerSeries V K0) ι)
    {N : ℕ} (g : Gauge N) {c₀ : ℝ≥0∞}
    (hlt : (G.map (MvPowerSeries.map K0.subtype)).inv g < c₀) :
    ∃ (A : Finset k') (hA : K0 ≤ Subfield.closure ((K0 : Set k') ∪ (A : Set k'))),
      (G.map (MvPowerSeries.map (Subfield.inclusion hA))).inv g < c₀ := by
  classical
  obtain ⟨c, v, hadm, hψ⟩ : ∃ (c : ι → MvPowerSeries V k') (v : Centre V k'),
      (G.map (MvPowerSeries.map K0.subtype)).Admissible c v ∧
        ENNReal.ofReal (g.psi v.w) < c₀ := by
    unfold MonicSystem.inv at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨c, v, h, hlt⟩ := hlt
    exact ⟨c, v, h, hlt⟩
  set Cs := ∑ i, g.c i with hCs_def
  have hCs : 0 ≤ Cs := Finset.sum_nonneg fun i _ => (g.pos i).le
  have hψ0 := g.psi_nonneg v.nonneg
  obtain ⟨ε, hε0, hε1, hεψ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ENNReal.ofReal (g.psi v.w + ε * Cs) < c₀ := by
    by_cases htop : c₀ = ⊤
    · exact ⟨1, one_pos, le_rfl, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hr : g.psi v.w < c₀.toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal hψ0 htop).mp hψ
      set d := c₀.toReal - g.psi v.w with hd
      have hd0 : 0 < d := by linarith
      refine ⟨min 1 (d / (2 * (Cs + 1))), lt_min one_pos (div_pos hd0 (by positivity)),
        min_le_left _ _, ?_⟩
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop]
      have h1 : min 1 (d / (2 * (Cs + 1))) * Cs ≤ d / (2 * (Cs + 1)) * Cs :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hCs
      have h2 : d / (2 * (Cs + 1)) * Cs ≤ d / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
  set w' : V → ℝ := fun t => max (v.w t) ε with hw'
  let v' : Centre V k' := ⟨v.Y, w', v.isParameters, fun _ => hε0.le.trans (le_max_right _ _)⟩
  have hadm' : (G.map (MvPowerSeries.map K0.subtype)).Admissible c v' :=
    tayFiniteField_admissible_raise _ hadm hε0.le hε1
  have hψ' : ENNReal.ofReal (g.psi w') < c₀ :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (tayFiniteField_psi_raise_le g v.w v.nonneg hε0.le)) hεψ
  obtain ⟨ρ, hρ0, hρ⟩ := jets_exists_point G c v.Y v.isParameters
  have hJ : JetAdmissible G ρ w' := (hρ v' rfl).mp hadm'
  set M := G.deg with hM
  let Bs : Set (V →₀ ℕ) := Set.Icc 0 (Finsupp.equivFunOnFinite.symm fun _ => ⌈(M : ℝ) / ε⌉₊)
  have hBs : Bs.Finite := Set.finite_Icc _ _
  have hbmem : ∀ e : V →₀ ℕ, exponentWeight w' e < M → e ∈ Bs := by
    intro e he
    refine ⟨zero_le, ?_⟩
    rw [Finsupp.le_def]
    intro t
    have hterm : (e t : ℝ) * ε ≤ exponentWeight w' e := by
      unfold exponentWeight
      calc (e t : ℝ) * ε ≤ (e t : ℝ) * w' t :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
        _ ≤ ∑ t', (e t' : ℝ) * w' t' :=
            Finset.single_le_sum (f := fun t' => (e t' : ℝ) * w' t')
              (fun t' _ => mul_nonneg (Nat.cast_nonneg _) (hε0.le.trans (le_max_right _ _)))
              (Finset.mem_univ t)
    have hlt' : (e t : ℝ) < M / ε := by
      rw [lt_div_iff₀ hε0]
      linarith
    have := (Nat.lt_ceil.mpr hlt').le
    simpa using this
  let Eqs : Set (JetRing V ι K0) := {jetDetEquation} ∪
    ⋃ (i : ι) (l ∈ Finset.Icc 1 M) (e ∈ Bs), {jetEquation G i l e}
  have hEqs : Eqs.Finite := by
    refine Set.finite_singleton _ |>.union ?_
    refine Set.finite_iUnion fun i => ?_
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun l _ => ?_
    exact hBs.biUnion fun e _ => Set.finite_singleton _
  let Vars : Set (JetVar V ι) := ⋃ P ∈ Eqs, (P.vars : Set (JetVar V ι))
  have hVars : Vars.Finite := hEqs.biUnion fun P _ => Finset.finite_toSet _
  let A : Finset k' := hVars.toFinset.image fun x => ρ (MvPolynomial.X x)
  have hA : K0 ≤ Subfield.closure ((K0 : Set k') ∪ (A : Set k')) :=
    fun x hx => Subfield.subset_closure (Or.inl hx)
  set L := Subfield.closure ((K0 : Set k') ∪ (A : Set k')) with hL
  let _ : Algebra K0 L := (Subfield.inclusion hA).toAlgebra
  have hvalmem : ∀ x ∈ Vars, ρ (MvPolynomial.X x) ∈ L := fun x hx =>
    Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (hVars.mem_toFinset.mpr hx))))
  let vals : JetVar V ι → L := fun x =>
    if hx : x ∈ Vars then ⟨ρ (MvPolynomial.X x), hvalmem x hx⟩ else 0
  let ρL : JetRing V ι K0 →ₐ[K0] L := MvPolynomial.aeval vals
  have hagree : ∀ P ∈ Eqs, L.subtype (ρL P) = ρ P := by
    intro P hP
    have hvars : ∀ x ∈ P.vars, x ∈ Vars := fun x hx => Set.mem_biUnion hP hx
    rw [MvPolynomial.map_aeval, MvPolynomial.coe_eval₂Hom]
    conv_rhs => rw [MvPolynomial.aeval_unique ρ, MvPolynomial.aeval_def]
    have hf : L.subtype.comp (algebraMap K0 L) = algebraMap K0 k' := RingHom.ext fun _ => rfl
    rw [hf]
    apply MvPolynomial.eval₂_congr
    intro i c hi hc
    have hiv : i ∈ Vars := hvars i ((MvPolynomial.mem_vars_iff_mem_support i).2
      ⟨c, MvPolynomial.mem_support_iff.2 hc, hi⟩)
    simp [vals, hiv]
  have hρL0 : ρL jetDetEquation = 0 := by
    apply L.subtype_injective
    rw [hagree _ (Or.inl rfl), hρ0, map_zero]
  have hJL : JetAdmissible G ρL w' := by
    refine ⟨hJ.1, fun i l e hl hlμ he => ?_⟩
    have hmem : jetEquation G i l e ∈ Eqs := by
      refine Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨l, Finset.mem_Icc.mpr ⟨hl, hlμ⟩,
        Set.mem_iUnion₂.mpr ⟨e, hbmem e (lt_of_lt_of_le he (by exact_mod_cast hlμ)), rfl⟩⟩⟩)
    apply L.subtype_injective
    rw [hagree _ hmem, hJ.2 i l e hl hlμ he, map_zero]
  obtain ⟨cL, YL, hYL, hLadm⟩ := jets_exists_pair G ρL hρL0
  let vL : Centre V L := ⟨YL, w', hYL, v'.nonneg⟩
  have hadmL := (hLadm vL rfl).mpr hJL
  exact ⟨A, hA, lt_of_le_of_lt (MonicSystem.inv_le _ g hadmL) hψ'⟩

end Descent

section Final

theorem tayFiniteField_main (F : MonicSystem (MvPowerSeries ζ k) ι) [NeZero N] [Finite ι]
    {β σ' : Type*} {k' : Type u} [Field k']
    [CharP k' p] {j : k →+* k'} {b : β → k} {s : Set β} [Fintype s] [Fintype σ']
    {θ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) k'} (hθ : IsTayMap p j b s θ)
    (g : Gauge N) (hg : g.Good p) (hcard : Fintype.card (ζ ⊕ (s ⊕ σ')) + 1 ≤ N)
    {c₀ : ℝ≥0∞} (hlt : (F.map θ).inv g < c₀) :
    ∃ (K : Type u) (_ : Field K) (_ : CharP K p) (j₃ : k →+* K) (e : ℕ) (B' : Fin e → K)
      (θ₃ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) K),
      IsTayMap p j₃ b s θ₃ ∧
      IsPBasis p (Sum.elim (fun i : {i // i ∉ s} => j₃ (b i)) B') ∧
      Subfield.closure (Set.range j₃ ∪ Set.range B') = ⊤ ∧
      (F.map θ₃).inv g < c₀ := by
  classical
  set K0 : Subfield k' := j.fieldRange with hK0
  set θL := tayFiniteField_restrict hθ K0 le_rfl with hθL
  have hθLtay := tayFiniteField_isTayMap_restrict hθ K0 le_rfl
  set G := F.map θL with hG
  have hθeq : (MvPowerSeries.map K0.subtype).comp θL = θ :=
    RingHom.ext fun x => tayFiniteField_map_subtype_restrict hθ K0 le_rfl x
  have hlt' : (G.map (MvPowerSeries.map K0.subtype)).inv g < c₀ := by
    rw [hG, map_map, hθeq]
    exact hlt
  obtain ⟨A, hA, hltA⟩ := tayFiniteField_exists_finset K0 G g hlt'
  set L := Subfield.closure ((K0 : Set k') ∪ (A : Set k')) with hL
  let jj : k →+* L := (Subfield.inclusion hA).comp j.rangeRestrictField
  have hind : IsPIndependent p (fun i : {i // i ∉ s} => jj (b i)) :=
    tayFiniteField_isPIndependent_of_injective L.subtype L.subtype_injective hθ.isPIndependent_compl
  let A' : Finset L := A.subtype (· ∈ L)
  have hgen : Subfield.closure (Set.range jj ∪ (A' : Set L)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have himg : L.subtype '' (Set.range jj ∪ (A' : Set L)) = (K0 : Set k') ∪ (A : Set k') := by
      ext z
      constructor
      · rintro ⟨w, (⟨x, rfl⟩ | hw), rfl⟩
        · exact Or.inl ⟨x, rfl⟩
        · exact Or.inr (by simpa [A'] using hw)
      · rintro (⟨x, rfl⟩ | hz)
        · exact ⟨jj x, Or.inl ⟨x, rfl⟩, rfl⟩
        · exact ⟨⟨z, Subfield.subset_closure (Or.inr hz)⟩, Or.inr (by simpa [A'] using hz), rfl⟩
    have hmap : (Subfield.closure (Set.range jj ∪ (A' : Set L))).map L.subtype = L := by
      rw [RingHom.map_field_closure, himg]
    have hy : (y : k') ∈ (Subfield.closure (Set.range jj ∪ (A' : Set L))).map L.subtype := by
      rw [hmap]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := Subfield.mem_map.mp hy
    rw [← Subtype.ext hzy]
    exact hz
  obtain ⟨e, B', k₃, hj3, hB3, hbasis, hclos, hsep⟩ :=
    tayFiniteField_exists_subfield jj hθ.isPBasis s hind A' hgen
  let j₃ : k →+* k₃ := jj.codRestrict k₃ hj3
  let B'' : Fin e → k₃ := fun m => ⟨B' m, hB3 m⟩
  have hψmem : ∀ x : K0, Subfield.inclusion hA x ∈ k₃ := by
    rintro ⟨x, y, rfl⟩
    exact hj3 y
  let ψ : K0 →+* k₃ := (Subfield.inclusion hA).codRestrict k₃ hψmem
  let θ₃ := (MvPowerSeries.map (σ := ζ ⊕ (s ⊕ σ')) ψ).comp θL
  obtain ⟨T, hT, hθC⟩ := hθLtay.exists_taylor
  have htay : IsTayMap p j₃ b s θ₃ :=
    { isPBasis := hθ.isPBasis
      isPIndependent_compl := tayFiniteField_isPIndependent_of_injective (L.subtype.comp k₃.subtype)
        (L.subtype_injective.comp k₃.subtype_injective) hθ.isPIndependent_compl
      apply_X := fun z => by
        show MvPowerSeries.map ψ (θL (MvPowerSeries.X z)) = _
        rw [hθLtay.apply_X, MvPowerSeries.map_X]
      exists_taylor := ⟨T, hT, fun c => by
        show MvPowerSeries.map ψ (θL (MvPowerSeries.C c)) = _
        rw [hθC, MvPowerSeries.map_map]
        congr 1⟩ }
  refine ⟨k₃, inferInstance, inferInstance, j₃, e, B'', θ₃, htay, hbasis, hclos, ?_⟩
  have hcomp : (MvPowerSeries.map (σ := ζ ⊕ (s ⊕ σ')) k₃.subtype).comp θ₃ =
      (MvPowerSeries.map (Subfield.inclusion hA)).comp θL := by
    ext1 x
    simp only [θ₃, RingHom.comp_apply, MvPowerSeries.map_map]
    rfl
  have hsepinv := (F.map θ₃).inv_map_of_isPSeparable g hg (by omega) k₃.subtype hsep
  rw [← hsepinv, map_map, hcomp, ← map_map]
  exact hltA

end Final

theorem riTay_exists_finiteField [NeZero N] [Finite ι] {β σ' : Type*} {k' : Type u} [Field k']
    [CharP k' p] {j : k →+* k'} {b : β → k} {s : Set β} [Fintype s] [Fintype σ']
    {θ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) k'} (hθ : IsTayMap p j b s θ)
    (g : Gauge N) (hg : g.Good p) (hcard : Fintype.card (ζ ⊕ (s ⊕ σ')) + 1 ≤ N)
    {c₀ : ℝ≥0∞} (hlt : (F.map θ).inv g < c₀) :
    ∃ (K : Type u) (_ : Field K) (_ : CharP K p) (j₃ : k →+* K) (e : ℕ) (B' : Fin e → K)
      (θ₃ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) K),
      IsTayMap p j₃ b s θ₃ ∧
      IsPBasis p (Sum.elim (fun i : {i // i ∉ s} => j₃ (b i)) B') ∧
      Subfield.closure (Set.range j₃ ∪ Set.range B') = ⊤ ∧
      (F.map θ₃).inv g < c₀ :=
  tayFiniteField_main F hθ g hg hcard hlt

end MonicSystem

end LargeCharacteristic

end
