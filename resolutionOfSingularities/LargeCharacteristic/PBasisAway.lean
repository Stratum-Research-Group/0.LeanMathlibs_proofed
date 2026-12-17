import LargeCharacteristic.PBasisResidue
import LargeCharacteristic.PBasisFinite

namespace LargeCharacteristic

open Function

section General

variable {R : Type*} [CommRing R] {p : ℕ} {ι ι' : Type*}

theorem PBasis.mapDomain_equiv_symm_cancel (e : ι ≃ ι') (a : (ι' →₀ ℕ) →₀ R) :
    (a.mapDomain (Finsupp.mapDomain e.symm)).mapDomain (Finsupp.mapDomain e) = a := by
  have h : (Finsupp.mapDomain e ∘ Finsupp.mapDomain e.symm : (ι' →₀ ℕ) → (ι' →₀ ℕ)) = id := by
    funext μ
    simp only [comp_apply, ← Finsupp.mapDomain_comp, Equiv.apply_symm_apply, id_eq]
    exact Finsupp.mapDomain_id
  rw [← Finsupp.mapDomain_comp, h, Finsupp.mapDomain_id]

theorem IsPIndependent.comp_equiv_iff (e : ι ≃ ι') {b : ι' → R} :
    IsPIndependent p (b ∘ e) ↔ IsPIndependent p b := by
  refine ⟨IsPIndependent.comp_equiv e, fun h => ?_⟩
  apply IsPIndependent.comp_equiv e.symm
  have : (b ∘ e) ∘ e.symm = b := by funext i; simp
  rwa [this]

theorem IsPGenerating.comp_equiv (e : ι ≃ ι') {b : ι' → R} (h : IsPGenerating p b) :
    IsPGenerating p (b ∘ e) := by
  classical
  intro y
  obtain ⟨a, ha, rfl⟩ := h y
  refine ⟨a.mapDomain (Finsupp.mapDomain e.symm), fun μ hμ => ?_, ?_⟩
  · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ)
    intro i
    have := ha ν hν (e i)
    have h2 : Finsupp.mapDomain e.symm ν i = ν (e i) := by
      conv_lhs => rw [show i = e.symm (e i) by simp]
      exact Finsupp.mapDomain_apply_of_injective e.symm.injective ν (e i)
    rwa [h2]
  · rw [← PBasis.combination_mapDomain e.injective, PBasis.mapDomain_equiv_symm_cancel]

theorem IsPBasis.comp_equiv (e : ι ≃ ι') {b : ι' → R} (h : IsPBasis p b) :
    IsPBasis p (b ∘ e) :=
  ⟨(IsPIndependent.comp_equiv_iff e).mpr h.isPIndependent, h.isPGenerating.comp_equiv e⟩

theorem PBasis.isPIndependent_of_subset (hp : 0 < p) (f : ι → R) {S T : Set ι} (hST : S ⊆ T)
    (h : IsPIndependent p fun i : T => f i) : IsPIndependent p fun i : S => f i := by
  intro a hr h0
  have hinj : Injective (Set.inclusion hST) := Set.inclusion_injective hST
  have h1 := h (a.mapDomain (Finsupp.mapDomain (Set.inclusion hST)))
    (fun μ hμ => by
      classical
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ)
      intro i
      by_cases hi : i ∈ Set.range (Set.inclusion hST)
      · obtain ⟨j, rfl⟩ := hi
        rw [Finsupp.mapDomain_apply_of_injective hinj]
        exact hr ν hν j
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hi]
        exact hp)
    (by rw [PBasis.combination_mapDomain hinj]; exact h0)
  exact Finsupp.mapDomain_injective (Finsupp.mapDomain_injective hinj) (h1.trans (Finsupp.mapDomain_zero).symm)

theorem PBasis.isPIndependent_comp_injective (hp : 0 < p) {b : ι' → R}
    (h : IsPIndependent p b) {f : ι → ι'} (hinj : Injective f) : IsPIndependent p (b ∘ f) := by
  intro a hr h0
  have h1 := h (a.mapDomain (Finsupp.mapDomain f))
    (fun μ hμ => by
      classical
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ)
      intro i
      by_cases hi : i ∈ Set.range f
      · obtain ⟨j, rfl⟩ := hi
        rw [Finsupp.mapDomain_apply_of_injective hinj]
        exact hr ν hν j
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hi]
        exact hp)
    (by rw [PBasis.combination_mapDomain hinj]; exact h0)
  exact Finsupp.mapDomain_injective (Finsupp.mapDomain_injective hinj)
    (h1.trans (Finsupp.mapDomain_zero).symm)

end General

section Map

variable {R S : Type*} [CommRing R] [CommRing S] {p : ℕ} {ι : Type*}

theorem PBasis.map_combination (hp : p ≠ 0) (φ : R →+* S) (b : ι → R) (a : (ι →₀ ℕ) →₀ R) :
    φ (PBasis.combination p b a) =
      PBasis.combination p (φ ∘ b) (a.mapRange φ (map_zero φ)) := by
  unfold PBasis.combination
  rw [Finsupp.sum_mapRange_index (fun μ => by rw [zero_pow hp, zero_mul])]
  simp only [Finsupp.sum, map_sum, map_mul, map_pow, PBasis.map_monomial]

theorem PBasis.isPIndependent_of_injective (hp : p ≠ 0) (φ : R →+* S) (hφ : Injective φ)
    {b : ι → R} (h : IsPIndependent p (φ ∘ b)) : IsPIndependent p b := by
  intro a hr h0
  have h1 := h (a.mapRange φ (map_zero φ)) (fun μ hμ => hr μ (Finsupp.support_mapRange hμ))
    (by rw [← PBasis.map_combination hp, h0, map_zero])
  exact Finsupp.mapRange_injective φ (map_zero φ) hφ (h1.trans Finsupp.mapRange_zero.symm)

variable [Fact p.Prime] [CharP R p]

def PBasis.combSubring (b : ι → R) : Subring R where
  carrier := PBasis.combinations p b
  zero_mem' := (PBasis.combinations p b).zero_mem
  add_mem' := (PBasis.combinations p b).add_mem
  one_mem' := by simpa using PBasis.pow_mem (p := p) (b := b) (1 : R)
  mul_mem' := PBasis.mul_mem
  neg_mem' := fun {x} hx => by
    have hp := (Fact.out : p.Prime)
    have h : -x = (p - 1) • x := by
      rw [nsmul_eq_mul, Nat.cast_sub hp.one_le, CharP.cast_eq_zero, Nat.cast_one, zero_sub,
        neg_one_mul]
    rw [h]
    exact AddSubmonoid.nsmul_mem _ hx _

theorem PBasis.mem_combSubring_iff (b : ι → R) {x : R} :
    x ∈ PBasis.combSubring (p := p) b ↔ x ∈ PBasis.combinations p b := Iff.rfl

theorem PBasis.inv_mem_combSubring (b : ι → R) (u : Rˣ)
    (hu : (u : R) ∈ PBasis.combSubring (p := p) b) :
    ((u⁻¹ : Rˣ) : R) ∈ PBasis.combSubring (p := p) b := by
  have hp := (Fact.out : p.Prime)
  have h : ((u⁻¹ : Rˣ) : R) = (u : R) ^ (p - 1) * ((u⁻¹ : Rˣ) : R) ^ p := by
    have h1 : ((u⁻¹ : Rˣ) : R) ^ p = ((u⁻¹ : Rˣ) : R) ^ (p - 1) * ((u⁻¹ : Rˣ) : R) := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
    rw [h1, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  rw [h]
  exact Subring.mul_mem _ (Subring.pow_mem _ hu _) (PBasis.pow_mem _)

end Map

section Away

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] {ι : Type*} {b : ι → k}
  {C : Type*} [CommRing C] [IsDomain C] [Algebra k C]

omit [Fact p.Prime] [CharP k p] [Algebra k C] in
theorem PBasis.away_charP_fractionRing (K : Type*) [Field K] [CharP K p] [Algebra K C] :
    CharP (FractionRing C) p :=
  charP_of_injective_algebraMap (algebraMap K (FractionRing C)).injective p

theorem PBasis.away_isPGenerating (hb : IsPGenerating p b) (σ : Finset C)
    (hσ : Algebra.adjoin k (σ : Set C) = ⊤) :
    IsPGenerating p (Sum.elim (fun i => algebraMap k (FractionRing C) (b i))
      (fun j : σ => algebraMap C (FractionRing C) j)) := by
  have hp := (Fact.out : p.Prime)
  have := PBasis.away_charP_fractionRing (C := C) (p := p) k
  set F : ι ⊕ σ → FractionRing C := Sum.elim (fun i => algebraMap k (FractionRing C) (b i))
    (fun j : σ => algebraMap C (FractionRing C) j) with hF
  set W := PBasis.combSubfield (p := p) F with hW
  have hFW : ∀ x, F x ∈ W := fun x => PBasis.mem_combinations (b := F) x
  have hk : ∀ c : k, algebraMap k (FractionRing C) c ∈ W := by
    intro c
    obtain ⟨a, -, rfl⟩ := hb c
    rw [PBasis.map_combination hp.ne_zero]
    unfold PBasis.combination
    refine sum_mem fun μ _ => MulMemClass.mul_mem (PBasis.pow_mem _) ?_
    unfold PBasis.monomial
    exact prod_mem fun i _ => _root_.pow_mem (hFW (Sum.inl i)) _
  have hC : ∀ c : C, algebraMap C (FractionRing C) c ∈ W := by
    intro c
    have hc : c ∈ Algebra.adjoin k (σ : Set C) := by rw [hσ]; trivial
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact hFW (Sum.inr ⟨x, hx⟩)
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply]
      exact hk r
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact MulMemClass.mul_mem hx hy
  intro z
  obtain ⟨a, d, -, rfl⟩ := IsFractionRing.div_surjective C z
  exact div_mem (hC a) (hC d)

theorem PBasis.away_exists_fractionRing_isPBasis (hb : IsPBasis p b) (σ : Finset C)
    (hσ : Algebra.adjoin k (σ : Set C) = ⊤) :
    ∃ B₀ : Set ι, Maximal (fun B : Set ι =>
        IsPIndependent p fun i : B => algebraMap k (FractionRing C) (b i)) B₀ ∧
      ∃ (e : ℕ) (s : Fin e → C), IsPBasis p (Sum.elim
        (fun i : B₀ => algebraMap k (FractionRing C) (b i))
        (fun j => algebraMap C (FractionRing C) (s j))) := by
  classical
  have hp := (Fact.out : p.Prime)
  have := PBasis.away_charP_fractionRing (C := C) (p := p) k
  set F : ι ⊕ σ → FractionRing C := Sum.elim (fun i => algebraMap k (FractionRing C) (b i))
    (fun j : σ => algebraMap C (FractionRing C) j) with hF
  have hFgen := PBasis.away_isPGenerating hb.isPGenerating σ hσ
  obtain ⟨B₀, hB₀⟩ := zorn_subset
    {B : Set ι | IsPIndependent p fun i : B => algebraMap k (FractionRing C) (b i)}
    (by
      intro c hcS hc
      by_cases hne : c.Nonempty
      · exact ⟨⋃₀ c, PBasis.isPIndependent_sUnion_restrict
          (fun i => algebraMap k (FractionRing C) (b i)) hc hne (fun D hD => hcS hD),
          fun s hs => Set.subset_sUnion_of_mem hs⟩
      · refine ⟨∅, isPIndependent_of_isEmpty hp.ne_zero _, fun s hs => ?_⟩
        exact absurd ⟨s, hs⟩ hne)
  have hbase : IsPIndependent p fun x : (Sum.inl '' B₀ : Set (ι ⊕ σ)) => F x := by
    refine (IsPIndependent.comp_equiv_iff (Equiv.Set.image Sum.inl B₀ Sum.inl_injective)).mp ?_
    exact hB₀.1
  obtain ⟨T, hT₀, hT⟩ := zorn_subset_nonempty
    {T : Set (ι ⊕ σ) | IsPIndependent p fun x : T => F x}
    (fun c hcS hc hne => ⟨⋃₀ c, PBasis.isPIndependent_sUnion_restrict F hc hne (fun D hD => hcS hD),
      fun s hs => Set.subset_sUnion_of_mem hs⟩)
    (Sum.inl '' B₀) hbase
  have hTbasis : IsPBasis p fun x : T => F x := by
    refine ⟨hT.1, PBasis.isPGenerating_restrict hFgen T fun x => ?_⟩
    by_contra hx
    have hins := PBasis.isPIndependent_insert_restrict hT.1 hx
    have hsub : insert x T ⊆ T := hT.2 hins (Set.subset_insert x T)
    exact hx (PBasis.mem_combinations (⟨x, hsub (Set.mem_insert x T)⟩ : T))
  have hTinl : ∀ i, Sum.inl i ∈ T → i ∈ B₀ := by
    intro i hi
    have hind := PBasis.isPIndependent_comp_injective hp.pos hT.1
      (f := fun j : (Sum.inl ⁻¹' T : Set ι) => (⟨Sum.inl j.1, j.2⟩ : T))
      (fun j j' h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)))
    have hsub : B₀ ⊆ Sum.inl ⁻¹' T := fun j hj => hT₀ ⟨j, hj, rfl⟩
    exact hB₀.2 hind hsub hi
  set S : Finset σ := Finset.univ.filter fun j => Sum.inr j ∈ T with hS
  refine ⟨B₀, hB₀, S.card, fun j => ((S.equivFin.symm j : σ) : C), ?_⟩
  let E : B₀ ⊕ Fin S.card → T := fun y => match y with
    | Sum.inl i => ⟨Sum.inl i.1, hT₀ ⟨i.1, i.2, rfl⟩⟩
    | Sum.inr j => ⟨Sum.inr (S.equivFin.symm j),
        (Finset.mem_filter.mp (S.equivFin.symm j).2).2⟩
  have hE : Bijective E := by
    constructor
    · intro y y' h
      have h' := congrArg Subtype.val h
      rcases y with i | j <;> rcases y' with i' | j' <;> simp only [E] at h'
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective h'))
      · exact absurd h' Sum.inl_ne_inr
      · exact absurd h' Sum.inr_ne_inl
      · exact congrArg Sum.inr (S.equivFin.symm.injective (Subtype.ext (Sum.inr_injective h')))
    · rintro ⟨x, hx⟩
      rcases x with i | j
      · exact ⟨Sum.inl ⟨i, hTinl i hx⟩, rfl⟩
      · refine ⟨Sum.inr (S.equivFin ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩), ?_⟩
        apply Subtype.ext
        simp [E]
  have hcomp : (Sum.elim (fun i : B₀ => algebraMap k (FractionRing C) (b i))
      (fun j => algebraMap C (FractionRing C) ((S.equivFin.symm j : σ) : C))) =
      (fun x : T => F x) ∘ (Equiv.ofBijective E hE) := by
    funext y
    rcases y with i | j <;> rfl
  rw [hcomp]
  exact hTbasis.comp_equiv _

theorem PBasis.away_descend (hb : IsPBasis p b) (σ : Finset C)
    (hσ : Algebra.adjoin k (σ : Set C) = ⊤) {B₀ : Set ι} (hfin : B₀ᶜ.Finite) {e : ℕ}
    (s : Fin e → C)
    (hK : IsPBasis p (Sum.elim (fun i : B₀ => algebraMap k (FractionRing C) (b i))
      (fun j => algebraMap C (FractionRing C) (s j)))) :
    ∃ g : C, g ≠ 0 ∧ IsPBasis p (Sum.elim (fun i : B₀ => algebraMap k (Localization.Away g) (b i))
      (fun j => algebraMap C (Localization.Away g) (s j))) := by
  classical
  have hp := (Fact.out : p.Prime)
  have := PBasis.away_charP_fractionRing (C := C) (p := p) k
  set GK : B₀ ⊕ Fin e → FractionRing C := Sum.elim
    (fun i : B₀ => algebraMap k (FractionRing C) (b i))
    (fun j => algebraMap C (FractionRing C) (s j)) with hGK
  choose A hAr hA using hK.isPGenerating
  have hfrac : ∀ z : FractionRing C, ∃ n d : C, d ≠ 0 ∧
      algebraMap C (FractionRing C) n / algebraMap C (FractionRing C) d = z := by
    intro z
    obtain ⟨n, d, hd, h⟩ := IsFractionRing.div_surjective C z
    exact ⟨n, d, nonZeroDivisors.ne_zero hd, h⟩
  choose num den hden hnd using hfrac
  let X : Finset (FractionRing C) :=
    (hfin.toFinset.image fun i => algebraMap k (FractionRing C) (b i)) ∪
      σ.image (algebraMap C (FractionRing C))
  let g : C := ∏ z ∈ X, ∏ μ ∈ (A z).support, den (A z μ)
  have hg : g ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun z _ => Finset.prod_ne_zero_iff.mpr fun μ _ => hden _
  refine ⟨g, hg, ?_⟩
  have hunit : ∀ y : Submonoid.powers g, IsUnit (algebraMap C (FractionRing C) y) := by
    intro y
    refine isUnit_iff_ne_zero.mpr ?_
    rw [map_ne_zero_iff _ (IsFractionRing.injective C (FractionRing C))]
    obtain ⟨n, hn⟩ := y.2
    rw [← hn]
    exact pow_ne_zero _ hg
  let ψ : Localization.Away g →+* FractionRing C := IsLocalization.lift hunit
  have hψC : ∀ c : C, ψ (algebraMap C (Localization.Away g) c) = algebraMap C (FractionRing C) c :=
    IsLocalization.lift_eq hunit
  have hψinj : Function.Injective ψ := by
    rw [IsLocalization.lift_injective_iff]
    intro x y
    rw [(IsLocalization.injective (Localization.Away g)
        (powers_le_nonZeroDivisors_of_noZeroDivisors hg)).eq_iff,
      (IsFractionRing.injective C (FractionRing C)).eq_iff]
  have hψk : ∀ c : k, ψ (algebraMap k (Localization.Away g) c) = algebraMap k (FractionRing C) c := by
    intro c
    rw [IsScalarTower.algebraMap_apply k C (Localization.Away g), hψC,
      ← IsScalarTower.algebraMap_apply]
  set Gg : B₀ ⊕ Fin e → Localization.Away g := Sum.elim
    (fun i : B₀ => algebraMap k (Localization.Away g) (b i))
    (fun j => algebraMap C (Localization.Away g) (s j)) with hGg
  have hψG : ψ ∘ Gg = GK := by
    funext y
    rcases y with i | j
    · exact hψk _
    · exact hψC _
  have hgu : IsUnit (algebraMap C (Localization.Away g) g) := IsLocalization.Away.algebraMap_isUnit g
  have hlift : ∀ z ∈ X, ∀ μ, ∃ w : Localization.Away g, ψ w = A z μ := by
    intro z hz μ
    by_cases hμ : μ ∈ (A z).support
    · have hdvd : den (A z μ) ∣ g := dvd_trans (Finset.dvd_prod_of_mem (fun μ => den (A z μ)) hμ)
        (Finset.dvd_prod_of_mem (fun z => ∏ μ ∈ (A z).support, den (A z μ)) hz)
      have hu : IsUnit (algebraMap C (Localization.Away g) (den (A z μ))) :=
        isUnit_of_dvd_unit (map_dvd _ hdvd) hgu
      refine ⟨algebraMap C (Localization.Away g) (num (A z μ)) * ↑hu.unit⁻¹, ?_⟩
      rw [map_mul, hψC, map_units_inv, IsUnit.unit_spec, hψC, ← div_eq_mul_inv, hnd]
    · exact ⟨0, by rw [map_zero, Finsupp.notMem_support_iff.mp hμ]⟩
  have : Nontrivial (Localization.Away g) :=
    (IsLocalization.injective (Localization.Away g)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hg)).nontrivial
  have : CharP (Localization.Away g) p :=
    charP_of_injective_algebraMap (algebraMap k (Localization.Away g)).injective p
  set W := PBasis.combSubring (p := p) Gg with hW
  have hmemX : ∀ x : Localization.Away g, ψ x ∈ X → x ∈ W := by
    intro x hx
    set z := ψ x
    have hpre : ∀ μ, ψ (Function.invFun ψ (A z μ)) = A z μ :=
      fun μ => Function.invFun_eq (hlift z hx μ)
    have hpre0 : Function.invFun ψ (0 : FractionRing C) = 0 :=
      hψinj (by rw [map_zero]; exact Function.invFun_eq ⟨0, map_zero ψ⟩)
    let w := (A z).mapRange (Function.invFun ψ) hpre0
    have hw : w.mapRange ψ (map_zero ψ) = A z := by
      ext μ
      simp only [w, Finsupp.mapRange_apply, hpre]
    have hcomb : ψ (PBasis.combination p Gg w) = ψ x := by
      rw [PBasis.map_combination hp.ne_zero, hw, hψG, hA]
    rw [← hψinj hcomb]
    exact ⟨w, fun μ hμ => hAr z μ (Finsupp.support_mapRange hμ), rfl⟩
  have hbg : ∀ i : ι, algebraMap k (Localization.Away g) (b i) ∈ W := by
    intro i
    by_cases hi : i ∈ B₀
    · exact PBasis.mem_combinations (b := Gg) (Sum.inl ⟨i, hi⟩)
    · apply hmemX
      rw [hψk]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hi))
  have hkW : ∀ c : k, algebraMap k (Localization.Away g) c ∈ W := by
    intro c
    obtain ⟨a, -, rfl⟩ := hb.isPGenerating c
    rw [PBasis.map_combination hp.ne_zero]
    unfold PBasis.combination
    refine sum_mem fun μ _ => Subring.mul_mem _ (PBasis.pow_mem _) ?_
    unfold PBasis.monomial
    exact prod_mem fun i _ => Subring.pow_mem _ (hbg i) _
  have hCW : ∀ c : C, algebraMap C (Localization.Away g) c ∈ W := by
    intro c
    have hc : c ∈ Algebra.adjoin k (σ : Set C) := by rw [hσ]; trivial
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      apply hmemX
      rw [hψC]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply]
      exact hkW r
    | add x y _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subring.mul_mem _ hx hy
  have hginv : ((hgu.unit⁻¹ : (Localization.Away g)ˣ) : Localization.Away g) ∈ W :=
    PBasis.inv_mem_combSubring Gg hgu.unit (by rw [IsUnit.unit_spec]; exact hCW g)
  refine ⟨PBasis.isPIndependent_of_injective hp.ne_zero ψ hψinj (by rw [hψG]; exact hK.1), ?_⟩
  intro x
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g x
  have hx : x = algebraMap C (Localization.Away g) a *
      ((hgu.unit⁻¹ : (Localization.Away g)ˣ) : Localization.Away g) ^ n := by
    rw [← ha, mul_assoc, ← mul_pow, hgu.mul_val_inv, one_pow, mul_one]
  rw [hx]
  exact Subring.mul_mem _ (hCW a) (Subring.pow_mem _ hginv n)

theorem PBasis.exists_isPBasis_away_of_finite (hb : IsPBasis p b) [Algebra.FiniteType k C]
    (hfin : ∀ B₀ : Set ι, Maximal (fun B : Set ι =>
      IsPIndependent p fun i : B => algebraMap k (FractionRing C) (b i)) B₀ → B₀ᶜ.Finite) :
    ∃ (B₀ : Set ι) (e : ℕ) (s : Fin e → C) (g : C), B₀ᶜ.Finite ∧ g ≠ 0 ∧
      IsPBasis p (Sum.elim (fun i : B₀ => algebraMap k (Localization.Away g) (b i))
        (fun j => algebraMap C (Localization.Away g) (s j))) := by
  obtain ⟨σ, hσ⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k C).FG)
  obtain ⟨B₀, hB₀, e, s, hK⟩ := PBasis.away_exists_fractionRing_isPBasis hb σ hσ
  obtain ⟨g, hg, hbasis⟩ := PBasis.away_descend hb σ hσ (hfin B₀ hB₀) s hK
  exact ⟨B₀, e, s, g, hfin B₀ hB₀, hg, hbasis⟩

theorem PBasis.exists_isPBasis_away (hb : IsPBasis p b) [Algebra.FiniteType k C] :
    ∃ (B₀ : Set ι) (e : ℕ) (s : Fin e → C) (g : C), B₀ᶜ.Finite ∧ g ≠ 0 ∧
      IsPBasis p (Sum.elim (fun i : B₀ => algebraMap k (Localization.Away g) (b i))
        (fun j => algebraMap C (Localization.Away g) (s j))) :=
  PBasis.exists_isPBasis_away_of_finite hb fun B₀ hB₀ => PBasis.finite_compl_of_maximal hb B₀ hB₀

end Away

end LargeCharacteristic
