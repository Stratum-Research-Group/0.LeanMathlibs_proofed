import LargeCharacteristic.PBasisAway
import LargeCharacteristic.RegularPIndependent
import LargeCharacteristic.PBasisNakayama

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] {ι : Type*} {b : ι → k}
  {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

theorem RegularPoint.exists_residueField_isPBasis (hb : IsPBasis p b) (q : Ideal A) [q.IsPrime] :
    ∃ (B₀ : Set ι) (e : ℕ) (s : Fin e → A), B₀ᶜ.Finite ∧
      IsPBasis p (Sum.elim (fun i : B₀ => algebraMap k q.ResidueField (b i))
        (fun j => algebraMap A q.ResidueField (s j))) := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨σ, hσ⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k (A ⧸ q)).FG)
  obtain ⟨B₀, hB₀, e, s', hK⟩ := PBasis.away_exists_fractionRing_isPBasis (C := A ⧸ q) hb σ hσ
  have hfin := PBasis.finite_compl_of_maximal hb B₀ hB₀
  choose s hs using fun j => Ideal.Quotient.mk_surjective (s' j)
  refine ⟨B₀, e, s, hfin, ?_⟩
  let E := IsLocalization.algEquiv (nonZeroDivisors (A ⧸ q)) (FractionRing (A ⧸ q)) q.ResidueField
  have h := RegularPIndependent.isPBasis_map hp.ne_zero E.toRingEquiv hK
  convert h using 2 with x
  rcases x with i | j
  · show algebraMap k q.ResidueField (b i) = E (algebraMap k (FractionRing (A ⧸ q)) (b i))
    rw [IsScalarTower.algebraMap_apply k (A ⧸ q) (FractionRing (A ⧸ q)), AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]
  · show algebraMap A q.ResidueField (s j) = E (algebraMap (A ⧸ q) (FractionRing (A ⧸ q)) (s' j))
    rw [AlgEquiv.commutes, ← hs j, Ideal.algebraMap_quotient_residueField_mk]

theorem RegularPoint.isPBasis_localization (hb : IsPBasis p b) (q : Ideal A) [q.IsPrime]
    (hq : IsRegularLocalRing (Localization.AtPrime q)) {B₀ : Set ι} (hfin : B₀ᶜ.Finite) {e : ℕ}
    (s : Fin e → A)
    (hκ : IsPBasis p (Sum.elim (fun i : B₀ => algebraMap k q.ResidueField (b i))
      (fun j => algebraMap A q.ResidueField (s j))))
    {h : ℕ} (z : Fin h → A)
    (hz : Ideal.span (Set.range fun i => algebraMap A (Localization.AtPrime q) (z i)) =
      maximalIdeal (Localization.AtPrime q))
    (hdim : ringKrullDim (Localization.AtPrime q) = h) :
    IsPBasis p (Sum.elim (Sum.elim (fun i : B₀ => algebraMap k (Localization.AtPrime q) (b i))
      (fun j => algebraMap A (Localization.AtPrime q) (s j)))
      (fun j => algebraMap A (Localization.AtPrime q) (z j))) := by
  classical
  have hp := (Fact.out : p.Prime)
  set R := Localization.AtPrime q
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  set F₀ : B₀ ⊕ Fin e → R := Sum.elim (fun i : B₀ => algebraMap k R (b i))
    (fun j => algebraMap A R (s j)) with hF₀
  set z' : Fin h → R := fun i => algebraMap A R (z i) with hz'
  set F : (B₀ ⊕ Fin e) ⊕ Fin h → R := Sum.elim F₀ z' with hF
  have hres0 : (fun x => residue R (F₀ x)) = Sum.elim (fun i : B₀ => algebraMap k q.ResidueField (b i))
      (fun j => algebraMap A q.ResidueField (s j)) := by
    funext x
    rcases x with i | j <;> rfl
  have hκ' : IsPBasis p fun x => residue R (F₀ x) := by rw [hres0]; exact hκ
  refine ⟨RegularPIndependent.isPIndependent F₀ hκ' z' hz hdim, ?_⟩
  set W := PBasis.combSubring (p := p) F with hW
  have hFW : ∀ x, F x ∈ W := fun x => PBasis.mem_combinations (b := F) x
  obtain ⟨σ, hσ⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  let S : Finset R := σ.image (algebraMap A R) ∪ hfin.toFinset.image fun i => algebraMap k R (b i)
  have hS : Subring.closure ((W : Set R) ∪ ↑S) = ⊤ := by
    set C' := Subring.closure ((W : Set R) ∪ ↑S)
    have hWC : ∀ x ∈ W, x ∈ C' := fun x hx => Subring.subset_closure (Or.inl hx)
    have hbC : ∀ i, algebraMap k R (b i) ∈ C' := by
      intro i
      by_cases hi : i ∈ B₀
      · exact hWC _ (hFW (Sum.inl (Sum.inl ⟨i, hi⟩)))
      · exact Subring.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hi)))))
    have hkC : ∀ c : k, algebraMap k R c ∈ C' := by
      intro c
      obtain ⟨a, -, rfl⟩ := hb.isPGenerating c
      rw [PBasis.map_combination hp.ne_zero]
      unfold PBasis.combination
      refine Subring.sum_mem _ fun μ _ => Subring.mul_mem _ (hWC _ (PBasis.pow_mem _)) ?_
      unfold PBasis.monomial
      exact Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hbC i) _
    have hAC : ∀ a : A, algebraMap A R a ∈ C' := by
      intro a
      have ha : a ∈ Algebra.adjoin k (σ : Set A) := by rw [hσ]; trivial
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        exact Subring.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hx))))
      | algebraMap r =>
        rw [← IsScalarTower.algebraMap_apply]
        exact hkC r
      | add x y _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact Subring.mul_mem _ hx hy
    refine eq_top_iff.mpr fun r _ => ?_
    obtain ⟨⟨a, u⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl r
    show IsLocalization.mk' R a u ∈ C'
    have hu : algebraMap A R (u : A) * IsLocalization.mk' R (1 : A) u = 1 := by
      rw [IsLocalization.mk'_spec', map_one]
    have hr : IsLocalization.mk' R a u = algebraMap A R a * algebraMap A R (u : A) ^ (p - 1) *
        IsLocalization.mk' R (1 : A) u ^ p := by
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      have h1 : IsLocalization.mk' R (1 : A) u ^ p =
          IsLocalization.mk' R (1 : A) u ^ (p - 1) * IsLocalization.mk' R (1 : A) u := by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
      rw [h1, mul_assoc, ← mul_assoc (algebraMap A R (u : A) ^ (p - 1)), ← mul_pow, hu, one_pow,
        one_mul]
    rw [hr]
    exact Subring.mul_mem _ (Subring.mul_mem _ (hAC a) (Subring.pow_mem _ (hAC u) _))
      (hWC _ (PBasis.pow_mem _))
  have hres : ∀ r : R, ∃ w ∈ W, r - w ∈ maximalIdeal R := by
    intro r
    obtain ⟨c, -, hc⟩ := hκ'.isPGenerating (residue R r)
    let L := Function.surjInv (residue_surjective (R := R))
    refine ⟨c.sum fun μ x => L x ^ p * PBasis.monomial F₀ μ, ?_, ?_⟩
    · refine Subring.sum_mem _ fun μ _ => Subring.mul_mem _ (PBasis.pow_mem _) ?_
      unfold PBasis.monomial
      exact Subring.prod_mem _ fun x _ => Subring.pow_mem _ (hFW (Sum.inl x)) _
    · rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, ← hc]
      unfold PBasis.combination
      rw [Finsupp.sum, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_mul, map_pow, PBasis.map_monomial,
        Function.surjInv_eq (f := residue R) residue_surjective]
      rfl
  have hzm : ∀ i, z' i ∈ maximalIdeal R := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  exact fun r =>
    RegularPoint.mem_combSubring F S hS hres z' (fun i => hFW (Sum.inr i)) hzm (le_of_eq hz.symm) r

section Helpers

variable {T : Type*} [CommRing T]

theorem RegularPoint.mem_combinations_of_injective {S : Type*} [CommRing S] [CharP S p] {L : Type*}
    (ψ : S →+* T) (hψ : Function.Injective ψ) (G : L → S) (y : S)
    (c : (L →₀ ℕ) →₀ T) (hcr : ∀ μ ∈ c.support, PBasis.IsRestricted p μ)
    (hcψ : ∀ μ, c μ ∈ ψ.range) (hy : PBasis.combination p (ψ ∘ G) c = ψ y) :
    y ∈ PBasis.combinations p G := by
  classical
  have hp := (Fact.out : p.Prime)
  have hpre : ∀ μ, ψ (Function.invFun ψ (c μ)) = c μ := fun μ => by
    obtain ⟨w, hw⟩ := hcψ μ
    exact Function.invFun_eq ⟨w, hw⟩
  have hpre0 : Function.invFun ψ (0 : T) = 0 :=
    hψ (by rw [map_zero]; exact Function.invFun_eq ⟨0, map_zero ψ⟩)
  let w := c.mapRange (Function.invFun ψ) hpre0
  have hw : w.mapRange ψ (map_zero ψ) = c := by
    ext μ
    simp only [w, Finsupp.mapRange_apply, hpre]
  have hcomb : ψ (PBasis.combination p G w) = ψ y := by
    rw [PBasis.map_combination hp.ne_zero, hw, hy]
  rw [← hψ hcomb]
  exact ⟨w, fun μ hμ => hcr μ (Finsupp.support_mapRange hμ), rfl⟩

theorem RegularPoint.isPGenerating_away (hb : IsPBasis p b) (σ : Finset A)
    (hσ : Algebra.adjoin k (σ : Set A) = ⊤) (g : A) [CharP (Localization.Away g) p] {L : Type*}
    (G : L → Localization.Away g)
    (hbG : ∀ i, algebraMap k (Localization.Away g) (b i) ∈ PBasis.combSubring (p := p) G)
    (hσG : ∀ a ∈ σ, algebraMap A (Localization.Away g) a ∈ PBasis.combSubring (p := p) G) :
    IsPGenerating p G := by
  classical
  have hp := (Fact.out : p.Prime)
  set W := PBasis.combSubring (p := p) G
  have hkW : ∀ c : k, algebraMap k (Localization.Away g) c ∈ W := by
    intro c
    obtain ⟨a, -, rfl⟩ := hb.isPGenerating c
    rw [PBasis.map_combination hp.ne_zero]
    unfold PBasis.combination
    refine Subring.sum_mem _ fun μ _ => Subring.mul_mem _ (PBasis.pow_mem _) ?_
    unfold PBasis.monomial
    exact Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hbG i) _
  have hAW : ∀ a : A, algebraMap A (Localization.Away g) a ∈ W := by
    intro a
    have ha : a ∈ Algebra.adjoin k (σ : Set A) := by rw [hσ]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hσG x hx
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply]
      exact hkW r
    | add x y _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subring.mul_mem _ hx hy
  have hgu : IsUnit (algebraMap A (Localization.Away g) g) := IsLocalization.Away.algebraMap_isUnit g
  have hginv : ((hgu.unit⁻¹ : (Localization.Away g)ˣ) : Localization.Away g) ∈ W :=
    PBasis.inv_mem_combSubring G hgu.unit (by rw [IsUnit.unit_spec]; exact hAW g)
  intro x
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g x
  have hx : x = algebraMap A (Localization.Away g) a *
      ((hgu.unit⁻¹ : (Localization.Away g)ˣ) : Localization.Away g) ^ n := by
    rw [← ha, mul_assoc, ← mul_pow, hgu.mul_val_inv, one_pow, mul_one]
  rw [hx]
  exact Subring.mul_mem _ (hAW a) (Subring.pow_mem _ hginv n)

end Helpers

section Spread

theorem RegularPoint.exists_generators (q : Ideal A) [q.IsPrime]
    (hq : IsRegularLocalRing (Localization.AtPrime q)) :
    ∃ (h : ℕ) (z : Fin h → A), (∀ i, z i ∈ q) ∧
      Ideal.span (Set.range fun i => algebraMap A (Localization.AtPrime q) (z i)) =
        maximalIdeal (Localization.AtPrime q) ∧
      ringKrullDim (Localization.AtPrime q) = h := by
  classical
  set R := Localization.AtPrime q
  obtain ⟨h, t, hdim, ht⟩ := IsRegularLocalRing.exists_span_eq_maximalIdeal R
  choose x hx using fun i => IsLocalization.mk'_surjective q.primeCompl (t i)
  have hunit : ∀ i, IsUnit (algebraMap A R ((x i).2 : A)) :=
    fun i => IsLocalization.map_units R (x i).2
  have heq : ∀ i, algebraMap A R (x i).1 = t i * algebraMap A R ((x i).2 : A) := by
    intro i
    rw [← hx i, IsLocalization.mk'_spec]
  have hspan : Ideal.span (Set.range fun i => algebraMap A R (x i).1) = maximalIdeal R := by
    rw [← ht]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [heq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have : t i = algebraMap A R (x i).1 * ↑(hunit i).unit⁻¹ := by
        rw [heq, mul_assoc, (hunit i).mul_val_inv, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  refine ⟨h, fun i => (x i).1, fun i => ?_, hspan, hdim⟩
  have hm : algebraMap A R (x i).1 ∈ maximalIdeal R := hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R q _).mp hm

theorem RegularPoint.exists_annihilator [IsNoetherianRing A] (q : Ideal A) [q.IsPrime] :
    ∃ g₁ ∈ q.primeCompl, ∀ a : A, algebraMap A (Localization.AtPrime q) a = 0 → g₁ * a = 0 := by
  classical
  set K := RingHom.ker (algebraMap A (Localization.AtPrime q))
  obtain ⟨Kg, hKg⟩ := K.fg_of_isNoetherianRing
  have hKmem : ∀ x ∈ Kg, algebraMap A (Localization.AtPrime q) x = 0 := by
    intro x hx
    have : x ∈ K := hKg ▸ Ideal.subset_span hx
    exact this
  choose! u hu using fun x (hx : x ∈ Kg) =>
    (IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q) x).mp (hKmem x hx)
  refine ⟨∏ x ∈ Kg, (u x : A), prod_mem fun x _ => (u x).2, fun a ha => ?_⟩
  have haK : a ∈ Ideal.span (Kg : Set A) := by rw [hKg]; exact ha
  clear ha
  induction haK using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun y => (u y : A)) hx
    rw [hc, mul_comm (u x : A), mul_assoc, hu x hx, mul_zero]
  | zero => rw [mul_zero]
  | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
  | smul r x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]

end Spread

theorem RegularPoint.exists_isPBasis_away (hb : IsPBasis p b) (q : Ideal A) [q.IsPrime]
    (hq : IsRegularLocalRing (Localization.AtPrime q)) :
    ∃ g : A, g ∉ q ∧ IsDomain (Localization.Away g) ∧
      ∃ (B₀ : Set ι) (e h : ℕ) (s : Fin e → A) (z : Fin h → A),
        IsPBasis p (Sum.elim (Sum.elim (fun i : B₀ => algebraMap k (Localization.Away g) (b i))
          (fun j => algebraMap A (Localization.Away g) (s j)))
          (fun j => algebraMap A (Localization.Away g) (z j))) ∧
        Ideal.span (Set.range fun j => algebraMap A (Localization.Away g) (z j)) =
          q.map (algebraMap A (Localization.Away g)) ∧
        IsPBasis p (Sum.elim
          (fun i : B₀ => Ideal.Quotient.mk (q.map (algebraMap A (Localization.Away g)))
            (algebraMap k (Localization.Away g) (b i)))
          (fun j => Ideal.Quotient.mk (q.map (algebraMap A (Localization.Away g)))
            (algebraMap A (Localization.Away g) (s j)))) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hAn : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  set R := Localization.AtPrime q
  have hRchar : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have hRdom : IsDomain R := IsRegularLocalRing.isDomain_of_charP R p
  obtain ⟨B₀, e, s, hfin, hκ⟩ := RegularPoint.exists_residueField_isPBasis hb q
  obtain ⟨h, z, hzq, hz, hdim⟩ := RegularPoint.exists_generators q hq
  have hRB := RegularPoint.isPBasis_localization hb q hq hfin s hκ z hz hdim
  set F_R : (B₀ ⊕ Fin e) ⊕ Fin h → R := Sum.elim (Sum.elim (fun i : B₀ => algebraMap k R (b i))
    (fun j => algebraMap A R (s j))) (fun j => algebraMap A R (z j)) with hF_R
  obtain ⟨σ, hσ⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  obtain ⟨Q, hQ⟩ := q.fg_of_isNoetherianRing
  obtain ⟨g₁, hg₁, hann⟩ := RegularPoint.exists_annihilator q
  choose Ex hExr hEx using hRB.isPGenerating
  have hQm : ∀ l ∈ Q, algebraMap A R l ∈
      Ideal.span (Set.range fun i => algebraMap A R (z i)) := by
    intro l hl
    rw [hz]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R q l).mpr (hQ ▸ Ideal.subset_span hl)
  choose! cQ hcQ using fun l (hl : l ∈ Q) =>
    (Submodule.mem_span_range_iff_exists_fun R).mp (hQm l hl)
  choose X hX using fun r : R => IsLocalization.mk'_surjective q.primeCompl r
  let Xset : Finset R := σ.image (algebraMap A R) ∪ hfin.toFinset.image fun i => algebraMap k R (b i)
  let Cset : Finset R := (Xset.biUnion fun r => (Ex r).support.image (Ex r)) ∪
    Q.biUnion fun l => Finset.univ.image (cQ l)
  let g₂ : A := ∏ c ∈ Cset, ((X c).2 : A)
  have hg₂ : g₂ ∈ q.primeCompl := prod_mem fun c _ => (X c).2.2
  let g : A := g₁ * g₂
  have hg : g ∈ q.primeCompl := mul_mem hg₁ hg₂
  refine ⟨g, hg, ?_⟩
  set Ag := Localization.Away g
  have hunit : ∀ y : Submonoid.powers g, IsUnit (algebraMap A R y) := by
    intro y
    obtain ⟨n, hn⟩ := y.2
    rw [← hn, map_pow]
    exact (IsLocalization.map_units R (⟨g, hg⟩ : q.primeCompl)).pow n
  let ψ : Ag →+* R := IsLocalization.lift hunit
  have hψA : ∀ a : A, ψ (algebraMap A Ag a) = algebraMap A R a := IsLocalization.lift_eq hunit
  have hψk : ∀ c : k, ψ (algebraMap k Ag c) = algebraMap k R c := by
    intro c
    rw [IsScalarTower.algebraMap_apply k A Ag, hψA, ← IsScalarTower.algebraMap_apply]
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) x
    have h1 : algebraMap A R a = 0 := by
      rw [← hψA, ← IsLocalization.mk'_spec Ag a m, map_mul, hx, zero_mul]
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨g, Submonoid.mem_powers g⟩, ?_⟩
    show g₁ * g₂ * a = 0
    rw [mul_comm g₁, mul_assoc, hann a h1, mul_zero]
  have hAgdom : IsDomain Ag := hψinj.isDomain ψ
  have hAgchar : CharP Ag p := charP_of_injective_algebraMap (algebraMap k Ag).injective p
  refine ⟨hAgdom, B₀, e, h, s, z, ?_⟩
  set F_g : (B₀ ⊕ Fin e) ⊕ Fin h → Ag := Sum.elim (Sum.elim
    (fun i : B₀ => algebraMap k Ag (b i)) (fun j => algebraMap A Ag (s j)))
    (fun j => algebraMap A Ag (z j)) with hF_g
  have hψF : ψ ∘ F_g = F_R := by
    funext x
    rcases x with (i | j) | j
    · exact hψk _
    · exact hψA _
    · exact hψA _
  have hrange : ∀ c ∈ Cset, c ∈ ψ.range := by
    intro c hc
    have hdvd : ((X c).2 : A) ∣ g :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun c => ((X c).2 : A)) hc) g₁
    have hu : IsUnit (algebraMap A Ag ((X c).2 : A)) :=
      isUnit_of_dvd_unit (map_dvd _ hdvd) (IsLocalization.Away.algebraMap_isUnit g)
    refine ⟨algebraMap A Ag (X c).1 * ↑hu.unit⁻¹, ?_⟩
    have hRu : IsUnit (algebraMap A R ((X c).2 : A)) := IsLocalization.map_units R (X c).2
    have hc' : c * algebraMap A R ((X c).2 : A) = algebraMap A R (X c).1 := by
      have hXc : IsLocalization.mk' R (X c).1 (X c).2 = c := hX c
      have := IsLocalization.mk'_spec R (X c).1 (X c).2
      rwa [hXc] at this
    apply hRu.mul_right_cancel
    rw [hc', ← hψA ((X c).2 : A), ← map_mul, mul_assoc, hu.val_inv_mul, mul_one, hψA]
  have hcoef : ∀ r ∈ Xset, ∀ μ, Ex r μ ∈ ψ.range := by
    intro r hr μ
    by_cases hμ : μ ∈ (Ex r).support
    · exact hrange _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨r, hr, Finset.mem_image_of_mem _ hμ⟩))
    · rw [Finsupp.notMem_support_iff.mp hμ]
      exact zero_mem _
  have hind : IsPIndependent p F_g :=
    PBasis.isPIndependent_of_injective hp.ne_zero ψ hψinj (by rw [hψF]; exact hRB.1)
  have hgen : IsPGenerating p F_g := by
    refine RegularPoint.isPGenerating_away hb σ hσ g F_g (fun i => ?_) (fun a ha => ?_)
    · by_cases hi : i ∈ B₀
      · exact PBasis.mem_combinations (b := F_g) (Sum.inl (Sum.inl ⟨i, hi⟩))
      · have hmem : algebraMap k R (b i) ∈ Xset := Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hi))
        exact RegularPoint.mem_combinations_of_injective ψ hψinj F_g _ _ (hExr _)
          (hcoef _ hmem) (by rw [hψF, hEx, hψk])
    · have hmem : algebraMap A R a ∈ Xset :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
      exact RegularPoint.mem_combinations_of_injective ψ hψinj F_g _ _ (hExr _)
        (hcoef _ hmem) (by rw [hψF, hEx, hψA])
  have hAgB : IsPBasis p F_g := ⟨hind, hgen⟩
  refine ⟨hAgB, ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.mem_map_of_mem _ (hzq j)
    · rw [← hQ, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨l, hl, rfl⟩
      have hcl : ∀ i, cQ l i ∈ ψ.range := fun i => hrange _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
      choose w hw using fun i => RingHom.mem_range.mp (hcl i)
      have hsum : algebraMap A Ag l = ∑ i, w i * algebraMap A Ag (z i) := by
        apply hψinj
        rw [map_sum, hψA, ← hcQ l hl]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hw i, hψA, smul_eq_mul]
      rw [hsum]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · set qAg := q.map (algebraMap A Ag) with hqAg
    have hzero : ∀ j, Ideal.Quotient.mk qAg (algebraMap A Ag (z j)) = 0 :=
      fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (hzq j))
    have hker : qAg ≤ RingHom.ker ((residue R).comp ψ) := by
      rw [hqAg, Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, hψA, residue_eq_zero_iff]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R q a).mpr ha
    let χ : Ag ⧸ qAg →+* ResidueField R :=
      Ideal.Quotient.lift qAg ((residue R).comp ψ) (fun a ha => hker ha)
    have hχ : ∀ x, χ (Ideal.Quotient.mk qAg x) = residue R (ψ x) := fun x => rfl
    have hχinj : Function.Injective χ := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hχ, residue_eq_zero_iff] at hy
      rw [Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g x
      have haq : a ∈ q := by
        rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff R q a, ← hψA, ← ha, map_mul]
        exact Ideal.mul_mem_right _ _ hy
      have hgu : IsUnit (algebraMap A Ag g) := IsLocalization.Away.algebraMap_isUnit g
      have hx : x = algebraMap A Ag a * ((hgu.unit⁻¹ : Agˣ) : Ag) ^ n := by
        rw [← ha, mul_assoc, ← mul_pow, hgu.mul_val_inv, one_pow, mul_one]
      rw [hx]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ haq)
    have hDnt : Nontrivial (Ag ⧸ qAg) :=
      nontrivial_of_ne (1 : Ag ⧸ qAg) 0 fun h1 =>
        (one_ne_zero : (1 : ResidueField R) ≠ 0) (by simpa using congrArg χ h1)
    have hDchar : CharP (Ag ⧸ qAg) p :=
      charP_of_injective_algebraMap (algebraMap k (Ag ⧸ qAg)).injective p
    set G_D : B₀ ⊕ Fin e → Ag ⧸ qAg := Sum.elim
      (fun i : B₀ => Ideal.Quotient.mk qAg (algebraMap k Ag (b i)))
      (fun j => Ideal.Quotient.mk qAg (algebraMap A Ag (s j))) with hG_D
    refine ⟨PBasis.isPIndependent_of_injective hp.ne_zero χ hχinj ?_, ?_⟩
    · have hcomp : χ ∘ G_D = Sum.elim (fun i : B₀ => algebraMap k q.ResidueField (b i))
          (fun j => algebraMap A q.ResidueField (s j)) := by
        funext x
        rcases x with i | j
        · show residue R (ψ (algebraMap k Ag (b i))) = _
          rw [hψk]
          rfl
        · show residue R (ψ (algebraMap A Ag (s j))) = _
          rw [hψA]
          rfl
      rw [hcomp]
      exact hκ.1
    · intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, -, rfl⟩ := hgen x
      change _ ∈ PBasis.combSubring (p := p) G_D
      rw [PBasis.map_combination hp.ne_zero]
      unfold PBasis.combination
      refine Subring.sum_mem _ fun μ _ => Subring.mul_mem _ (PBasis.pow_mem _) ?_
      unfold PBasis.monomial
      refine Subring.prod_mem _ fun x _ => Subring.pow_mem _ ?_ _
      rcases x with (i | j) | j
      · exact PBasis.mem_combinations (b := G_D) (Sum.inl i)
      · exact PBasis.mem_combinations (b := G_D) (Sum.inr j)
      · show Ideal.Quotient.mk qAg (algebraMap A Ag (z j)) ∈ _
        rw [hzero j]
        exact Subring.zero_mem _

end LargeCharacteristic
