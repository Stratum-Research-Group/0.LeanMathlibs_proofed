import Foliation.Curves.LocalToGlobal.ChartLocalization
import Mathlib

namespace Foliation.Curves.LocalToGlobal

open Desingularization.LogRegularModels Polynomial

universe u

section Basic

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem isIntegral_subalgebra_iff_exists_monic {R₀ : Type*} [CommRing R₀] [Algebra R₀ L] (R : Subalgebra R₀ L) (x : L) :
    IsIntegral R x ↔ ∃ p : Polynomial L, p.Monic ∧ (∀ j, p.coeff j ∈ R) ∧ p.eval x = 0 := by
  constructor
  · rintro ⟨q, hq, h⟩
    refine ⟨q.map (algebraMap R L), hq.map _, fun j => ?_, ?_⟩
    · rw [coeff_map]; exact (q.coeff j).2
    · rw [eval_map]; exact h
  · rintro ⟨p, hm, hc, h0⟩
    have hl : p ∈ Polynomial.lifts (algebraMap R L) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n; exact ⟨⟨_, hc n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
    refine ⟨q, hqm, ?_⟩
    rw [← eval_map, hq]; exact h0

theorem isIntegral_subalgebra_mono {R₀ : Type*} [CommRing R₀] [Algebra R₀ L] {R R' : Subalgebra R₀ L} (h : R ≤ R') {x : L}
    (hx : IsIntegral R x) : IsIntegral R' x := by
  obtain ⟨p, hm, hc, h0⟩ := (isIntegral_subalgebra_iff_exists_monic R x).1 hx
  exact (isIntegral_subalgebra_iff_exists_monic R' x).2 ⟨p, hm, fun j => h (hc j), h0⟩

theorem isUnitIn_iff_isUnit (S : Subalgebra k L) (x : S) : IsUnitIn S (x : L) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    exact ⟨⟨x, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    have h1 : ((u : S) : L) * ((u⁻¹ : Sˣ) : S) = 1 := by
      exact congrArg Subtype.val u.mul_inv
    refine ⟨(u : S).2, fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right h1]; exact ((u⁻¹ : Sˣ) : S).2

theorem isUnitIn_one (S : Subalgebra k L) : IsUnitIn S 1 := ⟨S.one_mem, one_ne_zero, by simp [S.one_mem]⟩

theorem isUnitIn_mul {S : Subalgebra k L} {a b : L} (ha : IsUnitIn S a) (hb : IsUnitIn S b) : IsUnitIn S (a * b) :=
  ⟨S.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact S.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inverse {S : Subalgebra k L} {a : L} (ha : IsUnitIn S a) : IsUnitIn S a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem not_isUnitIn_add {S : Subalgebra k L} [IsLocalRing S] {x y : L} (hx : x ∈ S) (hy : y ∈ S) (hx' : ¬ IsUnitIn S x)
    (hy' : ¬ IsUnitIn S y) : ¬ IsUnitIn S (x + y) := by
  have h1 : (⟨x, hx⟩ : S) ∈ nonunits S := fun h => hx' ((isUnitIn_iff_isUnit S ⟨x, hx⟩).2 h)
  have h2 : (⟨y, hy⟩ : S) ∈ nonunits S := fun h => hy' ((isUnitIn_iff_isUnit S ⟨y, hy⟩).2 h)
  have := IsLocalRing.nonunits_add h1 h2
  intro h
  exact this ((isUnitIn_iff_isUnit S (⟨x, hx⟩ + ⟨y, hy⟩)).1 h)

theorem not_isUnitIn_mul {S : Subalgebra k L} [IsLocalRing S] {s x : L} (hs : s ∈ S) (hx : x ∈ S) (hx' : ¬ IsUnitIn S x) :
    ¬ IsUnitIn S (s * x) := by
  have h1 : (⟨x, hx⟩ : S) ∈ IsLocalRing.maximalIdeal S := fun h => hx' ((isUnitIn_iff_isUnit S ⟨x, hx⟩).2 h)
  have := (IsLocalRing.maximalIdeal S).mul_mem_left ⟨s, hs⟩ h1
  intro h
  exact this ((isUnitIn_iff_isUnit S (⟨s, hs⟩ * ⟨x, hx⟩)).1 h)

end Basic

section Galois

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

def intersectionWithBase (S : Subalgebra k L) : Subalgebra k L := S ⊓ (IsScalarTower.toAlgHom k K L).range

theorem mem_intersectionWithBase {S : Subalgebra k L} {x : L} : x ∈ intersectionWithBase (K := K) S ↔ x ∈ S ∧ x ∈ Set.range (algebraMap K L) := by
  show x ∈ S ∧ x ∈ (IsScalarTower.toAlgHom k K L).range ↔ _
  rw [AlgHom.mem_range]
  simp [IsScalarTower.toAlgHom_apply]

theorem isIntegral_algEquiv_of_isIntegral_intersectionWithBase (S : Subalgebra k L) (σ : L ≃ₐ[K] L) {x : L} (hx : IsIntegral (intersectionWithBase (K := K) S) x) :
    IsIntegral (intersectionWithBase (K := K) S) (σ x) := by
  obtain ⟨p, hm, hc, h0⟩ := (isIntegral_subalgebra_iff_exists_monic _ x).1 hx
  refine (isIntegral_subalgebra_iff_exists_monic _ _).2 ⟨p, hm, hc, ?_⟩
  have hp : p.map (σ : L →+* L) = p := by
    ext n
    rw [coeff_map]
    obtain ⟨a, ha⟩ := (mem_intersectionWithBase.1 (hc n)).2
    rw [← ha]
    exact σ.commutes a
  have h1 : (p.map (σ : L →+* L)).eval (σ x) = p.eval (σ x) := by rw [hp]
  rw [← h1, eval_map]
  exact (eval₂_at_apply (p := p) (σ : L →+* L) x).trans (by rw [h0, _root_.map_zero])

variable [FiniteDimensional K L] [IsGalois K L]

theorem isIntegral_intersectionWithBase_of_conj_mem (S : Subalgebra k L) {x : L} (hx : ∀ σ : L ≃ₐ[K] L, σ x ∈ S) :
    IsIntegral (intersectionWithBase (K := K) S) x := by
  classical
  let p : Polynomial L := ∏ σ : L ≃ₐ[K] L, (X - C (σ x))
  have hpm : p.Monic := monic_prod_of_monic _ _ (fun σ _ => monic_X_sub_C _)
  have hp0 : p.eval x = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
  let q : Polynomial S := ∏ σ : L ≃ₐ[K] L, (X - C (⟨σ x, hx σ⟩ : S))
  have hpq : q.map (algebraMap S L) = p := by
    show (∏ σ : L ≃ₐ[K] L, (X - C (⟨σ x, hx σ⟩ : S))).map (algebraMap S L) = ∏ σ : L ≃ₐ[K] L, (X - C (σ x))
    rw [Polynomial.map_prod]
    simp
  have hfix : ∀ τ : L ≃ₐ[K] L, p.map (τ : L →+* L) = p := by
    intro τ
    show (∏ σ : L ≃ₐ[K] L, (X - C (σ x))).map (τ : L →+* L) = ∏ σ : L ≃ₐ[K] L, (X - C (σ x))
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => by simp [AlgEquiv.mul_apply])
  refine (isIntegral_subalgebra_iff_exists_monic _ x).2 ⟨p, hpm, fun j => mem_intersectionWithBase.2 ⟨?_, ?_⟩, hp0⟩
  · rw [← hpq, coeff_map]; exact (q.coeff j).2
  · rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro τ
    have := congrArg (fun r => r.coeff j) (hfix τ)
    simpa [coeff_map] using this

end Galois

section Loc

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem mem_of_isIntegral_intersectionWithBase (S : Subalgebra k L) [IsIntegrallyClosed S]
    (hfrac : ∀ x : L, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b) {x : L} (hx : IsIntegral (intersectionWithBase (K := K) S) x) :
    x ∈ S := by
  have : IsFractionRing S L := isFractionRing_of_forall_eq_div S hfrac
  have h1 : IsIntegral S x := isIntegral_subalgebra_mono (show intersectionWithBase (K := K) S ≤ S from inf_le_left) hx
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := S) (K := L)).1 h1
  rw [← hy]; exact y.2

def integralFractions (S : Subalgebra k L) : Set L :=
  {z | ∃ a b : L, IsIntegral (intersectionWithBase (K := K) S) a ∧ IsIntegral (intersectionWithBase (K := K) S) b ∧ IsUnitIn S b ∧ z = a / b}

theorem integral_mem_integralFractions (S : Subalgebra k L) {a : L} (ha : IsIntegral (intersectionWithBase (K := K) S) a) : a ∈ integralFractions (K := K) S :=
  ⟨a, 1, ha, isIntegral_one, isUnitIn_one S, (div_one a).symm⟩

def integralFractionsSubalgebra (S : Subalgebra k L) : Subalgebra k L where
  carrier := integralFractions (K := K) S
  mul_mem' := by
    rintro _ _ ⟨a, b, ha, hb, hbu, rfl⟩ ⟨a', b', ha', hb', hbu', rfl⟩
    exact ⟨a * a', b * b', ha.mul ha', hb.mul hb', isUnitIn_mul hbu hbu', by rw [mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, b, ha, hb, hbu, rfl⟩ ⟨a', b', ha', hb', hbu', rfl⟩
    exact ⟨a * b' + b * a', b * b', (ha.mul hb').add (hb.mul ha'), hb.mul hb', isUnitIn_mul hbu hbu',
      div_add_div _ _ hbu.2.1 hbu'.2.1⟩
  algebraMap_mem' := fun c => integral_mem_integralFractions S (by
    have : algebraMap k L c ∈ intersectionWithBase (K := K) S := (intersectionWithBase (K := K) S).algebraMap_mem c
    exact isIntegral_algebraMap (R := intersectionWithBase (K := K) S) (x := ⟨_, this⟩))

theorem mem_integralFractionsSubalgebra {S : Subalgebra k L} {z : L} : z ∈ integralFractionsSubalgebra (K := K) S ↔ z ∈ integralFractions (K := K) S := Iff.rfl

theorem inverse_mem_integralFractions {S : Subalgebra k L} {t : L} (ht : t ∈ integralFractions (K := K) S) (hu : IsUnitIn S t) :
    t⁻¹ ∈ integralFractions (K := K) S := by
  obtain ⟨a, b, ha, hb, hbu, rfl⟩ := ht
  have hb0 := hbu.2.1
  have hau : IsUnitIn S a := by
    have : a = a / b * b := by rw [div_mul_cancel₀ _ hb0]
    rw [this]; exact isUnitIn_mul hu hbu
  exact ⟨b, a, hb, ha, hau, by rw [inv_div]⟩

theorem integralFractions_isIntegrallyClosedIn (S : Subalgebra k L) {x : L} (hx : IsIntegral (integralFractionsSubalgebra (K := K) S) x) :
    x ∈ integralFractions (K := K) S := by
  classical
  obtain ⟨p, hm, hc, h0⟩ := (isIntegral_subalgebra_iff_exists_monic _ x).1 hx
  have hc' : ∀ j, ∃ a b : L, IsIntegral (intersectionWithBase (K := K) S) a ∧ IsIntegral (intersectionWithBase (K := K) S) b ∧ IsUnitIn S b ∧
      p.coeff j = a / b := fun j => hc j
  choose a b ha hb hbu hab using hc'
  set n := p.natDegree with hn
  let c : L := ∏ i ∈ Finset.range (n + 1), b i
  have hcU : IsUnitIn S c := Finset.prod_induction _ (IsUnitIn S) (fun _ _ => isUnitIn_mul) (isUnitIn_one S) (fun i _ => hbu i)
  have hcI : IsIntegral (intersectionWithBase (K := K) S) c := IsIntegral.prod _ (fun i _ => hb i)
  let Cl := integralClosure (intersectionWithBase (K := K) S) L
  have hcl : IsIntegral Cl (c * x) := by
    refine (isIntegral_subalgebra_iff_exists_monic Cl _).2 ⟨p.scaleRoots c, (monic_scaleRoots_iff c).2 hm, fun i => ?_, ?_⟩
    · rw [coeff_scaleRoots, mem_integralClosure_iff]
      rcases lt_trichotomy i n with hi | hi | hi
      · have hcb : c = b i * ∏ l ∈ (Finset.range (n + 1)).erase i, b l :=
          (Finset.mul_prod_erase _ _ (Finset.mem_range.2 (by omega))).symm
        have hk : n - i = (n - i - 1) + 1 := by omega
        have hb0 := (hbu i).2.1
        have e1 : a i / b i * c = a i * ∏ l ∈ (Finset.range (n + 1)).erase i, b l := by
          rw [hcb, ← mul_assoc, div_mul_cancel₀ _ hb0]
        have : p.coeff i * c ^ (n - i) =
            a i * (∏ l ∈ (Finset.range (n + 1)).erase i, b l) * c ^ (n - i - 1) := by
          rw [hk, pow_succ', hab i, ← mul_assoc, e1, Nat.add_sub_cancel]
        rw [← hn, this]
        exact ((ha i).mul (IsIntegral.prod _ (fun l _ => hb l))).mul (hcI.pow _)
      · subst hi
        rw [← hn, hm.coeff_natDegree, Nat.sub_self, pow_zero, one_mul]; exact isIntegral_one
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]; exact isIntegral_zero
    · rw [scaleRoots_eval_mul, h0, mul_zero]
  let R := intersectionWithBase (K := K) S
  letI : CommRing R := R.toCommRing
  letI : CommRing Cl := Cl.toCommRing
  letI aRC : Algebra R Cl := Cl.algebra
  letI aCF : Algebra Cl L := Cl.toAlgebra
  letI aRF : Algebra R L := R.toAlgebra
  letI : @IsScalarTower R Cl L aRC.toSMul aCF.toSMul aRF.toSMul :=
    @IsScalarTower.of_algebraMap_eq R Cl L R.toCommSemiring Cl.toCommSemiring
      inferInstance aRC aCF aRF (fun _ => rfl)
  letI : Algebra.IsIntegral R Cl := integralClosure.algebraIsIntegral
  have hq : IsIntegral R (c * x) := isIntegral_trans (A := Cl) (c * x) hcl
  exact ⟨c * x, c, hq, hcI, hcU, (mul_div_cancel_left₀ x hcU.2.1).symm⟩

end Loc

section Steps

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L]

theorem subset_integralFractions [CharZero k] (S At : Subalgebra k L) [IsLocalRing S] [IsIntegrallyClosed S]
    (hfrac : ∀ x : L, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b)
    (hAtS : At ≤ S) (hAtC : ∀ x ∈ At, IsIntegral (intersectionWithBase (K := K) S) x) (Jt : Set L)
    (hJst : ∀ σ : L ≃ₐ[K] L, ∀ x ∈ Jt, σ x ∈ (Submodule.span At Jt : Set L))
    (ha : S ∈ normalizedBlowup (spec At) (fun R => spanIn R Jt)) :
    ∀ z ∈ S, z ∈ integralFractions (K := K) S := by
  classical
  obtain ⟨R, ⟨p0, hp0, hR⟩, j, hj, hj0, B, hB, ⟨q, hq, hSq⟩, hdom⟩ := ha
  have hCS : ∀ x, IsIntegral (intersectionWithBase (K := K) S) x → x ∈ S := fun x hx => mem_of_isIntegral_intersectionWithBase S hfrac hx
  have hRS : R ≤ S := hdom.1
  have hBS : B ≤ S := by
    intro x hx; rw [hSq]; exact Algebra.subset_adjoin (Or.inl hx)
  have hinvS : ∀ b : B, b ∉ q → ((b : L))⁻¹ ∈ S := by
    intro b hb; rw [hSq]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  set D := Algebra.adjoin k ((R : Set L) ∪ (fun f => f / j) '' spanIn R Jt) with hD
  have hDB : D ≤ B := by
    intro d hd; rw [hB]
    exact Algebra.subset_adjoin (isIntegral_algebraMap (R := D) (x := ⟨d, hd⟩))
  have hdivS : ∀ f ∈ spanIn R Jt, f / j ∈ S := fun f hf =>
    hBS (hDB (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hJspan : Jt ⊆ spanIn R Jt := Submodule.subset_span
  have hspanAt : ∀ y ∈ Submodule.span At Jt, y / j ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hdivS x (hJspan hx)
    | zero => rw [zero_div]; exact S.zero_mem
    | add x y _ _ hx hy => rw [add_div]; exact S.add_mem hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact S.mul_mem (hAtS a.2) hx
  have hA : ∀ σ : L ≃ₐ[K] L, ∀ f ∈ Jt, σ f / j ∈ S := fun σ f hf => hspanAt _ (hJst σ f hf)
  have hσk : ∀ (σ : L ≃ₐ[K] L) (c : k), σ (algebraMap k L c) = algebraMap k L c := fun σ c => by
    rw [IsScalarTower.algebraMap_apply k K L, σ.commutes]
  let V : Submodule k L := Submodule.span k Jt
  have hAV : ∀ σ : L ≃ₐ[K] L, ∀ v ∈ V, σ v / j ∈ S := by
    intro σ v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact hA σ x hx
    | zero => rw [_root_.map_zero, zero_div]; exact S.zero_mem
    | add x y _ _ hx hy => rw [_root_.map_add, add_div]; exact S.add_mem hx hy
    | smul c x _ hx => rw [Algebra.smul_def, _root_.map_mul, hσk, mul_div_assoc]; exact S.mul_mem (S.algebraMap_mem c) hx

  have hB' : ∀ σ : L ≃ₐ[K] L, ∃ f ∈ Jt, IsUnitIn S (σ f / j) := by
    intro σ
    by_contra hcon
    push Not at hcon
    have hnon : ∀ y ∈ Submodule.span S ((σ : L → L) '' Jt), y / j ∈ S ∧ ¬ IsUnitIn S (y / j) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f, hf, rfl⟩ := hx
        exact ⟨hA σ f hf, hcon f hf⟩
      | zero => rw [zero_div]; exact ⟨S.zero_mem, fun h => h.2.1 rfl⟩
      | add x y _ _ hx hy => rw [add_div]; exact ⟨S.add_mem hx.1 hy.1, not_isUnitIn_add hx.1 hy.1 hx.2 hy.2⟩
      | smul s x _ hx =>
        rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact ⟨S.mul_mem s.2 hx.1, not_isUnitIn_mul s.2 hx.1 hx.2⟩
    have hmapAt : ∀ y ∈ Submodule.span At Jt, σ y ∈ Submodule.span S ((σ : L → L) '' Jt) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero => rw [_root_.map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [_root_.map_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        have haS : σ (a : L) ∈ S := hCS _ (isIntegral_algEquiv_of_isIntegral_intersectionWithBase S σ (hAtC a a.2))
        rw [Subalgebra.smul_def, smul_eq_mul, _root_.map_mul]
        have : σ (a : L) * σ x = (⟨σ a, haS⟩ : S) • σ x := by rw [Subalgebra.smul_def, smul_eq_mul]
        rw [this]; exact Submodule.smul_mem _ _ hx
    have hJsub : ∀ f ∈ Jt, f ∈ Submodule.span S ((σ : L → L) '' Jt) := by
      intro f hf
      have := hmapAt _ (hJst σ.symm f hf)
      rwa [AlgEquiv.apply_symm_apply] at this
    have hRsub : ∀ y ∈ Submodule.span R Jt, y ∈ Submodule.span S ((σ : L → L) '' Jt) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact hJsub x hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        have : r • x = (⟨r, hRS r.2⟩ : S) • x := by rw [Subalgebra.smul_def, Subalgebra.smul_def]
        rw [this]; exact Submodule.smul_mem _ _ hx
    have hjmem : j ∈ Submodule.span S ((σ : L → L) '' Jt) := hRsub j hj
    have := (hnon j hjmem).2
    rw [div_self hj0] at this
    exact this (isUnitIn_one S)

  let P : (L ≃ₐ[K] L) → Submodule k V := fun σ =>
    { carrier := {v | ¬ IsUnitIn S (σ (v : L) / j)}
      add_mem' := fun {v w} hv hw => by
        show ¬ IsUnitIn S (σ ((v : L) + (w : L)) / j)
        rw [_root_.map_add, add_div]; exact not_isUnitIn_add (hAV σ v v.2) (hAV σ w w.2) hv hw
      zero_mem' := by
        show ¬ IsUnitIn S (σ (0 : L) / j)
        rw [_root_.map_zero, zero_div]; exact fun h => h.2.1 rfl
      smul_mem' := fun c v hv => by
        show ¬ IsUnitIn S (σ (c • (v : L)) / j)
        rw [Algebra.smul_def, _root_.map_mul, hσk, mul_div_assoc]
        exact not_isUnitIn_mul (S.algebraMap_mem c) (hAV σ v v.2) hv }
  have hne : ∀ σ, P σ ≠ ⊤ := by
    intro σ htop
    obtain ⟨f, hf, hu⟩ := hB' σ
    have : (⟨f, Submodule.subset_span hf⟩ : V) ∈ P σ := htop ▸ Submodule.mem_top
    exact this hu
  have hex : ∃ v : V, ∀ σ, v ∉ P σ := by
    by_contra h
    push Not at h
    have hcov : ⋃ σ, (P σ : Set V) = Set.univ := Set.eq_univ_of_forall (fun v => Set.mem_iUnion.2 (h v))
    obtain ⟨σ, hσ⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
    exact hne σ hσ
  obtain ⟨v, hv⟩ := hex
  set g : L := (v : L) with hgdef
  have hg : ∀ σ : L ≃ₐ[K] L, IsUnitIn S (σ g / j) := fun σ => by
    have := hv σ
    simp only [P, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, not_not] at this
    exact this
  have hg1 : IsUnitIn S (g / j) := by simpa using hg 1
  have hg0 : g ≠ 0 := fun h => hg1.2.1 (by rw [h, zero_div])

  have hfC : ∀ f ∈ Jt, IsIntegral (intersectionWithBase (K := K) S) (f / g) := by
    intro f hf
    refine isIntegral_intersectionWithBase_of_conj_mem S (fun τ => ?_)
    have hτg : τ g ≠ 0 := fun h => (hg τ).2.1 (by rw [h, zero_div])
    rw [map_div₀, ← div_div_div_cancel_right₀ hj0 (τ f) (τ g), div_eq_mul_inv]
    exact S.mul_mem (hA τ f hf) (hg τ).2.2

  have hRT : R ≤ integralFractionsSubalgebra (K := K) S := by
    rw [hR]
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact integral_mem_integralFractions S (hAtC x hx)
    · have hbR : ((b : L))⁻¹ ∈ R := by rw [hR]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      exact inverse_mem_integralFractions (integral_mem_integralFractions S (hAtC b b.2))
        ⟨hAtS b.2, coe_ne_zero_of_not_mem_ideal b hb, hRS hbR⟩
  have hspanR : ∀ y ∈ spanIn R Jt, y / g ∈ integralFractions (K := K) S := by
    intro y hy
    have hy' : y ∈ Submodule.span R Jt := hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem x hx => exact integral_mem_integralFractions S (hfC x hx)
    | zero => rw [zero_div]; exact (integralFractionsSubalgebra (K := K) S).zero_mem
    | add x y _ _ hx hy => rw [add_div]; exact (integralFractionsSubalgebra (K := K) S).add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact (integralFractionsSubalgebra (K := K) S).mul_mem (hRT r.2) hx
  have hjgT : j / g ∈ integralFractions (K := K) S := hspanR j hj
  have hjgU : IsUnitIn S (j / g) := by have := isUnitIn_inverse hg1; rwa [inv_div] at this
  have hgjT : g / j ∈ integralFractions (K := K) S := by have := inverse_mem_integralFractions hjgT hjgU; rwa [inv_div] at this
  have hyj : ∀ y ∈ spanIn R Jt, y / j ∈ integralFractions (K := K) S := by
    intro y hy
    have : y / j = y / g * (g / j) := by rw [div_mul_div_cancel₀ hg0]
    rw [this]; exact (integralFractionsSubalgebra (K := K) S).mul_mem (hspanR y hy) hgjT
  have hDT : D ≤ integralFractionsSubalgebra (K := K) S := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hRT hx
    · exact hyj y hy
  have hBT : B ≤ integralFractionsSubalgebra (K := K) S := by
    rw [hB]
    refine Algebra.adjoin_le ?_
    intro x hx
    exact integralFractions_isIntegrallyClosedIn S (isIntegral_subalgebra_mono hDT hx)
  have hST : Desingularization.LogRegularModels.localizationAt B q ≤ integralFractionsSubalgebra (K := K) S := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hBT hx
    · exact inverse_mem_integralFractions (hBT b.2) ⟨hBS b.2, coe_ne_zero_of_not_mem_ideal b hb, hinvS b hb⟩
  intro z hz
  exact hST (hSq ▸ hz)

theorem inf_subfield_eq_localisation_of_integralFractions (S : Subalgebra k L) [IsLocalRing S] [IsIntegrallyClosed S]
    (hfrac : ∀ x : L, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b) (hST : ∀ z ∈ S, z ∈ integralFractions (K := K) S)
    (K' : IntermediateField K L) {z : L} (hz : z ∈ S) (hzK : z ∈ K') :
    ∃ a b : L, a ∈ K' ∧ IsIntegral (intersectionWithBase (K := K) S) a ∧ b ∈ K' ∧ IsIntegral (intersectionWithBase (K := K) S) b ∧ IsUnitIn S b ∧
      z = a / b := by
  classical
  have hCS : ∀ x, IsIntegral (intersectionWithBase (K := K) S) x → x ∈ S := fun x hx => mem_of_isIntegral_intersectionWithBase S hfrac hx
  let Cl := integralClosure (intersectionWithBase (K := K) S) L
  have hint : ∀ c : Cl, IsIntegral (intersectionWithBase (K := K) S) (c : L) := fun c => (mem_integralClosure_iff _ _).1 c.2
  let φ : (L ≃ₐ[K] L) → (Cl →+* S) := fun σ =>
    { toFun := fun c => ⟨σ c, hCS _ (isIntegral_algEquiv_of_isIntegral_intersectionWithBase S σ (hint c))⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hφ : ∀ σ c, ((φ σ c : S) : L) = σ (c : L) := fun _ _ => rfl
  let P : (L ≃ₐ[K'] L) → Ideal Cl := fun σ => (IsLocalRing.maximalIdeal S).comap (φ (σ.restrictScalars K))
  have hP : ∀ σ, (P σ).IsPrime := fun σ => Ideal.comap_isPrime _ _
  let I : Ideal Cl :=
    { carrier := {c | IsIntegral (intersectionWithBase (K := K) S) ((c : L) * z)}
      add_mem' := fun {a b} ha hb => by
        show IsIntegral _ (((a : L) + b) * z); rw [add_mul]; exact ha.add hb
      zero_mem' := by show IsIntegral _ ((0 : L) * z); rw [zero_mul]; exact isIntegral_zero
      smul_mem' := fun c x hx => by
        show IsIntegral _ (((c : L) * x) * z); rw [mul_assoc]; exact (hint c).mul hx }
  obtain ⟨a, b, ha, hb, hbu, hab⟩ := hST z hz
  have hazb : a = z * b := by rw [hab, div_mul_cancel₀ _ hbu.2.1]
  have hnot : ∀ σ : L ≃ₐ[K'] L, ¬ (I ≤ P σ) := by
    intro σ hle
    let c : Cl := ⟨σ.symm b, (mem_integralClosure_iff _ _).2 (isIntegral_algEquiv_of_isIntegral_intersectionWithBase S (σ.symm.restrictScalars K) hb)⟩
    have hzfix : σ.symm z = z := σ.symm.commutes (⟨z, hzK⟩ : K')
    have hcI : c ∈ I := by
      show IsIntegral _ (σ.symm b * z)
      have : σ.symm b * z = σ.symm a := by rw [hazb, _root_.map_mul, hzfix, mul_comm]
      rw [this]; exact isIntegral_algEquiv_of_isIntegral_intersectionWithBase S (σ.symm.restrictScalars K) ha
    have h1 : φ (σ.restrictScalars K) c ∈ IsLocalRing.maximalIdeal S := hle hcI
    have h2 : IsUnitIn S ((φ (σ.restrictScalars K) c : S) : L) := by
      rw [hφ]
      show IsUnitIn S (σ (σ.symm b))
      rw [AlgEquiv.apply_symm_apply]; exact hbu
    exact h1 ((isUnitIn_iff_isUnit S _).1 h2)
  have hnc : ¬ ((I : Set Cl) ⊆ ⋃ σ ∈ ((Finset.univ : Finset (L ≃ₐ[K'] L)) : Set (L ≃ₐ[K'] L)), (P σ : Set Cl)) := by
    rw [Ideal.subset_union_prime 1 1 (fun σ _ _ _ => hP σ)]
    rintro ⟨σ, -, hσ⟩; exact hnot σ hσ
  obtain ⟨d, hdI, hdP⟩ := Set.not_subset.1 hnc
  have hdU : ∀ σ : L ≃ₐ[K'] L, IsUnitIn S (σ (d : L)) := by
    intro σ
    have h1 : d ∉ P σ := fun h => hdP (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ σ)) h)
    have h2 : φ (σ.restrictScalars K) d ∉ IsLocalRing.maximalIdeal S := h1
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at h2
    exact (isUnitIn_iff_isUnit S _).2 h2
  have hdint : ∀ σ : L ≃ₐ[K'] L, IsIntegral (intersectionWithBase (K := K) S) (σ (d : L)) := fun σ =>
    isIntegral_algEquiv_of_isIntegral_intersectionWithBase S (σ.restrictScalars K) (hint d)
  set bb : L := ∏ σ : L ≃ₐ[K'] L, σ (d : L) with hbb
  have hbbK : bb ∈ K' := by
    have : bb ∈ Set.range (algebraMap K' L) := by
      rw [IsGalois.mem_range_algebraMap_iff_fixed]
      intro τ
      rw [hbb, _root_.map_prod]
      exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => by simp [AlgEquiv.mul_apply])
    obtain ⟨y, hy⟩ := this; rw [← hy]; exact y.2
  have hbbI : IsIntegral (intersectionWithBase (K := K) S) bb := IsIntegral.prod _ (fun σ _ => hdint σ)
  have hbbU : IsUnitIn S bb := Finset.prod_induction _ (IsUnitIn S) (fun _ _ => isUnitIn_mul) (isUnitIn_one S) (fun σ _ => hdU σ)
  have hbbz : IsIntegral (intersectionWithBase (K := K) S) (bb * z) := by
    have : bb * z = ((d : L) * z) * ∏ σ ∈ (Finset.univ : Finset (L ≃ₐ[K'] L)).erase 1, σ (d : L) := by
      rw [hbb, ← Finset.mul_prod_erase Finset.univ (fun σ : L ≃ₐ[K'] L => σ (d : L)) (Finset.mem_univ 1),
        AlgEquiv.one_apply]
      ring
    rw [this]; exact (show IsIntegral _ ((d : L) * z) from hdI).mul (IsIntegral.prod _ (fun σ _ => hdint σ))
  exact ⟨bb * z, bb, K'.mul_mem hbbK hzK, hbbz, hbbK, hbbI, hbbU, (mul_div_cancel_left₀ _ hbbU.2.1).symm⟩

theorem inf_subfield_isLocalisedNormalisation [CharZero k] (S At : Subalgebra k L) [IsLocalRing S] [IsIntegrallyClosed S]
    (hfrac : ∀ x : L, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b)
    (hAtS : At ≤ S) (hAtC : ∀ x ∈ At, IsIntegral (intersectionWithBase (K := K) S) x) (Jt : Set L)
    (hJst : ∀ σ : L ≃ₐ[K] L, ∀ x ∈ Jt, σ x ∈ (Submodule.span At Jt : Set L))
    (ha : S ∈ normalizedBlowup (spec At) (fun R => spanIn R Jt)) (K' : IntermediateField K L) :
    (∀ x : L, IsIntegral (intersectionWithBase (K := K) S) x → x ∈ S) ∧
    ∀ z ∈ S, z ∈ K' → ∃ a b : L, a ∈ K' ∧ IsIntegral (intersectionWithBase (K := K) S) a ∧ b ∈ K' ∧
      IsIntegral (intersectionWithBase (K := K) S) b ∧ IsUnitIn S b ∧ z = a / b :=
  ⟨fun _ hx => mem_of_isIntegral_intersectionWithBase S hfrac hx,
    fun _ hz hzK => inf_subfield_eq_localisation_of_integralFractions S hfrac (subset_integralFractions S At hfrac hAtS hAtC Jt hJst ha) K' hz hzK⟩

end Steps

end Foliation.Curves.LocalToGlobal
