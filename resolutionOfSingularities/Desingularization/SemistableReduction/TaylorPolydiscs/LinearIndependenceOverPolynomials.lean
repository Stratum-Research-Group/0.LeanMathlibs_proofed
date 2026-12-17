import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.TaylorPolydiscs.ReducedAction
open scoped Cardinal

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction

section
variable {κ M : Type*} [Field κ] [AddCommGroup M] [Module κ M]

lemma apply_sub_mem_span_Iio_of_mem_span_Iio_succ (a : ℕ → M) {γ : M →ₗ[κ] M}
    (htri : ∀ s, γ (a s) - a s ∈ Submodule.span κ (a '' Set.Iio s)) (t : ℕ) {w : M}
    (hw : w ∈ Submodule.span κ (a '' Set.Iio (t + 1))) :
    γ w - w ∈ Submodule.span κ (a '' Set.Iio t) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    have hs' : s ≤ t := Nat.lt_succ_iff.1 hs
    exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio_iff.2 hs')) (htri s)
  | zero => simp
  | add x y _ _ h1 h2 =>
    have : γ (x + y) - (x + y) = (γ x - x) + (γ y - y) := by rw [map_add]; abel
    rw [this]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h1 =>
    have : γ (c • x) - c • x = c • (γ x - x) := by rw [map_smul, smul_sub]
    rw [this]; exact Submodule.smul_mem _ _ h1

lemma exists_ne_zero_forall_apply_eq_self_of_unitriangular (a : ℕ → M) (T : Set (M →ₗ[κ] M))
    (htri : ∀ γ ∈ T, ∀ s, γ (a s) - a s ∈ Submodule.span κ (a '' Set.Iio s))
    (U : Submodule κ M) (N : ℕ) (hU : U ≤ Submodule.span κ (a '' Set.Iio N)) (hne : U ≠ ⊥)
    (hst : ∀ γ ∈ T, ∀ u ∈ U, γ u ∈ U) :
    ∃ u ∈ U, u ≠ 0 ∧ ∀ γ ∈ T, γ u = u := by
  classical
  have hex : ∃ t, ∃ u ∈ U, u ≠ 0 ∧ u ∈ Submodule.span κ (a '' Set.Iio t) := by
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).1 hne
    exact ⟨N, u, hu, hu0, hU hu⟩
  obtain ⟨u, hu, hu0, hut⟩ := Nat.find_spec hex
  refine ⟨u, hu, hu0, fun γ hγ => ?_⟩
  rcases hN : Nat.find hex with _ | t
  · rw [hN, Set.Iio, show {x : ℕ | x < 0} = ∅ by ext; simp, Set.image_empty,
      Submodule.span_empty, Submodule.mem_bot] at hut
    exact absurd hut hu0
  · rw [hN] at hut
    have h1 := apply_sub_mem_span_Iio_of_mem_span_Iio_succ a (htri γ hγ) t hut
    by_contra hne'
    have hmin := Nat.find_min hex (show t < Nat.find hex by omega)
    exact hmin ⟨γ u - u, Submodule.sub_mem _ (hst γ hγ u hu) hu, sub_ne_zero.2 hne', h1⟩

end

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A]

lemma eq_algebraMap_of_forall_apply_eq_self (Γ : Subgroup (A ≃ₐ[κ] A)) (o : A →ₐ[κ] κ)
    (hdense : ∀ f : A, (∀ g ∈ Γ, o (g f) = 0) → f = 0) {d : A} (hd : ∀ g ∈ Γ, g d = d) :
    d = algebraMap κ A (o d) := by
  refine sub_eq_zero.1 (hdense _ fun g hg => ?_)
  rw [map_sub, hd g hg, AlgEquiv.commutes, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, sub_self]

end

section
variable {F R : Type*} [CommRing F] [CommRing R] [Algebra F R]

def LinearIndependentOverPolynomials {n r : ℕ} (ξ : Fin n → R) (y : Fin r → R) : Prop :=
  ∀ c : Fin r → MvPolynomial (Fin n) F, ∑ i, MvPolynomial.aeval ξ (c i) * y i = 0 → ∀ i, c i = 0

lemma map_aeval_eq_aeval_comp {B : Type*} [CommRing B] [Algebra F B] (φ : R →ₐ[F] B) {ι : Type*} (x : ι → R)
    (p : MvPolynomial ι F) : φ (MvPolynomial.aeval x p) = MvPolynomial.aeval (fun i => φ (x i)) p := by
  have := congrArg (fun f => f p) (MvPolynomial.comp_aeval (R := F) x φ)
  simpa using this

lemma exists_finite_family_spanning_over_polynomials {n : ℕ} (ξ : Fin n → R) (S : Set R) (D : ℕ)
    (hD : ∀ r (y : Fin r → R), (∀ i, y i ∈ S) → LinearIndependentOverPolynomials (F := F) ξ y → r ≤ D) :
    ∃ (r : ℕ) (b : Fin r → R), (∀ i, b i ∈ S) ∧ ∀ f ∈ S, ∃ q : MvPolynomial (Fin n) F, q ≠ 0 ∧
      ∃ c : Fin r → MvPolynomial (Fin n) F,
        MvPolynomial.aeval ξ q * f = ∑ i, MvPolynomial.aeval ξ (c i) * b i := by
  classical
  let Q : ℕ → Prop := fun r => ∃ y : Fin r → R, (∀ i, y i ∈ S) ∧ LinearIndependentOverPolynomials (F := F) ξ y
  have hQ0 : Q 0 := ⟨Fin.elim0, fun i => i.elim0, fun c _ i => i.elim0⟩
  set r := Nat.findGreatest Q D with hr
  obtain ⟨b, hbS, hbi⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le D) hQ0
  refine ⟨r, b, hbS, fun f hf => ?_⟩
  have hnot : ¬ LinearIndependentOverPolynomials (F := F) ξ (Fin.snoc b f : Fin (r + 1) → R) := by
    intro hind
    have hle := hD (r + 1) _ (fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hf
      · simpa using hbS j) hind
    exact Nat.findGreatest_is_greatest (P := Q) (Nat.lt_succ_self r) hle
      ⟨_, fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using hf
        · simpa using hbS j, hind⟩
  unfold LinearIndependentOverPolynomials at hnot
  push Not at hnot
  obtain ⟨c, hc, i0, hi0⟩ := hnot
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hlast : c (Fin.last r) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul, add_zero] at hc
    have := hbi (fun i => c (Fin.castSucc i)) hc
    refine hi0 ?_
    refine Fin.lastCases h0 (fun j => this j) i0
  refine ⟨c (Fin.last r), hlast, fun i => -c (Fin.castSucc i), ?_⟩
  simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right hc

lemma isAlgebraic_adjoin_of_bounded_independent {n : ℕ} (ξ : Fin n → R) (hξ : AlgebraicIndependent F ξ) (D : ℕ)
    (hD : ∀ r (y : Fin r → R), LinearIndependentOverPolynomials (F := F) ξ y → r ≤ D) (f : R) :
    IsAlgebraic (Algebra.adjoin F (Set.range ξ)) f := by
  classical
  have hnot : ¬ LinearIndependentOverPolynomials (F := F) ξ (fun i : Fin (D + 1) => f ^ (i : ℕ)) := fun h =>
    by have := hD _ _ h; omega
  unfold LinearIndependentOverPolynomials at hnot
  push Not at hnot
  obtain ⟨c, hc, i0, hi0⟩ := hnot
  let cc : Fin (D + 1) → Algebra.adjoin F (Set.range ξ) := fun i =>
    ⟨MvPolynomial.aeval ξ (c i), by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨c i, rfl⟩⟩
  refine ⟨∑ i : Fin (D + 1), Polynomial.monomial (i : ℕ) (cc i), ?_, ?_⟩
  · intro h0
    have := congrArg (fun q => Polynomial.coeff q (i0 : ℕ)) h0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [if_neg (fun h => hj (Fin.ext h))])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at this
    have h2 : MvPolynomial.aeval ξ (c i0) = 0 := congrArg Subtype.val this
    exact hi0 ((injective_iff_map_eq_zero _).1 hξ _ h2)
  · rw [map_sum]
    simp only [Polynomial.aeval_monomial]
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl

end

section
variable {κ R : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R]

lemma card_eq_of_algebraicIndependent_of_adjoin_eq_top {n n' : ℕ} (ξ : Fin n → R) (hξ : AlgebraicIndependent κ ξ)
    (hξa : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range ξ)) R) (x : Fin n' → R)
    (hx : AlgebraicIndependent κ x) (hxa : Algebra.adjoin κ (Set.range x) = ⊤) : n = n' := by
  have b1 : IsTranscendenceBasis κ ξ := hξ.isTranscendenceBasis_iff_isAlgebraic.2 hξa
  have b2 : IsTranscendenceBasis κ x := hx.isTranscendenceBasis_iff_isAlgebraic.2 (by
    constructor; intro a
    have ha : a ∈ Algebra.adjoin κ (Set.range x) := by rw [hxa]; trivial
    exact (isAlgebraic_algebraMap (R := Algebra.adjoin κ (Set.range x)) ⟨a, ha⟩))
  have := b1.cardinalMk_eq b2
  simpa using this

lemma algebraicIndependent_of_adjoin_range_eq_top {n : ℕ} (ξ : Fin n → R) (hξ : AlgebraicIndependent κ ξ)
    (hξa : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range ξ)) R) (y : Fin n → R)
    (hy : Algebra.adjoin κ (Set.range y) = ⊤) : AlgebraicIndependent κ y := by
  have b1 : IsTranscendenceBasis κ ξ := hξ.isTranscendenceBasis_iff_isAlgebraic.2 hξa
  have htr := b1.lift_cardinalMk_eq_trdeg
  have : FaithfulSMul κ R := (faithfulSMul_iff_algebraMap_injective κ R).2 hξ.algebraMap_injective
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range y)) R := by
    constructor; intro a
    have ha : a ∈ Algebra.adjoin κ (Set.range y) := by rw [hy]; trivial
    exact (isAlgebraic_algebraMap (R := Algebra.adjoin κ (Set.range y)) ⟨a, ha⟩)
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite κ y
    (by rw [← htr])).1

end

end Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction
