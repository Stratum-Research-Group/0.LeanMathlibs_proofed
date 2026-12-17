import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FrobeniusMonomialExpansion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation.PBasisKaehler

open Finset

section

variable {A : Type*} [CommRing A] (p : ℕ) [hp : Fact p.Prime] [CharP A p]

theorem isUnit_natCast_of_pos_of_lt_char {m : ℕ} (h0 : 0 < m) (hm : m < p) : IsUnit (m : A) := by
  have hz : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd; exact absurd (Nat.le_of_dvd h0 hd) (by omega)
  have := (isUnit_iff_ne_zero.mpr hz).map (ZMod.castHom (dvd_refl p) A)
  simpa using this

theorem derivation_apply_pow_char_eq_zero (D : Derivation ℤ A A) (a : A) : D (a ^ p) = 0 := by
  rw [Derivation.leibniz_pow]
  simp [nsmul_eq_mul, CharP.cast_eq_zero]

theorem derivation_prod_eq_zero_of_forall (D : Derivation ℤ A A) {ι : Type*} (s : Finset ι) (f : ι → A)
    (h : ∀ i ∈ s, D (f i) = 0) : D (∏ i ∈ s, f i) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [prod_cons, Derivation.leibniz, h a (mem_cons_self a s),
      ih (fun i hi => h i (mem_cons_of_mem hi))]
    simp

theorem coeff_eq_zero_of_sum_pow_mul_eq_zero (D : Derivation ℤ A A) (x : A) (hx : D x = 1) :
    ∀ n : ℕ, n ≤ p → ∀ g : ℕ → A, (∀ k, D (g k) = 0) →
      ∑ k ∈ range n, x ^ k * g k = 0 → ∀ k < n, g k = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ k hk; omega
  | succ n ih =>
    intro hn g hg hs
    have hterm : ∀ k, D (x ^ (k + 1) * g (k + 1)) = x ^ k * (((k + 1 : ℕ) : A) * g (k + 1)) := by
      intro k
      rw [Derivation.leibniz, Derivation.leibniz_pow, hg, hx]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, zero_add, mul_one, Nat.add_sub_cancel]
      ring
    have h0 : D (x ^ 0 * g 0) = 0 := by rw [pow_zero, one_mul, hg]
    have hD : ∑ k ∈ range n, x ^ k * (((k + 1 : ℕ) : A) * g (k + 1)) = 0 := by
      have h1 := congrArg D hs
      rw [sum_range_succ', map_add, map_sum, h0, add_zero, map_zero] at h1
      simpa only [hterm] using h1
    have hg' : ∀ k, D (((k + 1 : ℕ) : A) * g (k + 1)) = 0 := by
      intro k; rw [Derivation.leibniz, hg, Derivation.map_natCast]; simp
    have ih' := ih (by omega) (fun k => ((k + 1 : ℕ) : A) * g (k + 1)) hg' hD
    have hpos : ∀ k < n, g (k + 1) = 0 := by
      intro k hk
      exact (isUnit_natCast_of_pos_of_lt_char p (A := A) (by omega) (by omega)).mul_right_eq_zero.mp (ih' k hk)
    intro k hk
    rcases k with _ | k
    · have h2 := hs
      rw [sum_range_succ', sum_eq_zero (fun j hj => by rw [hpos j (mem_range.mp hj), mul_zero]),
        zero_add, pow_zero, one_mul] at h2
      exact h2
    · exact hpos k (by omega)

theorem coeff_eq_zero_of_sum_mul_monomial_eq_zero : ∀ (d : ℕ) (t : Fin d → A) (D : Fin d → Derivation ℤ A A),
    (∀ i j, D i (t j) = if i = j then 1 else 0) →
    ∀ c : (Fin d → Fin p) → A, (∀ i α, D i (c α) = 0) →
    ∑ α, c α * NilpotentLifting.monomial t α = 0 → ∀ α, c α = 0 := by
  intro d
  induction d with
  | zero =>
    intro t D _ c _ hs α
    rw [Fintype.sum_eq_single α (fun β hβ => absurd (Subsingleton.elim β α) hβ)] at hs
    rw [NilpotentLifting.monomial, Fin.prod_univ_zero, mul_one] at hs
    exact hs
  | succ d ih =>
    intro t D hD c hc hs
    let g : Fin p → A := fun k =>
      ∑ α' : Fin d → Fin p, c (Fin.cons k α') * NilpotentLifting.monomial (fun j => t j.succ) α'
    have hsplit : ∑ α, c α * NilpotentLifting.monomial t α = ∑ k : Fin p, t 0 ^ (k : ℕ) * g k := by
      rw [← (Fin.consEquiv (fun _ => Fin p)).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl (fun k _ => ?_)
      simp only [g, mul_sum]
      refine sum_congr rfl (fun α' _ => ?_)
      rw [show (Fin.consEquiv (fun _ => Fin p)) (k, α') = Fin.cons k α' from rfl]
      simp only [NilpotentLifting.monomial, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    have hg0 : ∀ k, D 0 (g k) = 0 := by
      intro k
      simp only [g, map_sum]
      refine sum_eq_zero (fun α' _ => ?_)
      have hm : D 0 (NilpotentLifting.monomial (fun j => t j.succ) α') = 0 := by
        unfold NilpotentLifting.monomial
        refine derivation_prod_eq_zero_of_forall _ _ _ (fun j _ => ?_)
        rw [Derivation.leibniz_pow, hD, if_neg (Fin.succ_ne_zero j).symm]
        simp
      rw [Derivation.leibniz, hc, hm]; simp
    have hs' : ∑ k : Fin p, t 0 ^ (k : ℕ) * g k = 0 := hsplit ▸ hs
    have hsum : ∑ k ∈ range p, t 0 ^ k * (if h : k < p then g ⟨k, h⟩ else 0) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => t 0 ^ k * (if h : k < p then g ⟨k, h⟩ else 0)) p, ← hs']
      refine sum_congr rfl (fun k _ => ?_)
      simp [k.2]
    have hgz := coeff_eq_zero_of_sum_pow_mul_eq_zero p (D 0) (t 0) (by rw [hD, if_pos rfl]) p le_rfl
      (fun k => if h : k < p then g ⟨k, h⟩ else 0)
      (fun k => by by_cases h : k < p <;> simp [h, hg0]) hsum
    have hgk : ∀ k : Fin p, g k = 0 := fun k => by simpa [k.2] using hgz k k.2
    intro α
    have := ih (fun j => t j.succ) (fun i => D i.succ) (fun i j => by rw [hD]; simp [Fin.succ_inj])
      (fun α' => c (Fin.cons (α 0) α')) (fun i α' => hc _ _) (hgk (α 0)) (Fin.tail α)
    simpa [Fin.cons_self_tail] using this

theorem coeffs_eq_of_sum_pow_mul_monomial_eq [IsReduced A] {d : ℕ} (t : Fin d → A) (D : Fin d → Derivation ℤ A A)
    (hD : ∀ i j, D i (t j) = if i = j then 1 else 0) (c c' : (Fin d → Fin p) → A)
    (h : ∑ α, c α ^ p * NilpotentLifting.monomial t α = ∑ α, c' α ^ p * NilpotentLifting.monomial t α) : c = c' := by
  have hs : ∑ α, (c α - c' α) ^ p * NilpotentLifting.monomial t α = 0 := by
    simp only [sub_pow_char, sub_mul, sum_sub_distrib, h, sub_self]
  have := coeff_eq_zero_of_sum_mul_monomial_eq_zero p d t D hD (fun α => (c α - c' α) ^ p) (fun i α => derivation_apply_pow_char_eq_zero p (D i) _) hs
  funext α
  exact sub_eq_zero.mp (IsReduced.eq_zero _ ⟨p, this α⟩)

end

section

variable {A : Type*} [CommRing A] (p : ℕ) [hp : Fact p.Prime] [CharP A p]

theorem exists_eq_sum_pow_mul_monomial_of_span_D {d : ℕ} (t : Fin d → A) (hF : (frobenius A p).Finite)
    (hspan : Submodule.span A (Set.range fun i => KaehlerDifferential.D ℤ A (t i)) = ⊤) (a : A) :
    ∃ c : (Fin d → Fin p) → A, a = ∑ α, c α ^ p * NilpotentLifting.monomial t α := by
  classical
  letI : Algebra (MvPolynomial (Fin d) ℤ) A := (MvPolynomial.aeval t).toRingHom.toAlgebra
  have ht : ∀ i, t i = algebraMap (MvPolynomial (Fin d) ℤ) A (MvPolynomial.X i) := by
    intro i; simp [RingHom.algebraMap_toAlgebra]
  have hD0 : ∀ x : A, KaehlerDifferential.D (MvPolynomial (Fin d) ℤ) A x = 0 := by
    intro x
    have hx : KaehlerDifferential.D ℤ A x ∈
        Submodule.span A (Set.range fun i => KaehlerDifferential.D ℤ A (t i)) := hspan ▸ Submodule.mem_top
    have hm := Submodule.mem_map_of_mem (f := KaehlerDifferential.map ℤ (MvPolynomial (Fin d) ℤ) A A) hx
    rw [Submodule.map_span, KaehlerDifferential.map_D] at hm
    have hz : (KaehlerDifferential.map ℤ (MvPolynomial (Fin d) ℤ) A A) ''
        (Set.range fun i => KaehlerDifferential.D ℤ A (t i)) ⊆ {0} := by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [KaehlerDifferential.map_D, ht i, Algebra.algebraMap_self, RingHom.id_apply, Derivation.map_algebraMap]; rfl
    simpa using Submodule.span_mono hz hm
  have hU : Algebra.FormallyUnramified (MvPolynomial (Fin d) ℤ) A := by
    constructor
    have key : ∀ ω : Ω[A⁄MvPolynomial (Fin d) ℤ], ω = 0 := by
      intro ω
      have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D (MvPolynomial (Fin d) ℤ) A)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      have hz : Set.range (KaehlerDifferential.D (MvPolynomial (Fin d) ℤ) A) ⊆ {0} := by
        rintro _ ⟨x, rfl⟩; exact hD0 x
      simpa using Submodule.span_mono hz hω
    exact ⟨fun ω₁ ω₂ => by rw [key ω₁, key ω₂]⟩
  let Ap := Algebra.adjoin (MvPolynomial (Fin d) ℤ) (Set.range fun y : A => y ^ p)
  have : Algebra.FormallyUnramified Ap A :=
    Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial (Fin d) ℤ) Ap A
  have hpow : ∀ x : A, x ^ p ∈ (algebraMap Ap A).range :=
    fun x => ⟨⟨x ^ p, Algebra.subset_adjoin ⟨x, rfl⟩⟩, rfl⟩
  have : Module.Finite Ap A := by
    let g : A →+* Ap := (frobenius A p).codRestrict Ap
      (fun y => by rw [frobenius_def]; exact Algebra.subset_adjoin ⟨y, rfl⟩)
    have hc : (algebraMap Ap A).comp g = frobenius A p := by ext y; rfl
    have h2 : (algebraMap Ap A).Finite := RingHom.Finite.of_comp_finite (hc ▸ hF)
    exact RingHom.finite_algebraMap.mp h2
  have hpA : (p : A) = 0 := CharP.cast_eq_zero A p
  obtain ⟨b, hb⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.algebraMap_surjective_of_pow_mem Ap A p hpA hpow a
  have ha : a ∈ Ap := hb ▸ b.2
  clear hb
  have hall : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.IsFrobeniusMonomialExpansion p 1 t a := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      simpa using Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.isFrobeniusMonomialExpansion_pow_mul_prod p t 1 y 0
    | algebraMap r => exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.isFrobeniusMonomialExpansion_algebraMap p t ht 1 r
    | add x y _ _ hx hy => exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.isFrobeniusMonomialExpansion_add p t 1 hx hy
    | mul x y _ _ hx hy => exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.isFrobeniusMonomialExpansion_mul p t 1 hx hy
  unfold Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FrobeniusMonomialExpansion.IsFrobeniusMonomialExpansion at hall
  rw [pow_one] at hall
  obtain ⟨x, hx⟩ := hall
  exact ⟨x, hx⟩

theorem isPBasisOfRing_of_basis_kaehlerDifferential [IsReduced A] {d : ℕ} (t : Fin d → A) (hF : (frobenius A p).Finite)
    (b : Module.Basis (Fin d) A Ω[A⁄ℤ]) (hb : ∀ i, b i = KaehlerDifferential.D ℤ A (t i)) :
    IsPBasisOfRing p t := by
  have hspan : Submodule.span A (Set.range fun i => KaehlerDifferential.D ℤ A (t i)) = ⊤ := by
    have : (fun i => KaehlerDifferential.D ℤ A (t i)) = ⇑b := funext fun i => (hb i).symm
    rw [this, b.span_eq]
  let D : Fin d → Derivation ℤ A A := fun i => (b.coord i).compDer (KaehlerDifferential.D ℤ A)
  have hD : ∀ i j, D i (t j) = if i = j then 1 else 0 := by
    intro i j
    change (b.coord i) (KaehlerDifferential.D ℤ A (t j)) = _
    rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  intro a
  obtain ⟨c, hc⟩ := exists_eq_sum_pow_mul_monomial_of_span_D p t hF hspan a
  exact ⟨c, hc, fun c' hc' => coeffs_eq_of_sum_pow_mul_monomial_eq p t D hD c' c (hc'.symm.trans hc)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation.PBasisKaehler
