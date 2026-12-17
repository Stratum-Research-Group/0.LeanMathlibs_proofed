import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Excellent.DimensionInequality
import LargeCharacteristic.Stage.Localisation

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic.Excellent

variable {R : Type u} [CommRing R] {r : ℕ}

private theorem localisation_coe_algebraMap (S : Subalgebra R (Laurent R r)) (b : R) :
    ((algebraMap R S b : S) : Laurent R r) = AddMonoidAlgebra.single 0 b := by
  rw [Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap]
  rfl

private theorem ringKrullDimLocalization_coeff_mul {x y : Laurent R r} {l m : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree l) (hy : y.IsHomogeneousOfDegree m) :
    (x * y).coeff (l + m) = x.coeff l * y.coeff m := by
  conv_lhs => rw [eq_monomial_of_isHomogeneousOfDegree hx, eq_monomial_of_isHomogeneousOfDegree hy]
  simp [Laurent.monomial, AddMonoidAlgebra.single_mul_single]

private theorem ringKrullDimLocalization_one :
    (1 : Laurent R r).IsHomogeneousOfDegree 0 := by
  rw [AddMonoidAlgebra.one_def]
  exact Laurent.monomial_isHomogeneousOfDegree _ _

private theorem ringKrullDimLocalization_pow {x : Laurent R r} {l : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree l) (n : ℕ) : (x ^ n).IsHomogeneousOfDegree (n • l) := by
  induction n with
  | zero => simpa using ringKrullDimLocalization_one
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact isHomogeneousOfDegree_mul ih hx

private theorem ringKrullDimLocalization_prod {ι : Type*} (s : Finset ι) (x : ι → Laurent R r)
    (l : ι → Fin r → ℤ) (h : ∀ i ∈ s, (x i).IsHomogeneousOfDegree (l i)) :
    (∏ i ∈ s, x i).IsHomogeneousOfDegree (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ringKrullDimLocalization_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isHomogeneousOfDegree_mul (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

private theorem ringKrullDimLocalization_isDomain_away {c : R} (P : Ideal R) [P.IsPrime]
    (hcP : c ∉ P) (hc : ∀ y ∈ P, c * y = 0) : IsDomain (Localization.Away c) := by
  have hnt : Nontrivial (Localization.Away c) := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have h' : algebraMap R (Localization.Away c) 1 = 0 := by simpa using h
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers c) (Localization.Away c) 1).1 h'
    simp only [mul_one] at hn
    exact hcP (Ideal.IsPrime.mem_of_pow_mem ‹_› n (hn ▸ P.zero_mem))
  have hnzd : NoZeroDivisors (Localization.Away c) := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers c) a
    obtain ⟨⟨y, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers c) b
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hab
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := hab
    have hmem : c ^ n * (x * y) ∈ P := by
      rw [hn]
      exact P.zero_mem
    rcases Ideal.IsPrime.mem_or_mem ‹_› hmem with h | h
    · exact absurd (Ideal.IsPrime.mem_of_pow_mem ‹_› n h) hcP
    · rcases Ideal.IsPrime.mem_or_mem ‹_› h with hx | hy
      · left
        rw [IsLocalization.mk'_eq_zero_iff]
        exact ⟨⟨c, 1, pow_one c⟩, hc x hx⟩
      · right
        rw [IsLocalization.mk'_eq_zero_iff]
        exact ⟨⟨c, 1, pow_one c⟩, hc y hy⟩
  exact NoZeroDivisors.to_isDomain _

private theorem ringKrullDimLocalization_single_mem_adjoin (D : Type*) [CommRing D]
    {m : Fin r → ℤ} (hm : 0 ≤ m) (a : D) :
    (AddMonoidAlgebra.single m a : Laurent D r) ∈
      Algebra.adjoin D (Set.range (fun j : Fin r => (Laurent.tau j : Laurent D r))) := by
  classical
  have hprod : ∀ s : Finset (Fin r), (∏ j ∈ s, (Laurent.tau j : Laurent D r) ^ (m j).toNat) =
      AddMonoidAlgebra.single (∑ j ∈ s, (m j).toNat • Pi.single j (1 : ℤ)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Laurent.tau, Laurent.monomial,
        AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
  have hsum : (∑ j, (m j).toNat • Pi.single j (1 : ℤ)) = m := by
    funext i
    simpa [Finset.sum_apply, Pi.single_apply] using hm i
  have heq : (AddMonoidAlgebra.single m a : Laurent D r) =
      a • ∏ j, (Laurent.tau j : Laurent D r) ^ (m j).toNat := by
    rw [hprod, hsum, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [heq]
  refine Subalgebra.smul_mem _ (Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ ?_ _) _
  exact Algebra.subset_adjoin ⟨j, rfl⟩

private theorem ringKrullDimLocalization_exists_mul_mem (D : Type*) [CommRing D] (x : Laurent D r) :
    ∃ N : ℕ, ∀ N' : ℕ, N ≤ N' → x * AddMonoidAlgebra.single (fun _ => (N' : ℤ)) 1 ∈
      Algebra.adjoin D (Set.range (fun j : Fin r => (Laurent.tau j : Laurent D r))) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun _ _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨N1, h1⟩ := hf
    obtain ⟨N2, h2⟩ := hg
    exact ⟨max N1 N2, fun N' hN' => by
      rw [add_mul]
      exact add_mem (h1 N' (le_of_max_le_left hN')) (h2 N' (le_of_max_le_right hN'))⟩
  | single m b =>
    refine ⟨∑ j, (m j).natAbs, fun N' hN' => ?_⟩
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    apply ringKrullDimLocalization_single_mem_adjoin
    intro j
    have h1 : (m j).natAbs ≤ N' :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le ((m i).natAbs)) (Finset.mem_univ j)).trans hN'
    simp only [Pi.add_apply, Pi.zero_apply]
    omega

private theorem ringKrullDimLocalization_isAlgebraic (D : Type*) [CommRing D] [Nontrivial D] :
    Algebra.IsAlgebraic (Algebra.adjoin D (Set.range (fun j : Fin r => (Laurent.tau j : Laurent D r))))
      (Laurent D r) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨N, hN⟩ := ringKrullDimLocalization_exists_mul_mem D x
  let t : Algebra.adjoin D (Set.range (fun j : Fin r => (Laurent.tau j : Laurent D r))) :=
    ⟨AddMonoidAlgebra.single (fun _ => (N : ℤ)) 1,
      ringKrullDimLocalization_single_mem_adjoin D (fun _ => by simp) 1⟩
  let y : Algebra.adjoin D (Set.range (fun j : Fin r => (Laurent.tau j : Laurent D r))) :=
    ⟨x * AddMonoidAlgebra.single (fun _ => (N : ℤ)) 1, hN N le_rfl⟩
  refine ⟨Polynomial.C t * Polynomial.X - Polynomial.C y, fun h => ?_, ?_⟩
  · have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, if_true,
      Polynomial.coeff_zero] at h1
    have h2 := congrArg Subtype.val h1
    simp [t] at h2
  · rw [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C]
    exact sub_eq_zero.2 (mul_comm _ _)

private theorem ringKrullDimLocalization_exists_units (st : AffineStage R r) (h2 : st.S2)
    (q : Ideal st.algebra) [q.IsPrime] (hgood : st.lam ∈ degreeSet q) :
    ∃ (u : Fin r → st.algebra) (v : Fin r → Fin r → ℤ),
      (∀ i, (u i : Laurent R r).IsHomogeneousOfDegree (v i)) ∧ (∀ i, u i ∉ q) ∧
        ∀ α β : Fin r →₀ ℕ, ∑ i, α i • v i = ∑ i, β i • v i → α = β := by
  classical
  have hS2 := (h2 q inferInstance).1 hgood
  choose c M hc hcM using fun j : Fin r => hS2 (Pi.single j 1)
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 st.lam_ne
  let Mf : Fin r → ℤ := fun i => if i = i0 then 1 else (M i : ℤ)
  let cf : Fin r → ℤ := fun i => if i = i0 then 0 else (c i : ℤ)
  let v : Fin r → Fin r → ℤ := fun i => Mf i • st.lam + Pi.single i (cf i)
  have hvmem : ∀ i, v i ∈ degreeSet q := by
    intro i
    by_cases hi : i = i0
    · have : v i = st.lam := by simp [v, Mf, cf, hi]
      rw [this]
      exact hgood
    · have : v i = (M i : ℤ) • st.lam + (c i : ℤ) • Pi.single i 1 := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [v, Mf, cf, hi]
        · simp [v, Mf, cf, hi, hj]
      rw [this]
      exact hcM i
  choose u hu huq using hvmem
  have hvind : ∀ a : Fin r → ℤ, ∑ i, a i • v i = 0 → ∀ i, a i = 0 := by
    intro a ha
    have hcoord : ∀ j, (∑ i, a i * Mf i) * st.lam j + a j * cf j = 0 := by
      intro j
      have := congrFun ha j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Pi.add_apply, Pi.zero_apply,
        mul_add, Finset.sum_add_distrib] at this
      rw [← this, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
    have hS0 : ∑ i, a i * Mf i = 0 := by
      have := hcoord i0
      simp only [cf, if_true, mul_zero, add_zero] at this
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hi0
    have hj : ∀ j, j ≠ i0 → a j = 0 := by
      intro j hj
      have := hcoord j
      rw [hS0, zero_mul, zero_add] at this
      simp only [cf, if_neg hj] at this
      have hcj : (c j : ℤ) ≠ 0 := by
        have := hc j
        omega
      exact (mul_eq_zero.1 this).resolve_right hcj
    intro i
    by_cases hi : i = i0
    · subst hi
      rw [Finset.sum_eq_single i] at hS0
      · simpa [Mf] using hS0
      · intro b _ hb
        rw [hj b hb, zero_mul]
      · simp
    · exact hj i hi
  have hv : ∀ α β : Fin r →₀ ℕ, ∑ i, α i • v i = ∑ i, β i • v i → α = β := by
    intro α β h
    have h0 := hvind (fun i => (α i : ℤ) - β i) (by
      simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul]
      rw [h, sub_self])
    ext i
    have := h0 i
    omega
  exact ⟨u, v, hu, huq, hv⟩

private theorem ringKrullDimLocalization_exists_embedding (k : Type*) [CommRing k] [Algebra k R]
    {S : Subalgebra R (Laurent R r)} (h : S) (dh : Fin r → ℤ) (c0 : R)
    (hhmono : (h : Laurent R r) = AddMonoidAlgebra.single dh c0) :
    ∃ ι : Localization.Away h →ₐ[k] Laurent (Localization.Away c0) r, Function.Injective ι := by
  classical

  let ψ : S →+* Laurent (Localization.Away c0) r :=
    (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (algebraMap R (Localization.Away c0))).comp
      S.val.toRingHom
  have hψx : ∀ (x : S) m, (ψ x).coeff m =
      algebraMap R (Localization.Away c0) ((x : Laurent R r).coeff m) := by
    intro x m
    simp [ψ]
  have hψh : ψ h = AddMonoidAlgebra.single dh (algebraMap R (Localization.Away c0) c0) := by
    simp only [ψ, RingHom.comp_apply]
    rw [show S.val.toRingHom h = (h : Laurent R r) from rfl, hhmono]
    exact AddMonoidAlgebra.mapRingHom_single _ _ _
  have hunit0 : IsUnit (algebraMap R (Localization.Away c0) c0) :=
    IsLocalization.Away.algebraMap_isUnit c0
  have hψunit : IsUnit (ψ h) := by
    rw [hψh]
    refine IsUnit.of_mul_eq_one
      (AddMonoidAlgebra.single (-dh) (hunit0.unit⁻¹ : (Localization.Away c0)ˣ)) ?_
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, IsUnit.mul_val_inv,
      AddMonoidAlgebra.one_def]
  have hker : ∀ x : S, ψ x = 0 → ∃ N : ℕ, h ^ N * x = 0 := by
    intro x hx
    have hm : ∀ m, ∃ N : ℕ, c0 ^ N * (x : Laurent R r).coeff m = 0 := by
      intro m
      have h0 : algebraMap R (Localization.Away c0) ((x : Laurent R r).coeff m) = 0 := by
        rw [← hψx, hx]
        simp
      obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers c0) _ _).1 h0
      exact ⟨N, hN⟩
    choose f hf using hm
    obtain ⟨N, hNdef⟩ : ∃ N, N = (x : Laurent R r).coeff.support.sup f := ⟨_, rfl⟩
    refine ⟨N, Subtype.ext ?_⟩
    have hall : ∀ m, c0 ^ N * (x : Laurent R r).coeff m = 0 := by
      intro m
      by_cases hmem : m ∈ (x : Laurent R r).coeff.support
      · have hle : f m ≤ N := hNdef ▸ Finset.le_sup hmem
        rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hf m, mul_zero]
      · rw [Finsupp.notMem_support_iff.1 hmem, mul_zero]
    show (h : Laurent R r) ^ N * (x : Laurent R r) = 0
    rw [hhmono, AddMonoidAlgebra.single_pow, ← AddMonoidAlgebra.coeff_inj]
    ext m
    simp [AddMonoidAlgebra.coeff_single_mul_apply, hall]

  let ψk : S →ₐ[k] Laurent (Localization.Away c0) r :=
    { ψ with
      commutes' := fun a => by
        rw [← AddMonoidAlgebra.coeff_inj]
        ext m
        change (ψ (algebraMap k S a)).coeff m = _
        rw [hψx, show ((algebraMap k S a : S) : Laurent R r) =
          algebraMap k (Laurent R r) a from rfl]
        simp only [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
          IsScalarTower.algebraMap_apply k R (Localization.Away c0), AddMonoidAlgebra.coeff_single]
        rcases eq_or_ne m 0 with rfl | hm
        · simp only [Finsupp.single_eq_same]
        · simp only [Finsupp.single_apply, if_neg (Ne.symm hm), map_zero] }
  let ι : Localization.Away h →ₐ[k] Laurent (Localization.Away c0) r :=
    IsLocalization.Away.liftAlgHom (A := k) (f := ψk) h hψunit
  have hιalg : ∀ x, ι (algebraMap S (Localization.Away h) x) = ψ x := fun x => by
    simp [ι, IsLocalization.Away.liftAlgHom_apply, ψk]
  clear_value ι
  have hιinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) z
    have hs : IsUnit (algebraMap S (Localization.Away h) (s : S)) :=
      IsLocalization.map_units _ s
    have e : IsLocalization.mk' (Localization.Away h) x s *
        algebraMap S (Localization.Away h) (s : S) =
          algebraMap S (Localization.Away h) x := IsLocalization.mk'_spec _ x s
    have hx : ψ x = 0 := by
      rw [← hιalg, ← e, map_mul, hz, zero_mul]
    obtain ⟨N, hN⟩ := hker x hx
    have hx0 : algebraMap S (Localization.Away h) x = 0 :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers h) _ x).2 ⟨⟨h ^ N, N, rfl⟩, hN⟩
    rw [hx0] at e
    exact hs.mul_left_eq_zero.1 e
  exact ⟨ι, hιinj⟩

private theorem ringKrullDimLocalization_isDomain {S : Subalgebra R (Laurent R r)} (h : S)
    (dh : Fin r → ℤ) (c0 : R) (hhmono : (h : Laurent R r) = AddMonoidAlgebra.single dh c0)
    (P : Ideal R) [P.IsPrime] (hc0nP : c0 ∉ P) (hc0P : ∀ y ∈ P, c0 * y = 0) :
    IsDomain (Localization.Away h) := by
  have := ringKrullDimLocalization_isDomain_away P hc0nP hc0P
  obtain ⟨ι, hι⟩ := ringKrullDimLocalization_exists_embedding R h dh c0 hhmono
  exact Function.Injective.isDomain (ι : Localization.Away h →+* Laurent (Localization.Away c0) r) hι

private theorem localisation_coeff_mem_of_aeval_mem {S : Subalgebra R (Laurent R r)} (q : Ideal S)
    [q.IsPrime] (hq : IsHomogeneousIdealOf q) {n : ℕ} (u : Fin n → S) (v : Fin n → Fin r → ℤ)
    (hu : ∀ i, (u i : Laurent R r).IsHomogeneousOfDegree (v i)) (huq : ∀ i, u i ∉ q)
    (hv : ∀ α β : Fin n →₀ ℕ, ∑ i, α i • v i = ∑ i, β i • v i → α = β)
    (P : MvPolynomial (Fin n) R) (hP : MvPolynomial.aeval u P ∈ q) (β : Fin n →₀ ℕ) :
    algebraMap R S (P.coeff β) ∈ q := by
  classical
  let deg : (Fin n →₀ ℕ) → Fin r → ℤ := fun α => ∑ i, α i • v i
  let w : (Fin n →₀ ℕ) → S := fun α => ∏ i, u i ^ α i
  have hwh : ∀ α, (w α : Laurent R r).IsHomogeneousOfDegree (deg α) := by
    intro α
    have : ((w α : S) : Laurent R r) = ∏ i, (u i : Laurent R r) ^ α i := by
      simp only [w]; push_cast; rfl
    rw [this]
    exact ringKrullDimLocalization_prod _ _ _ fun i _ => ringKrullDimLocalization_pow (hu i) _
  have hwq : ∀ α, w α ∉ q := by
    intro α hα
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (p := q)).1 hα
    exact huq i (Ideal.IsPrime.mem_of_pow_mem ‹_› _ hi)
  have hsum : MvPolynomial.aeval u P = ∑ α ∈ P.support, P.coeff α • w α := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp [Algebra.smul_def, w]
  by_cases hβ : β ∈ P.support
  swap
  · have h0 : P.coeff β = 0 := by simpa [MvPolynomial.mem_support_iff] using hβ
    rw [h0, map_zero]
    exact q.zero_mem
  have hcoeff : ((MvPolynomial.aeval u P : S) : Laurent R r).coeff (deg β) =
      P.coeff β • (w β : Laurent R r).coeff (deg β) := by
    rw [hsum]
    push_cast
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single β]
    · rfl
    · intro α _ hαβ
      rw [AddMonoidAlgebra.coeff_smul_apply, hwh α _ (fun h => hαβ (hv α β h.symm))]
      simp
    · intro h
      exact absurd hβ h
  have hcomp : Laurent.component ((MvPolynomial.aeval u P : S) : Laurent R r) (deg β) =
      ((P.coeff β • w β : S) : Laurent R r) := by
    rw [Laurent.component, hcoeff]
    conv_rhs => rw [show ((P.coeff β • w β : S) : Laurent R r) = P.coeff β • (w β : Laurent R r) from rfl,
      eq_monomial_of_isHomogeneousOfDegree (hwh β)]
    simp [Laurent.monomial, AddMonoidAlgebra.smul_single]
  have hmemS : Laurent.component ((MvPolynomial.aeval u P : S) : Laurent R r) (deg β) ∈ S :=
    hcomp ▸ (P.coeff β • w β).2
  have h1 := hq _ hP (deg β) hmemS
  have h2 : P.coeff β • w β ∈ q := by
    convert h1 using 1
    exact Subtype.ext hcomp.symm
  rw [Algebra.smul_def] at h2
  exact (Ideal.IsPrime.mem_or_mem ‹_› h2).resolve_right (hwq β)

private theorem localisation_trdeg_le {S : Subalgebra R (Laurent R r)} (h : S) (dh : Fin r → ℤ)
    (c0 : R) (hhmono : (h : Laurent R r) = AddMonoidAlgebra.single dh c0) (P : Ideal R) [P.IsPrime]
    (hc0nP : c0 ∉ P) (hc0P : ∀ y ∈ P, c0 * y = 0) [Algebra (R ⧸ P) (Localization.Away h)]
    [IsScalarTower R (R ⧸ P) (Localization.Away h)] :
    Algebra.trdeg (R ⧸ P) (Localization.Away h) ≤ r ∧
      Function.Injective (algebraMap (R ⧸ P) (Localization.Away h)) := by
  classical
  have hDdom : IsDomain (Localization.Away c0) :=
    ringKrullDimLocalization_isDomain_away P hc0nP hc0P
  have hPD : ∀ y ∈ P, algebraMap R (Localization.Away c0) y = 0 := by
    intro y hy
    have h1 : algebraMap R (Localization.Away c0) c0 * algebraMap R (Localization.Away c0) y = 0 := by
      rw [← map_mul, hc0P y hy, map_zero]
    exact (IsUnit.mul_right_eq_zero (IsLocalization.Away.algebraMap_isUnit c0)).1 h1
  letI : Algebra (R ⧸ P) (Localization.Away c0) :=
    (Ideal.Quotient.lift P (algebraMap R (Localization.Away c0)) hPD).toAlgebra
  have hAD : ∀ y : R, algebraMap (R ⧸ P) (Localization.Away c0) (Ideal.Quotient.mk P y) =
      algebraMap R (Localization.Away c0) y := fun y => Ideal.Quotient.lift_mk P _ hPD
  have : IsScalarTower R (R ⧸ P) (Localization.Away c0) :=
    IsScalarTower.of_algebraMap_eq fun y => (hAD y).symm
  have hADinj : Function.Injective (algebraMap (R ⧸ P) (Localization.Away c0)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hAD] at ha
    obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers c0) _ y).1 ha
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hmem : c0 ^ N * y ∈ P := hN ▸ P.zero_mem
    exact (Ideal.IsPrime.mem_or_mem ‹_› hmem).resolve_left
      fun h' => hc0nP (Ideal.IsPrime.mem_of_pow_mem ‹_› N h')
  have : Algebra.IsAlgebraic (R ⧸ P) (Localization.Away c0) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj (Submonoid.powers c0) z
    obtain ⟨N, hN⟩ := s.2
    have hs0 : Ideal.Quotient.mk P (s : R) ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← hN]
      exact fun h' => hc0nP (Ideal.IsPrime.mem_of_pow_mem ‹_› N h')
    refine ⟨Polynomial.C (Ideal.Quotient.mk P (s : R)) * Polynomial.X -
      Polynomial.C (Ideal.Quotient.mk P a), fun h0 => ?_, ?_⟩
    · have h1 := congrArg (fun p => Polynomial.coeff p 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, if_true,
        Polynomial.coeff_zero, one_ne_zero, if_false, sub_zero] at h1
      exact hs0 h1
    · rw [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C, hAD, hAD,
        mul_comm]
      exact sub_eq_zero.2 hz
  have : FaithfulSMul (Localization.Away c0) (Laurent (Localization.Away c0) r) := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b hab => ?_
    have := congrArg (fun z : Laurent (Localization.Away c0) r => z.coeff 0) hab
    simpa using this
  have : FaithfulSMul (R ⧸ P) (Localization.Away c0) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hADinj
  have : IsScalarTower (R ⧸ P) (Localization.Away c0) (Laurent (Localization.Away c0) r) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htrDL : Algebra.trdeg (Localization.Away c0) (Laurent (Localization.Away c0) r) ≤ r := by
    have := ringKrullDimLocalization_isAlgebraic (r := r) (Localization.Away c0)
    calc Algebra.trdeg (Localization.Away c0) (Laurent (Localization.Away c0) r)
        ≤ Cardinal.mk (Set.range
            (fun j : Fin r => (Laurent.tau j : Laurent (Localization.Away c0) r))) :=
          Algebra.IsAlgebraic.trdeg_le_cardinalMk (Localization.Away c0) _
      _ ≤ r := by
        have := Cardinal.mk_range_le_lift
          (f := fun j : Fin r => (Laurent.tau j : Laurent (Localization.Away c0) r))
        simpa using this
  have htrL : Algebra.trdeg (R ⧸ P) (Laurent (Localization.Away c0) r) ≤ r := by
    rw [← trdeg_add_eq (R ⧸ P) (Localization.Away c0) (A := Laurent (Localization.Away c0) r),
      trdeg_eq_zero, zero_add]
    exact htrDL
  obtain ⟨ι, hι⟩ := ringKrullDimLocalization_exists_embedding R h dh c0 hhmono
  have hAC : ∀ y : R, algebraMap (R ⧸ P) (Localization.Away h) (Ideal.Quotient.mk P y) =
      algebraMap R (Localization.Away h) y :=
    fun y => (IsScalarTower.algebraMap_apply R (R ⧸ P) (Localization.Away h) y).symm
  have hAL : ∀ y : R, algebraMap (R ⧸ P) (Laurent (Localization.Away c0) r) (Ideal.Quotient.mk P y) =
      algebraMap R (Laurent (Localization.Away c0) r) y := by
    intro y
    rw [IsScalarTower.algebraMap_apply (R ⧸ P) (Localization.Away c0)
      (Laurent (Localization.Away c0) r), hAD,
      ← IsScalarTower.algebraMap_apply R (Localization.Away c0) (Laurent (Localization.Away c0) r)]
  let ιA : Localization.Away h →ₐ[R ⧸ P] Laurent (Localization.Away c0) r :=
    { ι.toRingHom with
      commutes' := fun a => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
        change ι (algebraMap (R ⧸ P) (Localization.Away h) (Ideal.Quotient.mk P y)) = _
        rw [hAC, ι.commutes, hAL] }
  have hιA : Function.Injective ιA := hι
  refine ⟨(trdeg_le_of_injective ιA hιA).trans htrL, fun a b hab => ?_⟩
  have h1 : algebraMap (R ⧸ P) (Laurent (Localization.Away c0) r) a =
      algebraMap (R ⧸ P) (Laurent (Localization.Away c0) r) b := by
    rw [← ιA.commutes, ← ιA.commutes, hab]
  rw [IsScalarTower.algebraMap_apply (R ⧸ P) (Localization.Away c0)
      (Laurent (Localization.Away c0) r),
    IsScalarTower.algebraMap_apply (R ⧸ P) (Localization.Away c0)
      (Laurent (Localization.Away c0) r) b] at h1
  exact hADinj (FaithfulSMul.algebraMap_injective _ _ h1)

namespace AffineStage

variable (st : AffineStage R r)

theorem ringKrullDim_localization_le [IsNoetherianRing R]
    (h1 : st.S1) (h2 : st.S2) (h3 : st.S3) (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q) :
    ringKrullDim (Localization.AtPrime q) ≤ ringKrullDim R := by
  classical
  have hSnt : Nontrivial st.algebra := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    exact ‹q.IsPrime›.ne_top (Subsingleton.elim _ _)
  have : Nontrivial R := (algebraMap R st.algebra).domain_nontrivial
  by_cases htop : ringKrullDim R = ⊤
  · rw [htop]
    exact le_top
  have hbot : ringKrullDim R ≠ ⊥ := fun h => by
    have := ringKrullDim_nonneg_of_nontrivial (R := R)
    rw [h] at this
    simp at this
  obtain ⟨m0, hm0⟩ := WithBot.ne_bot_iff_exists.1 hbot
  have hm0top : m0 ≠ ⊤ := by
    rintro rfl
    exact htop hm0.symm
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 hm0top
  have hn : ringKrullDim R = (n : WithBot ℕ∞) := hm0.symm

  have hhom : IsHomogeneousIdealOf q := hq.2.1
  have hgood : st.lam ∈ degreeSet q := hq.2.2
  obtain ⟨l0, g, hg, hgq, P, hPmin, hgP⟩ := h3 q inferInstance hgood
  have hPprime : P.IsPrime := hPmin.1.1
  obtain ⟨u, v, hu, huq, hv⟩ := ringKrullDimLocalization_exists_units st h2 q hgood

  obtain ⟨w, hwdef⟩ : ∃ w : st.algebra, w = ∏ i, u i := ⟨_, rfl⟩
  obtain ⟨dw, hdwdef⟩ : ∃ dw : Fin r → ℤ, dw = ∑ i, v i := ⟨_, rfl⟩
  have hw : (w : Laurent R r).IsHomogeneousOfDegree dw := by
    have : ((w : st.algebra) : Laurent R r) = ∏ i, (u i : Laurent R r) := by
      rw [hwdef]
      push_cast
      rfl
    rw [this, hdwdef]
    exact ringKrullDimLocalization_prod _ _ _ fun i _ => hu i
  have hwq : w ∉ q := fun hmem => by
    rw [hwdef] at hmem
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (p := q)).1 hmem
    exact huq i hi
  obtain ⟨h, hhdef⟩ : ∃ h : st.algebra, h = g * w := ⟨_, rfl⟩
  obtain ⟨dh, hdhdef⟩ : ∃ dh : Fin r → ℤ, dh = l0 + dw := ⟨_, rfl⟩
  have hh : (h : Laurent R r).IsHomogeneousOfDegree dh := by
    rw [hhdef, hdhdef, Subalgebra.coe_mul]
    exact isHomogeneousOfDegree_mul hg hw
  have hhq : h ∉ q := fun hmem => by
    rw [hhdef] at hmem
    exact (Ideal.IsPrime.mem_or_mem ‹_› hmem).elim hgq hwq
  obtain ⟨c0, hc0def⟩ : ∃ c0 : R, c0 = (h : Laurent R r).coeff dh := ⟨_, rfl⟩
  have hhmono : (h : Laurent R r) = AddMonoidAlgebra.single dh c0 := by
    rw [hc0def]
    exact eq_monomial_of_isHomogeneousOfDegree hh
  have hc0 : c0 = (g : Laurent R r).coeff l0 * (w : Laurent R r).coeff dw := by
    rw [hc0def, hhdef, hdhdef, Subalgebra.coe_mul]
    exact ringKrullDimLocalization_coeff_mul hg hw
  have hc0P : ∀ y ∈ P, c0 * y = 0 := by
    intro y hy
    rw [hc0, mul_right_comm, hgP y hy, zero_mul]
  have hc0nP : c0 ∉ P := by
    intro hmem
    have hsq : c0 * c0 = 0 := hc0P c0 hmem
    apply hhq
    have hhh : h * h = 0 := by
      apply Subtype.ext
      show (h : Laurent R r) * (h : Laurent R r) = 0
      rw [hhmono, AddMonoidAlgebra.single_mul_single, hsq, AddMonoidAlgebra.single_zero]
    exact Ideal.IsPrime.mem_of_pow_mem ‹_› 2 (by rw [pow_two, hhh]; exact q.zero_mem)
  have hCdom := ringKrullDimLocalization_isDomain h dh c0 hhmono P hc0nP hc0P

  have := hCdom
  have hSft : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).1 h1
  have : Monoid.FG (Submonoid.powers h) := (Monoid.fg_iff_submonoid_fg _).2 (Submonoid.powers_fg h)
  have hCft : Algebra.FiniteType R (Localization.Away h) :=
    Algebra.FiniteType.trans (S := st.algebra) hSft
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers h) _)

  have hPC : ∀ y ∈ P, algebraMap R (Localization.Away h) y = 0 := by
    intro y hy
    have hhy : h * algebraMap R st.algebra y = 0 := by
      apply Subtype.ext
      show (h : Laurent R r) * ((algebraMap R st.algebra y : st.algebra) : Laurent R r) = 0
      rw [hhmono, localisation_coe_algebraMap, AddMonoidAlgebra.single_mul_single, add_zero,
        hc0P y hy, AddMonoidAlgebra.single_zero]
    have h2 : algebraMap st.algebra (Localization.Away h) h *
        algebraMap R (Localization.Away h) y = 0 := by
      rw [IsScalarTower.algebraMap_apply R st.algebra (Localization.Away h), ← map_mul, hhy, map_zero]
    exact (IsUnit.mul_right_eq_zero (IsLocalization.Away.algebraMap_isUnit h)).1 h2
  letI : Algebra (R ⧸ P) (Localization.Away h) :=
    (Ideal.Quotient.lift P (algebraMap R (Localization.Away h)) hPC).toAlgebra
  have : IsScalarTower R (R ⧸ P) (Localization.Away h) :=
    IsScalarTower.of_algebraMap_eq fun y => (Ideal.Quotient.lift_mk P _ hPC).symm
  obtain ⟨htr, hinj⟩ := localisation_trdeg_le h dh c0 hhmono P hc0nP hc0P
  have : FaithfulSMul (R ⧸ P) (Localization.Away h) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Algebra.FiniteType (R ⧸ P) (Localization.Away h) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (R ⧸ P) (Localization.Away h)

  have hdisj : Disjoint (Submonoid.powers h : Set st.algebra) (q : Set st.algebra) := by
    rw [Set.disjoint_left]
    rintro x ⟨N, rfl⟩ hxq
    exact hhq (Ideal.IsPrime.mem_of_pow_mem ‹_› N hxq)
  obtain ⟨qC, hqCdef⟩ : ∃ qC : Ideal (Localization.Away h),
      qC = q.map (algebraMap st.algebra (Localization.Away h)) := ⟨_, rfl⟩
  have hqC : qC.IsPrime := hqCdef ▸
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) _ q ‹_› hdisj
  have hcomap : qC.comap (algebraMap st.algebra (Localization.Away h)) = q := by
    rw [hqCdef]
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h) _ ‹_› hdisj
  have hheight : q.height = qC.height := by
    rw [hqCdef, IsLocalization.height_map_of_disjoint (S := Localization.Away h)
      (Submonoid.powers h) q hdisj]
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q), hn, hheight]
  have := hqC

  have key := dimensionInequality (qC.under (R ⧸ P)) qC
  have hx : (qC.under (R ⧸ P)).height ≤ n := by
    have h1 : ((qC.under (R ⧸ P)).height : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) :=
      Ideal.height_le_ringKrullDim_of_isPrime
    have h2 : ((qC.under (R ⧸ P)).height : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
      (h1.trans (ringKrullDim_quotient_le P)).trans hn.le
    exact_mod_cast h2
  have htrE : (Algebra.trdeg (R ⧸ P) (Localization.Away h)).toENat ≤ r :=
    Cardinal.toENat_le_natCast.2 htr

  have hfin : qC.height + r ≤ (n : ℕ∞) + r := by
    refine le_trans (add_le_add le_rfl ?_) (key.trans (add_le_add hx htrE))
    rw [← Cardinal.toENat_nat]
    refine Cardinal.toENat.monotone' (le_of_le_of_eq ?_ (Cardinal.lift_uzero.{u} _))
    refine le_trans (le_of_eq ?_) (AlgebraicIndependent.lift_cardinalMk_le_trdeg (ι := Fin r)
        (x := fun i => Ideal.Quotient.mk qC (algebraMap st.algebra (Localization.Away h) (u i))) ?_)
    · simp
    · rw [algebraicIndependent_iff]
      intro p hp
      have hsurj : Function.Surjective (algebraMap R ((R ⧸ P) ⧸ qC.under (R ⧸ P))) := by
        intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
        refine ⟨y, ?_⟩
        rw [IsScalarTower.algebraMap_apply R (R ⧸ P) ((R ⧸ P) ⧸ qC.under (R ⧸ P)),
          Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq]
      obtain ⟨p', rfl⟩ := MvPolynomial.map_surjective _ hsurj p
      rw [MvPolynomial.aeval_map_algebraMap] at hp
      have hp' : MvPolynomial.aeval u p' ∈ q := by
        let φ : st.algebra →ₐ[R] Localization.Away h ⧸ qC :=
          (Ideal.Quotient.mkₐ R qC).comp (IsScalarTower.toAlgHom R st.algebra (Localization.Away h))
        have e : φ (MvPolynomial.aeval u p') = 0 := by
          rw [MvPolynomial.comp_aeval_apply (f := u) φ p']
          exact hp
        rw [← hcomap, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
        exact e
      ext β
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply]
      have hc := localisation_coeff_mem_of_aeval_mem q hhom u v hu huq hv p' hp' β
      rw [← hcomap, Ideal.mem_comap, ← IsScalarTower.algebraMap_apply R st.algebra
        (Localization.Away h)] at hc
      rw [IsScalarTower.algebraMap_apply R (R ⧸ P) ((R ⧸ P) ⧸ qC.under (R ⧸ P)),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap,
        ← IsScalarTower.algebraMap_apply R (R ⧸ P) (Localization.Away h)]
      exact hc
  have hqle : qC.height ≤ n := (ENat.add_le_add_iff_right (ENat.natCast_ne_top r)).1 hfin
  exact_mod_cast hqle

end AffineStage

end LargeCharacteristic.Excellent

end
