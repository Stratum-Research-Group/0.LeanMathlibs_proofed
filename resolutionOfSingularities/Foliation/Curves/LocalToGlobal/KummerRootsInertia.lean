import Mathlib

namespace Foliation.Curves.LocalToGlobal

open Finset

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def FixesRootsOfUnity (m : ℕ) (σ : L ≃ₐ[K] L) : Prop := ∀ z : L, z ^ m = 1 → σ z = z

def HasNoInverseIn (R : Subring L) (z : L) : Prop := ∀ y ∈ R, z * y ≠ 1

theorem eq_one_of_inertia_of_root_of_unity (m : ℕ) (R : Subring L) (hm : (m : L)⁻¹ ∈ R) (hm0 : (m : L) ≠ 0)
    (σ : L ≃ₐ[K] L) (hI : ∀ x ∈ R, HasNoInverseIn R (σ x - x))
    (h hinv : L) (hh : h ∈ R) (hhinv : hinv ∈ R) (hhh : h * hinv = 1)
    (ζ : L) (hζR : ζ ∈ R) (hζ : ζ ^ m = 1) (hσ : σ h = ζ * h) : ζ = 1 := by
  by_contra hne
  have hgeom : ∑ k ∈ range m, ζ ^ k = 0 := by
    have e := geom_sum_mul ζ m
    rw [hζ, sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hne)
  set c : L := ∑ k ∈ range m, ∑ l ∈ range k, ζ ^ l with hc
  have hcR : c ∈ R := Subring.sum_mem _ fun k _ => Subring.sum_mem _ fun l _ => Subring.pow_mem _ hζR _
  have hc1 : (1 - ζ) * c = m := by
    rw [hc, Finset.mul_sum]
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib, hgeom, sub_zero]
    simp
  apply hI h hh (-(c * hinv * (m : L)⁻¹)) (Subring.neg_mem _ (Subring.mul_mem _
    (Subring.mul_mem _ hcR hhinv) hm))
  rw [hσ]
  have e : (ζ * h - h) * -(c * hinv * (m : L)⁻¹) = ((1 - ζ) * c) * (h * hinv) * (m : L)⁻¹ := by ring
  rw [e, hc1, hhh, mul_one, mul_inv_cancel₀ hm0]

theorem fixesRootsOfUnity_of_inertia (m : ℕ) (hm1 : 1 ≤ m) (R : Subring L) (hm : (m : L)⁻¹ ∈ R)
    (hm0 : (m : L) ≠ 0) (hμ : ∀ z : L, z ^ m = 1 → z ∈ R)
    (σ : L ≃ₐ[K] L) (hI : ∀ x ∈ R, HasNoInverseIn R (σ x - x)) : FixesRootsOfUnity m σ := by
  intro z hz
  have hσz : (σ z) ^ m = 1 := by rw [← map_pow, hz, _root_.map_one]
  have hzz : z * z ^ (m - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hm1, hz]
  have h1 := eq_one_of_inertia_of_root_of_unity m R hm hm0 σ hI z (z ^ (m - 1)) (hμ z hz)
    (Subring.pow_mem _ (hμ z hz) _) hzz (σ z * z ^ (m - 1))
    (Subring.mul_mem _ (hμ _ hσz) (Subring.pow_mem _ (hμ z hz) _))
    (by rw [mul_pow, hσz, one_mul, ← pow_mul, mul_comm, pow_mul, hz, one_pow])
    (by rw [mul_assoc, mul_comm (z ^ (m - 1)) z, hzz, mul_one])
  have : σ z * (z ^ (m - 1) * z) = z := by rw [← mul_assoc, h1, one_mul]
  rwa [mul_comm (z ^ (m - 1)) z, hzz, mul_one] at this

section kummer

variable {r : ℕ} (n : Fin r → L)

def kummerRootRatio (σ : L ≃ₐ[K] L) (i : Fin r) : L := σ (n i) / n i

def kummerMonomial (a : Fin r → ℤ) : L := ∏ i, n i ^ a i

def kummerCharacter (σ : L ≃ₐ[K] L) (a : Fin r → ℤ) : L := ∏ i, kummerRootRatio n σ i ^ a i

variable {n}

theorem map_root_eq_kummerRootRatio_mul (hn0 : ∀ i, n i ≠ 0) (σ : L ≃ₐ[K] L) (i : Fin r) : σ (n i) = kummerRootRatio n σ i * n i := by
  rw [kummerRootRatio, div_mul_cancel₀ _ (hn0 i)]

theorem kummerRootRatio_ne_zero (hn0 : ∀ i, n i ≠ 0) (σ : L ≃ₐ[K] L) (i : Fin r) : kummerRootRatio n σ i ≠ 0 :=
  div_ne_zero (by rw [Ne, map_eq_zero_iff _ σ.injective]; exact hn0 i) (hn0 i)

theorem kummerRootRatio_pow_eq_one (m : ℕ) (hn0 : ∀ i, n i ≠ 0) (hnm : ∀ i, ∃ g : K, n i ^ m = algebraMap K L g)
    (σ : L ≃ₐ[K] L) (i : Fin r) : kummerRootRatio n σ i ^ m = 1 := by
  obtain ⟨g, hg⟩ := hnm i
  rw [kummerRootRatio, div_pow, ← map_pow, hg, AlgEquiv.commutes, ← hg]
  exact div_self (pow_ne_zero _ (hn0 i))

theorem kummerMonomial_add (hn0 : ∀ i, n i ≠ 0) (a b : Fin r → ℤ) : kummerMonomial n (a + b) = kummerMonomial n a * kummerMonomial n b := by
  simp only [kummerMonomial, Pi.add_apply, zpow_add₀ (hn0 _), prod_mul_distrib]

theorem kummerMonomial_zero : kummerMonomial n 0 = 1 := by simp [kummerMonomial]

theorem kummerMonomial_ne_zero (hn0 : ∀ i, n i ≠ 0) (a : Fin r → ℤ) : kummerMonomial n a ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hn0 i)

theorem kummerCharacter_add (hn0 : ∀ i, n i ≠ 0) (σ : L ≃ₐ[K] L) (a b : Fin r → ℤ) :
    kummerCharacter n σ (a + b) = kummerCharacter n σ a * kummerCharacter n σ b := by
  simp only [kummerCharacter, Pi.add_apply, zpow_add₀ (kummerRootRatio_ne_zero hn0 σ _), prod_mul_distrib]

theorem kummerCharacter_zero (σ : L ≃ₐ[K] L) : kummerCharacter n σ 0 = 1 := by simp [kummerCharacter]

theorem kummerCharacter_neg (σ : L ≃ₐ[K] L) (a : Fin r → ℤ) : kummerCharacter n σ (-a) = (kummerCharacter n σ a)⁻¹ := by
  simp only [kummerCharacter, Pi.neg_apply, zpow_neg, prod_inv_distrib]

theorem kummerCharacter_ne_zero (hn0 : ∀ i, n i ≠ 0) (σ : L ≃ₐ[K] L) (a : Fin r → ℤ) : kummerCharacter n σ a ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (kummerRootRatio_ne_zero hn0 σ i)

theorem map_kummerMonomial (hn0 : ∀ i, n i ≠ 0) (σ : L ≃ₐ[K] L) (a : Fin r → ℤ) :
    σ (kummerMonomial n a) = kummerCharacter n σ a * kummerMonomial n a := by
  simp only [kummerMonomial, kummerCharacter, map_prod, map_zpow₀, map_root_eq_kummerRootRatio_mul hn0, mul_zpow, prod_mul_distrib]

theorem kummerRootRatio_mul (m : ℕ) (hn0 : ∀ i, n i ≠ 0) (hnm : ∀ i, ∃ g : K, n i ^ m = algebraMap K L g)
    (σ τ : L ≃ₐ[K] L) (hσ : FixesRootsOfUnity m σ) (i : Fin r) :
    kummerRootRatio n (σ * τ) i = kummerRootRatio n σ i * kummerRootRatio n τ i := by
  have h1 : (σ * τ) (n i) = kummerRootRatio n τ i * (kummerRootRatio n σ i * n i) := by
    rw [AlgEquiv.mul_apply, map_root_eq_kummerRootRatio_mul hn0 τ, map_mul, hσ _ (kummerRootRatio_pow_eq_one m hn0 hnm τ i), map_root_eq_kummerRootRatio_mul hn0 σ]
  rw [kummerRootRatio, h1]; field_simp [hn0 i]

theorem kummerCharacter_mul (m : ℕ) (hn0 : ∀ i, n i ≠ 0) (hnm : ∀ i, ∃ g : K, n i ^ m = algebraMap K L g)
    (σ τ : L ≃ₐ[K] L) (hσ : FixesRootsOfUnity m σ) (a : Fin r → ℤ) :
    kummerCharacter n (σ * τ) a = kummerCharacter n σ a * kummerCharacter n τ a := by
  simp only [kummerCharacter, kummerRootRatio_mul m hn0 hnm σ τ hσ, mul_zpow, prod_mul_distrib]

theorem eq_of_kummerRootRatio_eq (m : ℕ) (hn0 : ∀ i, n i ≠ 0)
    (hgen : IntermediateField.adjoin K (Set.range n ∪ {z : L | z ^ m = 1}) = ⊤)
    (σ τ : L ≃ₐ[K] L) (hσ : FixesRootsOfUnity m σ) (hτ : FixesRootsOfUnity m τ)
    (h : ∀ i, kummerRootRatio n σ i = kummerRootRatio n τ i) : σ = τ := by
  ext x
  have hx : x ∈ IntermediateField.adjoin K (Set.range n ∪ {z : L | z ^ m = 1}) := by
    rw [hgen]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | hz
    · rw [map_root_eq_kummerRootRatio_mul hn0 σ, map_root_eq_kummerRootRatio_mul hn0 τ, h i]
    · rw [hσ x hz, hτ x hz]
  | algebraMap c => rw [AlgEquiv.commutes, AlgEquiv.commutes]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

noncomputable def kummerRootRatioHom (m : ℕ) (hn0 : ∀ i, n i ≠ 0)
    (hnm : ∀ i, ∃ g : K, n i ^ m = algebraMap K L g)
    (I : Subgroup (L ≃ₐ[K] L)) (hI : ∀ σ ∈ I, FixesRootsOfUnity m σ) : I →* (Fin r → Lˣ) where
  toFun σ i := Units.mk0 (kummerRootRatio n (σ : L ≃ₐ[K] L) i) (kummerRootRatio_ne_zero hn0 (σ : L ≃ₐ[K] L) i)
  map_one' := by
    funext i; ext; simp [kummerRootRatio, div_self (hn0 i)]
  map_mul' σ τ := by
    funext i; ext
    simp only [Subgroup.coe_mul, Units.val_mk0, Pi.mul_apply, Units.val_mul]
    exact kummerRootRatio_mul m hn0 hnm σ τ (hI σ σ.2) i

theorem kummerRootRatioHom_injective (m : ℕ) (hn0 : ∀ i, n i ≠ 0)
    (hnm : ∀ i, ∃ g : K, n i ^ m = algebraMap K L g)
    (hgen : IntermediateField.adjoin K (Set.range n ∪ {z : L | z ^ m = 1}) = ⊤)
    (I : Subgroup (L ≃ₐ[K] L)) (hI : ∀ σ ∈ I, FixesRootsOfUnity m σ) :
    Function.Injective (kummerRootRatioHom m hn0 hnm I hI) := by
  intro σ τ h
  apply Subtype.ext
  refine eq_of_kummerRootRatio_eq m hn0 hgen σ τ (hI σ σ.2) (hI τ τ.2) fun i => ?_
  have := congrArg (fun f => ((f i : Lˣ) : L)) h
  simpa [kummerRootRatioHom] using this

def kummerCharacterKernel (hn0 : ∀ i, n i ≠ 0) (I : Subgroup (L ≃ₐ[K] L)) : AddSubgroup (Fin r → ℤ) where
  carrier := {a | ∀ σ ∈ I, kummerCharacter n σ a = 1}
  add_mem' {a b} ha hb σ hσ := by rw [kummerCharacter_add hn0, ha σ hσ, hb σ hσ, one_mul]
  zero_mem' σ _ := kummerCharacter_zero σ
  neg_mem' {a} ha σ hσ := by rw [kummerCharacter_neg, ha σ hσ, inv_one]

open Classical in

theorem sum_kummerCharacter_eq (m : ℕ) (hn0 : ∀ i, n i ≠ 0) (hnm : ∀ i, ∃ g : K, n i ^ m = algebraMap K L g)
    (I : Subgroup (L ≃ₐ[K] L)) [Fintype I] (hI : ∀ σ ∈ I, FixesRootsOfUnity m σ) (b : Fin r → ℤ) :
    ∑ σ : I, kummerCharacter n (σ : L ≃ₐ[K] L) b = if b ∈ kummerCharacterKernel hn0 I then (Fintype.card I : L) else 0 := by
  split_ifs with hb
  · have hb' : ∀ τ ∈ I, kummerCharacter n τ b = 1 := hb
    rw [Finset.sum_congr rfl fun (σ : I) _ => hb' σ.1 σ.2]; simp
  · have : ∃ τ ∈ I, kummerCharacter n τ b ≠ 1 := by
      by_contra hc; push Not at hc; exact hb hc
    obtain ⟨τ, hτ, hτb⟩ := this
    have e : kummerCharacter n τ b * ∑ σ : I, kummerCharacter n (σ : L ≃ₐ[K] L) b = ∑ σ : I, kummerCharacter n (σ : L ≃ₐ[K] L) b := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft (⟨τ, hτ⟩ : I)) _ _ fun σ => ?_
      simp only [Equiv.coe_mulLeft, Subgroup.coe_mul]
      rw [kummerCharacter_mul m hn0 hnm τ σ (hI τ hτ)]
    have e2 : (kummerCharacter n τ b - 1) * ∑ σ : I, kummerCharacter n (σ : L ≃ₐ[K] L) b = 0 := by rw [sub_mul, e]; ring
    exact (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hτb)

open Classical in

theorem linearIndependent_kummerMonomial_reps [CharZero L] (m : ℕ) (hn0 : ∀ i, n i ≠ 0)
    (hnm : ∀ i, ∃ g : K, n i ^ m = algebraMap K L g)
    (I : Subgroup (L ≃ₐ[K] L)) [Fintype I] (hI : ∀ σ ∈ I, FixesRootsOfUnity m σ)
    (rep : (Fin r → ℤ) ⧸ kummerCharacterKernel hn0 I → (Fin r → ℤ))
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : (Fin r → ℤ) ⧸ kummerCharacterKernel hn0 I) = χ) :
    LinearIndependent K (fun χ => kummerMonomial n (rep χ)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum χ0 hχ0

  let T : L → L := fun x => ∑ σ : I, (kummerCharacter n (σ : L ≃ₐ[K] L) (rep χ0))⁻¹ * (σ : L ≃ₐ[K] L) x
  have hT0 : T 0 = 0 := by simp [T]
  have hTsum : T (∑ ψ ∈ s, g ψ • kummerMonomial n (rep ψ)) =
      ∑ ψ ∈ s, g ψ • ((∑ σ : I, kummerCharacter n (σ : L ≃ₐ[K] L) (rep ψ + -rep χ0)) * kummerMonomial n (rep ψ)) := by
    simp only [T, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes]
    rw [map_kummerMonomial hn0, kummerCharacter_add hn0, kummerCharacter_neg]
    ring
  have hmemiff : ∀ ψ, (rep ψ + -rep χ0 ∈ kummerCharacterKernel hn0 I) ↔ ψ = χ0 := by
    intro ψ
    have e1 : ψ = χ0 ↔ (QuotientAddGroup.mk (rep ψ) : (Fin r → ℤ) ⧸ kummerCharacterKernel hn0 I) =
        QuotientAddGroup.mk (rep χ0) := by rw [hrep, hrep]
    rw [e1, QuotientAddGroup.eq]
    have e2 : -rep ψ + rep χ0 = -(rep ψ + -rep χ0) := by abel
    rw [e2, neg_mem_iff]
  rw [hsum, hT0] at hTsum
  simp_rw [sum_kummerCharacter_eq m hn0 hnm I hI, hmemiff] at hTsum
  simp only [ite_mul, zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq', hχ0, if_true] at hTsum
  have hne : (Fintype.card I : L) * kummerMonomial n (rep χ0) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (kummerMonomial_ne_zero hn0 _)
  rw [eq_comm, smul_eq_zero] at hTsum
  exact hTsum.resolve_right hne

theorem kummerMonomial_mem_span_reps (hn0 : ∀ i, n i ≠ 0) (I : Subgroup (L ≃ₐ[K] L))
    (hM : ∀ a ∈ kummerCharacterKernel hn0 I, kummerMonomial n a ∈ Set.range (algebraMap K L))
    (rep : (Fin r → ℤ) ⧸ kummerCharacterKernel hn0 I → (Fin r → ℤ))
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : (Fin r → ℤ) ⧸ kummerCharacterKernel hn0 I) = χ) (a : Fin r → ℤ) :
    kummerMonomial n a ∈ Submodule.span K (Set.range fun χ => kummerMonomial n (rep χ)) := by
  set χ : (Fin r → ℤ) ⧸ kummerCharacterKernel hn0 I := QuotientAddGroup.mk a
  have hd : a + -rep χ ∈ kummerCharacterKernel hn0 I := by
    have h := hrep χ
    rw [QuotientAddGroup.eq] at h
    have : a + -rep χ = -rep χ + a := by abel
    rw [this]; exact h
  obtain ⟨c, hc⟩ := hM _ hd
  have e : kummerMonomial n a = c • kummerMonomial n (rep χ) := by
    rw [Algebra.smul_def, hc, ← kummerMonomial_add hn0]; congr 1; abel
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨χ, rfl⟩)

theorem span_kummerMonomial_reps_eq_adjoin (m : ℕ) (hm1 : 1 ≤ m) (hn0 : ∀ i, n i ≠ 0)
    (hnm : ∀ i, ∃ g : K, n i ^ m = algebraMap K L g) (I : Subgroup (L ≃ₐ[K] L))
    (hM : ∀ a ∈ kummerCharacterKernel hn0 I, kummerMonomial n a ∈ Set.range (algebraMap K L))
    (rep : (Fin r → ℤ) ⧸ kummerCharacterKernel hn0 I → (Fin r → ℤ))
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : (Fin r → ℤ) ⧸ kummerCharacterKernel hn0 I) = χ) :
    Submodule.span K (Set.range fun χ => kummerMonomial n (rep χ)) =
      Subalgebra.toSubmodule (IntermediateField.adjoin K (Set.range n)).toSubalgebra := by
  set W := Submodule.span K (Set.range fun χ => kummerMonomial n (rep χ))
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨χ, rfl⟩
    show kummerMonomial n (rep χ) ∈ IntermediateField.adjoin K (Set.range n)
    exact prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin K (Set.range n) (Set.mem_range_self i)) _
  · have halg : ∀ x ∈ Set.range n, IsAlgebraic K x := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨g, hg⟩ := hnm i
      exact (IsIntegral.of_pow (by omega : 0 < m) (by rw [hg]; exact isIntegral_algebraMap)).isAlgebraic
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
    have hmulmon : ∀ a, ∀ y ∈ W, kummerMonomial n a * y ∈ W := by
      intro a y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨ψ, rfl⟩ := hy
        rw [← kummerMonomial_add hn0]; exact kummerMonomial_mem_span_reps hn0 I hM rep hrep _
      | zero => rw [mul_zero]; exact W.zero_mem
      | add y z _ _ hy hz => rw [mul_add]; exact W.add_mem hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact W.smul_mem c hy
    have hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
      intro x hx y hy
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨χ, rfl⟩ := hx; exact hmulmon _ y hy
      | zero => rw [zero_mul]; exact W.zero_mem
      | add x z _ _ hx hz => rw [add_mul]; exact W.add_mem hx hz
      | smul c x _ hx => rw [smul_mul_assoc]; exact W.smul_mem c hx
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have : n i = kummerMonomial n (Pi.single i 1) := by
        simp [kummerMonomial, Pi.single_apply, Finset.prod_ite_eq']
      rw [this]; exact kummerMonomial_mem_span_reps hn0 I hM rep hrep _
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one, ← kummerMonomial_zero (n := n)]
      exact W.smul_mem c (kummerMonomial_mem_span_reps hn0 I hM rep hrep 0)
    | add x y _ _ hx hy => exact W.add_mem hx hy
    | mul x y _ _ hx hy => exact hmul x hx y hy

theorem kummerMonomial_unit_mem_of_inertia (m : ℕ) (hn0 : ∀ i, n i ≠ 0)
    (hnm : ∀ i, ∃ g : K, n i ^ m = algebraMap K L g) (R : Subring L) (hm : (m : L)⁻¹ ∈ R)
    (hm0 : (m : L) ≠ 0) (hμ : ∀ z : L, z ^ m = 1 → z ∈ R)
    (I : Subgroup (L ≃ₐ[K] L)) (hI : ∀ σ ∈ I, ∀ x ∈ R, HasNoInverseIn R (σ x - x))
    (c : K) (a : Fin r → ℤ) (hR : algebraMap K L c * kummerMonomial n a ∈ R) (hinv : L) (hinvR : hinv ∈ R)
    (hu : algebraMap K L c * kummerMonomial n a * hinv = 1) : a ∈ kummerCharacterKernel hn0 I := by
  intro σ hσ
  have hchi : kummerCharacter n σ a ^ m = 1 := by
    rw [kummerCharacter, ← prod_pow]
    refine prod_eq_one fun i _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, kummerRootRatio_pow_eq_one m hn0 hnm, one_zpow]
  refine eq_one_of_inertia_of_root_of_unity m R hm hm0 σ (hI σ hσ) _ hinv hR hinvR hu _ (hμ _ hchi) hchi ?_
  rw [map_mul, AlgEquiv.commutes, map_kummerMonomial hn0]; ring

end kummer

end Foliation.Curves.LocalToGlobal
