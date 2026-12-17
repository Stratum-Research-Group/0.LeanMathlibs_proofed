import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees AddMonoidAlgebra

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma isIntegralOverIdeal_algebraMap_of_mem {I : Ideal A} {a : A} (ha : a ∈ I) : IsIntegralOverIdeal I (algebraMap A K a) := by
  refine ⟨0, fun i => if i = 1 then -a else 0, fun i => ?_, ?_⟩
  · beta_reduce
    split_ifs with h
    · subst h
      simpa using I.neg_mem ha
    · exact Submodule.zero_mem _
  · simp

lemma isIntegralOverIdeal_mono {I J : Ideal A} (hIJ : I ≤ J) {x : K} (hx : IsIntegralOverIdeal I x) : IsIntegralOverIdeal J x := by
  obtain ⟨n, c, hc, he⟩ := hx
  exact ⟨n, c, fun i => Ideal.pow_right_mono hIJ i (hc i), he⟩

lemma isIntegralOverIdeal_mul_of_mem {I J : Ideal A} {x : K} (hx : IsIntegralOverIdeal I x) {t : A} (ht : t ∈ J) :
    IsIntegralOverIdeal (I * J) (algebraMap A K t * x) := by
  obtain ⟨n, c, hc, he⟩ := hx
  refine ⟨n, fun i => c i * t ^ i, fun i => ?_, ?_⟩
  · rw [mul_pow]
    exact Ideal.mul_mem_mul (hc i) (Ideal.pow_mem_pow ht i)
  · beta_reduce
    have key : ∀ i ∈ Finset.range (n + 1), algebraMap A K (c (i + 1) * t ^ (i + 1)) * (algebraMap A K t * x) ^ (n - i) =
        algebraMap A K t ^ (n + 1) * (algebraMap A K (c (i + 1)) * x ^ (n - i)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      simp only [map_mul, map_pow, mul_pow]
      rw [show n + 1 = (i + 1) + (n - i) by omega, pow_add]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← mul_add, he, mul_zero]

end

lemma eq_zero_of_single_one_mul_eq_zero {K : Type u} [CommRing K] {Y : AddMonoidAlgebra K (ℕ × ℕ)} (m : ℕ × ℕ)
    (h : single m (1 : K) * Y = 0) : Y = 0 := by
  ext d
  have hd := congrArg (fun Z : AddMonoidAlgebra K (ℕ × ℕ) => Z.coeff (m + d)) h
  simpa [AddMonoidAlgebra.coeff_single_mul_add] using hd

lemma addMonoidAlgebra_single_congr {K : Type u} [CommRing K] {d d' : ℕ × ℕ} {c c' : K} (hd : d = d') (hc : c = c') :
    (single d c : AddMonoidAlgebra K (ℕ × ℕ)) = single d' c' := by
  subst hd
  subst hc
  rfl

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)

lemma coe_reesMonomial {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    ((Q.generator hx : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) = single ν x := rfl

lemma coe_algebraMap_reesAlgebra (s : A) :
    ((algebraMap A Q.bigradedAlgebra s : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) = single 0 (algebraMap A K s) := rfl

variable {Q} {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))

lemma rees_chart_exceptionalGenerator_eq : Q.chartParameter h₁ h₂ = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) *
    IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) := rfl

lemma mul_chartDenominator_eq_zero_of_mul_eq_zero (X : Q.bigradedAlgebra) (hX : X * (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) = 0) :
    X * (Q.generator h₁ * Q.generator h₂) = 0 := by
  apply Subtype.ext
  have hX' := congrArg Subtype.val hX
  simp only [Subalgebra.coe_mul, Subalgebra.coe_zero, coe_reesMonomial, single_mul_single] at hX' ⊢
  apply eq_zero_of_single_one_mul_eq_zero ((1, 0) : ℕ × ℕ)
  calc single ((1, 0) : ℕ × ℕ) (1 : K) * ((X : AddMonoidAlgebra K (ℕ × ℕ)) * single ((n + 1, 0) + (0, n' + 1)) (m₁ * m₂))
      = single ((0, 1) : ℕ × ℕ) (1 : K) * ((X : AddMonoidAlgebra K (ℕ × ℕ)) * single ((1, n') + (n + 1, 0)) (m₂ * m₁)) := by
        rw [mul_left_comm, single_mul_single, mul_left_comm (single ((0, 1) : ℕ × ℕ) (1 : K)), single_mul_single]
        congr 1
        apply addMonoidAlgebra_single_congr
        · ext <;> simp <;> omega
        · ring
    _ = 0 := by rw [hX', mul_zero]

lemma rees_chart_exceptionalGenerator_mem_nonZeroDivisors : Q.chartParameter h₁ h₂ ∈ nonZeroDivisors (Q.Chart h₁ h₂) := by
  rw [rees_chart_exceptionalGenerator_eq]
  refine Submonoid.mul_mem _ ?_ (IsUnit.of_mul_eq_one_right _
    (IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂))).mem_nonZeroDivisors
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  obtain ⟨k, x, hx⟩ := IsLocalization.Away.surj (Q.generator h₁ * Q.generator h₂) z
  have hu : IsUnit (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) ^ k) :=
    IsLocalization.Away.algebraMap_pow_isUnit _ k
  have hx0 : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (x * (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁)) = 0 := by
    rw [map_mul, ← hx, mul_right_comm, hz, zero_mul]
  obtain ⟨⟨c, j, rfl⟩, hc⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) _ _).mp hx0
  have h6 := mul_chartDenominator_eq_zero_of_mul_eq_zero h₁ h₂ ((Q.generator h₁ * Q.generator h₂) ^ j * x)
    (by rw [mul_assoc]; exact hc)
  have hxa : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) x = 0 := by
    refine (IsLocalization.map_eq_zero_iff (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) _ _).mpr
      ⟨⟨(Q.generator h₁ * Q.generator h₂) ^ (j + 1), j + 1, rfl⟩, ?_⟩
    show (Q.generator h₁ * Q.generator h₂) ^ (j + 1) * x = 0
    rw [pow_succ]
    linear_combination h6
  rw [hxa] at hx
  exact (hu.mul_left_eq_zero).mp hx

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : BigradedData A K} {cc IS : Ideal A}

lemma mem_reesGradedPiece_iff (hQ : IsReesData Q cc IS) (ν : ℕ × ℕ) (x : K) :
    x ∈ Q.piece ν ↔ IsIntegralOverIdeal (cc ^ (ν.1 + ν.2) * IS ^ ν.2) x := by
  rw [← SetLike.mem_coe, hQ.2 ν]
  rfl

lemma algebraMap_mem_reesGradedPiece_zero (hQ : IsReesData Q cc IS) {k : ℕ} {a : A} (ha : a ∈ cc ^ k * IS ^ k) :
    algebraMap A K a ∈ Q.piece (0, k) := by
  rw [mem_reesGradedPiece_iff hQ]
  apply isIntegralOverIdeal_algebraMap_of_mem
  simpa using ha

variable {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))

lemma reesChart_mul_exceptionalGenerator_mem_map (hQ : IsReesData Q cc IS) {k : ℕ} (hk : 1 ≤ k) {a : A} (ha : a ∈ cc ^ k * IS ^ k) :
    algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (algebraMap_mem_reesGradedPiece_zero hQ ha)) * Q.chartParameter h₁ h₂ ∈
      Ideal.map (algebraMap A (Q.Chart h₁ h₂)) IS := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hJ : cc ^ (j + 1) * IS ^ (j + 1) = IS * (cc ^ (j + 1) * IS ^ j) := by
    rw [pow_succ IS j]
    ring
  have hle : IS * (cc ^ (j + 1) * IS ^ j) ≤ cc ^ (j + 1) * IS ^ (j + 1) := by rw [hJ]
  have hu : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁) * algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂) *
      IsLocalization.Away.invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) = 1 := by
    rw [← map_mul]
    exact IsLocalization.Away.mul_invSelf _
  have H : ∀ x ∈ IS * (cc ^ (j + 1) * IS ^ j), ∃ hx : algebraMap A K x ∈ Q.piece (0, j + 1),
      algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx) * Q.chartParameter h₁ h₂ ∈
        Ideal.map (algebraMap A (Q.Chart h₁ h₂)) IS := by
    intro x hx
    refine Submodule.mul_induction_on hx (fun s hs b hb => ?_) (fun x y ihx ihy => ?_)
    · have hsb : algebraMap A K (s * b) ∈ Q.piece (0, j + 1) :=
        algebraMap_mem_reesGradedPiece_zero hQ (hle (Ideal.mul_mem_mul hs hb))
      have hb' : algebraMap A K b ∈ Q.piece (1, j) := by
        rw [mem_reesGradedPiece_iff hQ]
        apply isIntegralOverIdeal_algebraMap_of_mem
        show b ∈ cc ^ (1 + j) * IS ^ j
        rw [Nat.add_comm 1 j]
        exact hb
      refine ⟨hsb, ?_⟩
      have hid : Q.generator hsb * (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) =
          algebraMap A Q.bigradedAlgebra s * (Q.generator hb' * (Q.generator h₁ * Q.generator h₂)) := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, coe_reesMonomial, coe_algebraMap_reesAlgebra, single_mul_single]
        apply addMonoidAlgebra_single_congr
        · ext <;> simp <;> omega
        · rw [map_mul]
          ring
      have hid' := congrArg (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) hid
      simp only [map_mul, ← IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂)] at hid'
      have e : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hsb) * Q.chartParameter h₁ h₂ =
          algebraMap A (Q.Chart h₁ h₂) s * algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hb') := by
        rw [rees_chart_exceptionalGenerator_eq]
        simp only [map_mul]
        linear_combination IsLocalization.Away.invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) * hid' +
          (algebraMap A (Q.Chart h₁ h₂) s * algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hb')) * hu
      rw [e]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hs)
    · obtain ⟨hx', px⟩ := ihx
      obtain ⟨hy', py⟩ := ihy
      have hxy : algebraMap A K (x + y) ∈ Q.piece (0, j + 1) := by
        rw [map_add]
        exact add_mem hx' hy'
      refine ⟨hxy, ?_⟩
      have hg : Q.generator hxy = Q.generator hx' + Q.generator hy' := by
        apply Subtype.ext
        simp only [Subalgebra.coe_add, coe_reesMonomial, map_add, single_add]
      rw [hg, RingHom.map_add, add_mul]
      exact add_mem px py
  obtain ⟨_, hP⟩ := H a (hJ ▸ ha)
  exact hP

private lemma single_finset_sum_aux {R : Type u} [CommRing R] {ι : Type*} (s : Finset ι) (D : ℕ × ℕ) (f : ι → R) :
    ∑ i ∈ s, (single D (f i) : AddMonoidAlgebra R (ℕ × ℕ)) = single D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, single_add]

lemma map_centerIdeal_reesChart_eq_span_exceptionalGenerator (hQ : IsReesData Q cc IS) :
    Ideal.map (algebraMap A (Q.Chart h₁ h₂)) IS = Ideal.span {Q.chartParameter h₁ h₂} := by
  have hu : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁) * algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂) *
      IsLocalization.Away.invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) = 1 := by
    rw [← map_mul]
    exact IsLocalization.Away.mul_invSelf _
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    have h12 : m₁ * m₂ ∈ Q.piece (n + 1, n' + 1) := by
      simpa using Q.mul_mem_piece _ _ _ _ h₁ h₂
    have hW : algebraMap A K s * (m₁ * m₂) ∈ Q.piece (n, n' + 2) := by
      rw [mem_reesGradedPiece_iff hQ] at h12 ⊢
      dsimp only at h12 ⊢
      have h3 := isIntegralOverIdeal_mul_of_mem h12 hs
      rwa [show n + 1 + (n' + 1) = n + (n' + 2) by omega, mul_assoc, ← pow_succ] at h3
    have hid : algebraMap A Q.bigradedAlgebra s * ((Q.generator h₁ * Q.generator h₂) * (Q.generator h₁ * Q.generator h₂)) =
        Q.generator hW * (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, coe_reesMonomial, coe_algebraMap_reesAlgebra, single_mul_single]
      apply addMonoidAlgebra_single_congr
      · ext <;> simp <;> omega
      · ring
    have hid' := congrArg (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) hid
    simp only [map_mul, ← IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂)] at hid'
    refine ⟨algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hW) *
      IsLocalization.Away.invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂), ?_⟩
    rw [rees_chart_exceptionalGenerator_eq]
    simp only [map_mul]
    linear_combination (-(IsLocalization.Away.invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) ^ 2) * hid' +
      algebraMap A (Q.Chart h₁ h₂) s * (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁) *
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂) *
        IsLocalization.Away.invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) + 1) * hu
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have h2 := h₂
    rw [mem_reesGradedPiece_iff hQ] at h2
    dsimp only at h2
    rw [zero_add] at h2
    obtain ⟨N, c, hc, he⟩ := h2
    have hci : ∀ i, c (i + 1) ∈ cc ^ ((n' + 1) * (i + 1)) * IS ^ ((n' + 1) * (i + 1)) := by
      intro i
      have := hc (i + 1)
      rwa [mul_pow, ← pow_mul, ← pow_mul] at this
    have hterm : ∀ i ∈ Finset.range (N + 1),
        ((Q.generator (algebraMap_mem_reesGradedPiece_zero hQ (hci i)) * Q.generator h₂ ^ (N - i) : Q.bigradedAlgebra) :
          AddMonoidAlgebra K (ℕ × ℕ)) = single ((N + 1) • ((0, n' + 1) : ℕ × ℕ)) (algebraMap A K (c (i + 1)) * m₂ ^ (N - i)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, coe_reesMonomial, coe_reesMonomial, single_pow, single_mul_single]
      apply addMonoidAlgebra_single_congr _ rfl
      ext
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [show N + 1 = (N - i) + (i + 1) by omega]
        ring
    have hB : Q.generator h₂ ^ (N + 1) + ∑ i ∈ Finset.range (N + 1),
        Q.generator (algebraMap_mem_reesGradedPiece_zero hQ (hci i)) * Q.generator h₂ ^ (N - i) = 0 := by
      apply Subtype.ext
      rw [Subalgebra.coe_add, Subalgebra.coe_pow, coe_reesMonomial, single_pow, Subalgebra.coe_zero,
        AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl hterm, single_finset_sum_aux, ← single_add, he, single_zero]
    have hC := congrArg (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) hB
    simp only [RingHom.map_add, RingHom.map_finsetSum, map_mul, map_pow, map_zero] at hC
    have hγ : IsUnit (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂)) :=
      IsUnit.of_mul_eq_one (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁) *
        IsLocalization.Away.invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) (by rw [← hu]; ring)
    refine (Ideal.mul_unit_mem_iff_mem _ (hγ.pow (N + 1))).mp ?_
    rw [eq_neg_of_add_eq_zero_left hC, mul_neg, Finset.mul_sum]
    refine neg_mem (Ideal.sum_mem _ fun i _ => ?_)
    rw [← mul_assoc, mul_comm (Q.chartParameter h₁ h₂)]
    exact Ideal.mul_mem_right _ _ (reesChart_mul_exceptionalGenerator_mem_map h₁ h₂ hQ
      (Nat.one_le_iff_ne_zero.mpr (by positivity)) (hci i))

end

theorem rees_chart_ideal_principal_nonZeroDivisor : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartParameterRegular := by
  intro A K _ _ _ _ _ 𝔞 IS a b _ _ Q hQ n n' m₁ m₂ h₁ h₂
  exact ⟨rees_chart_exceptionalGenerator_mem_nonZeroDivisors h₁ h₂,
    map_centerIdeal_reesChart_eq_span_exceptionalGenerator h₁ h₂ hQ⟩

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
