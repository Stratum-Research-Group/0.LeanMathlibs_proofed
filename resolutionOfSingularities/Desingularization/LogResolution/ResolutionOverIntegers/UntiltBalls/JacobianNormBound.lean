import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isDomain (V : PerfectCompleteValuation p O) : IsDomain O := by
  have hnt : Nontrivial O := ⟨⟨0, 1, fun h => by
    have := congrArg V.v h; simp at this⟩⟩
  exact @NoZeroDivisors.to_isDomain _ _ hnt ⟨fun {x y} hxy => by
    have := congrArg V.v hxy
    rw [map_mul, map_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (V.eq_zero _ h)
    · exact Or.inr (V.eq_zero _ h)⟩

theorem ne_zero_of_isDistinguished (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (h : IsDistinguished V ξ) : ξ ≠ 0 := by
  have := isDomain V
  obtain ⟨a, w, -, hw, rfl⟩ := h
  intro h0
  have h1 := congrArg (fun x : WittVector p O => x.coeff 0) h0
  simp only [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, WittVector.coeff_p_zero,
    zero_mul, add_zero, WittVector.teichmuller_coeff_zero, WittVector.zero_coeff] at h1
  subst h1
  rw [WittVector.teichmuller_zero, zero_add] at h0
  exact WittVector.p_nonzero p O ((IsUnit.mul_left_eq_zero hw).1 h0)

theorem constantCoeff_algebraMap {n : ℕ} (x : WittVector p O) :
    constantCoeff (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x) = x := by
  rw [← MvPowerSeries.c_eq_algebraMap, constantCoeff_C]

theorem coeff_single_one_mul {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (F K : MvPowerSeries (Fin n) R) :
    coeff (Finsupp.single i 1) (F * K) =
      constantCoeff F * coeff (Finsupp.single i 1) K +
        coeff (Finsupp.single i 1) F * constantCoeff K := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

theorem hasSubst_of_constantCoeff_eq_zero {R : Type*} [CommRing R] {n : ℕ} (Θ : Fin n → MvPowerSeries (Fin n) R)
    (hΘ : ∀ k, constantCoeff (Θ k) = 0) : HasSubst Θ :=
  ⟨fun s => by rw [hΘ s]; exact IsNilpotent.zero, fun _ => Set.toFinite _⟩

noncomputable def substMonomial {R : Type*} [CommRing R] {n : ℕ} (Θ : Fin n → MvPowerSeries (Fin n) R)
    (d : Fin n →₀ ℕ) : MvPowerSeries (Fin n) R :=
  d.prod fun s e => Θ s ^ e

theorem constantCoeff_substMonomial_of_ne_zero {R : Type*} [CommRing R] {n : ℕ} (Θ : Fin n → MvPowerSeries (Fin n) R)
    (hΘ : ∀ k, constantCoeff (Θ k) = 0) {d : Fin n →₀ ℕ} (hd : d ≠ 0) :
    constantCoeff (substMonomial Θ d) = 0 := by
  classical
  unfold substMonomial
  rw [map_finsuppProd]
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hd
  apply Finset.prod_eq_zero (i := s)
  · exact Finsupp.mem_support_iff.2 hs
  · show constantCoeff (Θ s ^ d s) = 0
    rw [map_pow, hΘ s]; exact zero_pow (by simpa using hs)

theorem coeff_single_substMonomial_of_ne_single {R : Type*} [CommRing R] {n : ℕ} (Θ : Fin n → MvPowerSeries (Fin n) R)
    (hΘ : ∀ k, constantCoeff (Θ k) = 0) (k : Fin n) {d : Fin n →₀ ℕ}
    (hd : ∀ l, d ≠ Finsupp.single l 1) :
    coeff (Finsupp.single k 1) (substMonomial Θ d) = 0 := by
  classical
  by_cases h0 : d = 0
  · subst h0
    simp only [substMonomial, Finsupp.prod_zero_index, coeff_one]
    rw [if_neg]; exact (Finsupp.single_ne_zero.2 one_ne_zero)
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 h0
  have hle : Finsupp.single s 1 ≤ d := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs)
  set d' := d - Finsupp.single s 1 with hd'
  have hsum : d = d' + Finsupp.single s 1 := (tsub_add_cancel_of_le hle).symm
  have hd'0 : d' ≠ 0 := by
    intro h; apply hd s; rw [hsum, h, zero_add]
  have hpp : substMonomial Θ d = substMonomial Θ d' * Θ s := by
    rw [hsum]; unfold substMonomial
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun x e => Θ x ^ e) (by simp), pow_one]
  rw [hpp, coeff_single_one_mul, constantCoeff_substMonomial_of_ne_zero Θ hΘ hd'0, hΘ s]
  ring

theorem coeff_single_one_subst {R : Type*} [CommRing R] {n : ℕ} (Θ : Fin n → MvPowerSeries (Fin n) R)
    (hΘ : ∀ k, constantCoeff (Θ k) = 0) (f : MvPowerSeries (Fin n) R) (k : Fin n) :
    coeff (Finsupp.single k 1) (subst Θ f) =
      ∑ l, coeff (Finsupp.single l 1) f * coeff (Finsupp.single k 1) (Θ l) := by
  classical
  rw [coeff_subst (hasSubst_of_constantCoeff_eq_zero Θ hΘ)]
  have hsupp : (Function.support fun d : Fin n →₀ ℕ =>
      coeff d f • coeff (Finsupp.single k 1) (d.prod fun s e => Θ s ^ e)) ⊆
      ↑(Finset.univ.image fun l : Fin n => Finsupp.single l 1) := by
    intro d hd
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    by_contra hne
    push Not at hne
    apply hd
    show coeff d f • coeff (Finsupp.single k 1) (substMonomial Θ d) = 0
    rw [coeff_single_substMonomial_of_ne_single Θ hΘ k (fun l h => hne l h.symm), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image (fun a _ b _ h => Finsupp.single_left_injective one_ne_zero h)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finsupp.prod_single_index (h := fun x e => Θ x ^ e) (by simp), pow_one, smul_eq_mul]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem radiusPowLeJacobianNorm_of_untiltNormIsValuation (V : PerfectCompleteValuation p O) (n : ℕ) (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V) :
    RadiusPowLeJacobianNorm V n := by
  intro π₀ ρ h E Θ hπ _ _ hE hΘ hsub
  classical
  have := isDomain V
  set ξ := constantCoeff (distinguishedPowerSeries π₀ h) with hξdef
  have hξ : IsDistinguished V ξ := by
    have : ξ = (p : WittVector p O) - WittVector.teichmuller p π₀ * constantCoeff h := by
      simp only [hξdef, distinguishedPowerSeries, map_sub, map_mul, constantCoeff_algebraMap]
    rw [this]; exact hD π₀ _ hπ
  obtain ⟨hT1, hmul, _, _, _, hle1, hcong, _, _, _, _⟩ := hN ξ hξ
  have hcc' : constantCoeff (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) = ξ := by
    rw [hξdef, rescaleByTeichmuller, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_rescale]
    simp
  have hw : ∀ i, ∃ w : MvPowerSeries (Fin n) (WittVector p O),
      subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p ρ) * X i
        = rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h) * w :=
    fun i => Ideal.mem_span_singleton.1 (hsub i)
  choose w hw using hw
  have hw0 : ∀ i, constantCoeff (w i) = 0 := by
    intro i
    have := congrArg constantCoeff (hw i)
    rw [map_sub, constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_eq_zero Θ hΘ) hΘ (hE i), map_mul, map_mul,
      constantCoeff_X, mul_zero, sub_zero, hcc'] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (ne_zero_of_isDistinguished V hξ)
  have hlin : ∀ i k, (∑ l, coeff (Finsupp.single l 1) (E i) * coeff (Finsupp.single k 1) (Θ l))
      - (if i = k then WittVector.teichmuller p ρ else 0) ∈ Ideal.span {ξ} := by
    intro i k
    have := congrArg (coeff (Finsupp.single k 1)) (hw i)
    rw [map_sub, coeff_single_one_subst Θ hΘ, ← MvPowerSeries.c_eq_algebraMap, coeff_C_mul, coeff_X,
      coeff_single_one_mul (F := rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)), hcc', hw0, mul_zero, add_zero] at this
    rw [Ideal.mem_span_singleton]
    refine ⟨coeff (Finsupp.single k 1) (w i), ?_⟩
    rw [← this]
    by_cases hik : i = k
    · subst hik; simp
    · rw [if_neg hik, if_neg (fun h => hik (Finsupp.single_left_injective one_ne_zero h).symm)]
      simp
  let ME : Matrix (Fin n) (Fin n) (WittVector p O) :=
    Matrix.of fun i k => coeff (Finsupp.single k 1) (E i)
  let MT : Matrix (Fin n) (Fin n) (WittVector p O) :=
    Matrix.of fun l k => coeff (Finsupp.single k 1) (Θ l)
  have hmat : (Ideal.Quotient.mk (Ideal.span {ξ})).mapMatrix (ME * MT) =
      Matrix.diagonal (fun _ => Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p ρ)) := by
    ext i k
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply, Matrix.mul_apply]
    simp only [ME, MT, Matrix.of_apply]
    rw [Ideal.Quotient.eq.2 (hlin i k)]
    split_ifs <;> simp
  have hdet : Ideal.Quotient.mk (Ideal.span {ξ}) (ME.det * MT.det) =
      Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p (ρ ^ n)) := by
    rw [← Matrix.det_mul, RingHom.map_det, hmat, Matrix.det_diagonal, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, map_pow (WittVector.teichmuller p), map_pow]
  have hcg := hcong _ _ (Ideal.Quotient.eq.1 hdet)
  rw [hmul, hT1, map_pow] at hcg
  rw [← hcg]
  exact mul_le_of_le_one_right (by positivity) (hle1 _)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
