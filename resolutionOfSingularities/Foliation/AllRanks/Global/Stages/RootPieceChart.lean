import Foliation.AllRanks.Global.Stages.RootChartIdentification

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u v

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem radicalZpow_neg_mul_radical_pow {M : Type v} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (b : ℕ) :
    ci.radicalZpow (-(b : ℤ)) * ci.radical ^ b = 1 := by
  have hinv : ci.radicalInv * ci.radical = 1 := by
    unfold BlowupChartData.radicalInv BlowupChartData.radical
    rw [mul_comm, ← IsLocalization.mk'_one (M := Submonoid.powers (AdjoinRoot.root ci.radicalPolynomial)) ci.AdjoinRadicalAway
      (AdjoinRoot.root ci.radicalPolynomial)]
    rw [← IsLocalization.mk'_mul, one_mul, mul_one]
    exact IsLocalization.mk'_self _ (Submonoid.mem_powers _)
  unfold BlowupChartData.radicalZpow
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have hneg : ¬ (0 ≤ -(b : ℤ)) := by omega
    rw [if_neg hneg]
    have : (-(-(b : ℤ))).toNat = b := by simp
    rw [this, ← mul_pow, hinv, one_pow]

theorem rootPiece_map_mem_adjoin {M : Type v} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (π : M →+* E)
    (π1 : ci.chartRing →+* E) (hcomp : ∀ f, π1 (algebraMap M ci.chartRing f) = π f) {t : E} (ht : π1 ci.radicalInChart = t) (ht0 : t ≠ 0) :
    ∀ m, π1 m ∈ IntermediateField.adjoin k (Set.range π ∪ {t}) := by
  rintro ⟨y, hy⟩
  have hsub : ∀ z ∈ Set.range π, z ∈ IntermediateField.adjoin k (Set.range π ∪ {t}) :=
    fun z hz => IntermediateField.subset_adjoin k _ (Or.inl hz)
  have htL : t ∈ IntermediateField.adjoin k (Set.range π ∪ {t}) := IntermediateField.subset_adjoin k _ (Or.inr rfl)
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨q, hq, rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      have : (⟨ci.radical, _⟩ : ci.chartRing) = ci.radicalInChart := rfl
      rw [this, ht]; exact htL
    · have hmem : ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ)) ∈ ci.chartRing :=
        Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
      have hrel : (⟨ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ)), hmem⟩ : ci.chartRing) * ci.radicalInChart ^ q.2 = algebraMap M ci.chartRing q.1 := by
        apply Subtype.ext
        show ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ)) * ci.radical ^ q.2 = algebraMap M ci.AdjoinRadicalAway q.1
        rw [mul_assoc, radicalZpow_neg_mul_radical_pow, mul_one]; rfl
      have h2 := congrArg π1 hrel
      rw [map_mul, map_pow, ht, hcomp] at h2
      have e1 : π1 ⟨ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ)), hmem⟩ = π q.1 / t ^ q.2 := by
        rw [← h2, mul_div_assoc, div_self (pow_ne_zero _ ht0), mul_one]
      rw [e1]
      exact IntermediateField.div_mem _ (hsub _ ⟨q.1, rfl⟩) (pow_mem htL _)
  | algebraMap m =>
    have : (⟨algebraMap M ci.AdjoinRadicalAway m, _⟩ : ci.chartRing) = algebraMap M ci.chartRing m := rfl
    rw [this, hcomp]; exact hsub _ ⟨m, rfl⟩
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ : ci.chartRing) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, RingHom.map_add]; exact IntermediateField.add_mem _ ihx ihy
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ : ci.chartRing) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, map_mul]; exact IntermediateField.mul_mem _ ihx ihy

theorem isIntegral_of_intSubalgebra_le {S : Subalgebra ℤ E} {T : Subalgebra k E} (h : ∀ y ∈ S, y ∈ T) {x : E}
    (hx : IsIntegral S x) : IsIntegral T x := by
  obtain ⟨p, hpm, hp⟩ := hx
  let φ : S →+* T :=
    { toFun := fun y => ⟨y, h y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨p.map φ, hpm.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have e1 : (algebraMap T E).comp φ = algebraMap S E := RingHom.ext fun _ => rfl
  rw [e1]
  exact hp

set_option maxHeartbeats 1600000 in

theorem rootPiece_chart_eq_rootChart {M : Type v} [CommRing M] {r : ℕ} (ci : BlowupChartData M r) (π : M →+* E) (π1 : ci.chartRing →+* E)
    (hcomp : ∀ f, π1 (algebraMap M ci.chartRing f) = π f) {t : E} (ht : π1 ci.radicalInChart = t) (hF0 : π ci.radicand ≠ 0)
    (htF : t ^ (ci.denominator * ci.exponent) = π ci.radicand) (hwN : 0 < ci.denominator * ci.exponent)
    (hrange : (Set.range π ∪ {t} ∪ {z | ∃ f ∈ ci.reesIdeal ci.exponent, z = π f * (π ci.radicand)⁻¹}) ⊆ Set.range π1)
    (hint : ∀ m, IsIntegral (adjoinRootAndQuotients ci π t) (π1 m)) {Bh : Subalgebra k E}
    (hDB : Algebra.adjoin k (Set.range π) ≤ Bh) (hBn : Bh ≤ normE (Algebra.adjoin k (Set.range π))) :
    normE (Algebra.adjoin k (Set.range π1)) =
      rootChart Bh (spanIn Bh (π '' (ci.reesIdeal ci.exponent : Set M))) (π ci.radicand) t := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hwN.ne'] at htF
    exact hF0 htF.symm
  have hπA : ∀ m, π m ∈ Algebra.adjoin k (Set.range π1) :=
    fun m => Algebra.subset_adjoin (hrange (Or.inl (Or.inl ⟨m, rfl⟩)))
  refine normE_eq_rootChart (G := π '' (ci.reesIdeal ci.exponent : Set M)) (e := ci.denominator * ci.exponent) hDB hBn
    (Algebra.subset_adjoin ⟨ci.radicand, rfl⟩) hwN htF ?_ ?_ ?_ ?_ ?_
  · exact Algebra.adjoin_le (by rintro _ ⟨m, rfl⟩; exact hπA m)
  · exact Algebra.subset_adjoin (hrange (Or.inl (Or.inr rfl)))
  · rintro _ ⟨g, hg, rfl⟩
    rw [div_eq_mul_inv]
    exact Algebra.subset_adjoin (hrange (Or.inr ⟨g, hg, rfl⟩))
  · intro x hx
    have hle : Algebra.adjoin k (Set.range π1) ≤
        (IntermediateField.adjoin k ((Algebra.adjoin k (Set.range π) : Set E) ∪ {t})).toSubalgebra := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨m, rfl⟩
      refine IntermediateField.adjoin.mono k _ _ ?_ (rootPiece_map_mem_adjoin (k := k) ci π π1 hcomp ht ht0 m)
      exact Set.union_subset_union_left _ (fun z hz => Algebra.subset_adjoin hz)
    exact hle hx
  · intro x hx
    have hSG : adjoinRootAndQuotients ci π t ≤ (Algebra.adjoin k ((Algebra.adjoin k (Set.range π) : Set E) ∪
        (fun f => f / π ci.radicand) '' (π '' (ci.reesIdeal ci.exponent : Set M)) ∪ {t})).restrictScalars ℤ := by
      refine Algebra.adjoin_le ?_
      rintro y ((⟨m, rfl⟩ | hy) | ⟨f, hf, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl (Algebra.subset_adjoin ⟨m, rfl⟩)))
      · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact Algebra.subset_adjoin (Or.inr rfl)
      · refine Algebra.subset_adjoin (Or.inl (Or.inr ⟨π f, ⟨f, hf, rfl⟩, ?_⟩))
        show π f / π ci.radicand = π f * (π ci.radicand)⁻¹
        rw [div_eq_mul_inv]
    have hle : Algebra.adjoin k (Set.range π1) ≤ (integralClosure (Algebra.adjoin k
        ((Algebra.adjoin k (Set.range π) : Set E) ∪ (fun f => f / π ci.radicand) '' (π '' (ci.reesIdeal ci.exponent : Set M)) ∪ {t})) E).restrictScalars k := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨m, rfl⟩
      exact isIntegral_of_intSubalgebra_le (fun y hy => hSG hy) (hint m)
    exact hle hx

end Foliation.AllRanks.Global.Stages

end
