import Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity.Localization
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.FormalTubes Polynomial

section

variable {S : Type u} [CommRing S]

private lemma span_chart_mem {A : Type*} [CommRing A] [Algebra S A] {C : Subalgebra S A} (𝔮 : Ideal C)
    (G : Set S) (w : A) (hC : ∀ z ∈ Ideal.span G, algebraMap S A z * w ∈ C)
    (hG : ∀ y (hy : y ∈ G), (⟨_, hC y (Ideal.subset_span hy)⟩ : C) ∈ 𝔮) :
    ∀ z (hz : z ∈ Ideal.span G), (⟨_, hC z hz⟩ : C) ∈ 𝔮 := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => convert 𝔮.zero_mem using 1; ext; simp
  | add x y hx hy ihx ihy => convert 𝔮.add_mem ihx ihy using 1; ext; simp [add_mul]
  | smul a x hx ih =>
    convert 𝔮.mul_mem_left (algebraMap S C a) ih using 1
    ext
    simp [smul_eq_mul, mul_assoc]

theorem exists_generator_not_mem (G : Set S) (j : S) (hj : j ∈ Ideal.span G) (Q : Ideal (normalizedBlowupChart (Ideal.span G) j))
    (hQ : (1 : normalizedBlowupChart (Ideal.span G) j) ∉ Q) :
    ∃ y, ∃ hy : y ∈ G, (⟨_, Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.mem_blowupChart_of_mem (Ideal.span G) j (Ideal.subset_span hy)⟩ :
      normalizedBlowupChart (Ideal.span G) j) ∉ Q := by
  by_contra hcon
  push Not at hcon
  have hC : ∀ z ∈ Ideal.span G, algebraMap S (Localization.Away j) z * IsLocalization.Away.invSelf j ∈
      normalizedBlowupChart (Ideal.span G) j := fun z hz =>
    Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.mem_blowupChart_of_mem (Ideal.span G) j hz
  have key := span_chart_mem Q G (IsLocalization.Away.invSelf j) hC hcon j hj
  apply hQ
  convert key using 1
  ext
  simp [IsLocalization.Away.mul_invSelf]

private lemma chart_subtype_mem_of_eq {A : Type*} [CommRing A] [Algebra S A] {C : Subalgebra S A}
    (𝔮 : Ideal C) {a b : A} (ha : a ∈ C) (hb : b ∈ C) (e : a = b) (h : (⟨b, hb⟩ : C) ∈ 𝔮) :
    (⟨a, ha⟩ : C) ∈ 𝔮 := by
  subst e
  exact h

theorem pow_ideal_chart_mem (J : Ideal S) (y : S) (C : Subalgebra S (Localization.Away y)) (𝔮 : Ideal C)
    (hC : ∀ x ∈ J, algebraMap S _ x * IsLocalization.Away.invSelf y ∈ C)
    (h𝔮 : ∀ x (hx : x ∈ J), (⟨_, hC x hx⟩ : C) ∈ 𝔮) :
    ∀ k : ℕ, ∀ c ∈ J ^ (k + 1), ∃ h : algebraMap S _ c * IsLocalization.Away.invSelf y ^ (k + 1) ∈ C,
      (⟨_, h⟩ : C) ∈ 𝔮 := by
  intro k
  induction k with
  | zero =>
    intro c hc
    rw [zero_add, pow_one] at hc
    have e : algebraMap S (Localization.Away y) c * IsLocalization.Away.invSelf y ^ (0 + 1) =
        algebraMap S (Localization.Away y) c * IsLocalization.Away.invSelf y := by rw [zero_add, pow_one]
    exact ⟨e ▸ hC c hc, chart_subtype_mem_of_eq 𝔮 _ (hC c hc) e (h𝔮 c hc)⟩
  | succ k ih =>
    intro c hc
    rw [pow_succ] at hc
    refine Submodule.mul_induction_on hc ?_ ?_
    · intro a ha b hb
      obtain ⟨h1, hq1⟩ := ih a ha
      have e : algebraMap S (Localization.Away y) (a * b) * IsLocalization.Away.invSelf y ^ (k + 1 + 1) =
          (algebraMap S (Localization.Away y) a * IsLocalization.Away.invSelf y ^ (k + 1)) *
            (algebraMap S (Localization.Away y) b * IsLocalization.Away.invSelf y) := by
        rw [map_mul, pow_succ _ (k + 1)]
        ring
      exact ⟨e ▸ C.mul_mem h1 (hC b hb),
        chart_subtype_mem_of_eq 𝔮 _ (C.mul_mem h1 (hC b hb)) e (𝔮.mul_mem_right (⟨_, hC b hb⟩ : C) hq1)⟩
    · intro a b ⟨h1, hq1⟩ ⟨h2, hq2⟩
      have e : algebraMap S (Localization.Away y) (a + b) * IsLocalization.Away.invSelf y ^ (k + 1 + 1) =
          algebraMap S (Localization.Away y) a * IsLocalization.Away.invSelf y ^ (k + 1 + 1) +
            algebraMap S (Localization.Away y) b * IsLocalization.Away.invSelf y ^ (k + 1 + 1) := by
        rw [map_add, add_mul]
      exact ⟨e ▸ C.add_mem h1 h2, chart_subtype_mem_of_eq 𝔮 _ (C.add_mem h1 h2) e (𝔮.add_mem hq1 hq2)⟩

private lemma gen_mem_blowupChart (J : Ideal S) (y b : S) (hb : b ∈ J) :
    algebraMap S (Localization.Away y) b * IsLocalization.Away.invSelf y ∈ blowupChart J y := by
  unfold blowupChart
  exact Algebra.subset_adjoin ⟨b, hb, rfl⟩

theorem pow_mem_blowupChart (J : Ideal S) (y : S) : ∀ k : ℕ, ∀ c ∈ J ^ k,
    algebraMap S _ c * IsLocalization.Away.invSelf y ^ k ∈ blowupChart J y := by
  intro k
  induction k with
  | zero =>
    intro c _
    rw [pow_zero, mul_one]
    exact Subalgebra.algebraMap_mem _ c
  | succ k ih =>
    intro c hc
    rw [pow_succ] at hc
    refine Submodule.mul_induction_on hc ?_ ?_
    · intro a ha b hb
      have e : algebraMap S (Localization.Away y) (a * b) * IsLocalization.Away.invSelf y ^ (k + 1) =
          (algebraMap S (Localization.Away y) a * IsLocalization.Away.invSelf y ^ k) *
            (algebraMap S (Localization.Away y) b * IsLocalization.Away.invSelf y) := by
        rw [map_mul, pow_succ]
        ring
      rw [e]
      exact Subalgebra.mul_mem _ (ih a ha) (gen_mem_blowupChart J y b hb)
    · intro a b ha hb
      rw [map_add, add_mul]
      exact Subalgebra.add_mem _ ha hb

theorem integral_relation_away (y x : S) (n : ℕ) (c : ℕ → S)
    (heq : y ^ n + ∑ i ∈ Finset.range n, c (n - i) * y ^ i = 0) :
    (algebraMap S (Localization.Away x) y * IsLocalization.Away.invSelf x) ^ n +
      ∑ i ∈ Finset.range n, algebraMap S _ (c (n - i)) * IsLocalization.Away.invSelf x ^ (n - i) *
        (algebraMap S (Localization.Away x) y * IsLocalization.Away.invSelf x) ^ i = 0 := by
  have h := congrArg (fun t => algebraMap S (Localization.Away x) t * IsLocalization.Away.invSelf x ^ n) heq
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, zero_mul, add_mul, Finset.sum_mul] at h
  rw [← h]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : n - i + i = n := Nat.sub_add_cancel (Finset.mem_range.1 hi).le
    rw [show IsLocalization.Away.invSelf x ^ n =
        IsLocalization.Away.invSelf x ^ (n - i) * IsLocalization.Away.invSelf x ^ i by rw [← pow_add, hi']]
    ring

private lemma chart_sum_mem {A : Type*} [CommRing A] [Algebra S A] {C : Subalgebra S A} (𝔮 : Ideal C)
    (s : Finset ℕ) (f : ℕ → A) (hf : ∀ i ∈ s, ∃ h : f i ∈ C, (⟨f i, h⟩ : C) ∈ 𝔮) :
    ∃ h : (∑ i ∈ s, f i) ∈ C, (⟨_, h⟩ : C) ∈ 𝔮 := by
  set T : C := ∑ i ∈ s.attach, (⟨f i, (hf i i.2).1⟩ : C) with hT
  have key : T ∈ 𝔮 := 𝔮.sum_mem fun i _ => (hf i i.2).2
  have hv : (T : A) = ∑ i ∈ s, f i := by
    rw [hT, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_attach s f
  exact ⟨hv ▸ T.2, chart_subtype_mem_of_eq 𝔮 _ T.2 hv.symm key⟩

theorem exists_mem_not_mem_of_integralClosure (J I : Ideal S) (hJI : J ≤ I) (y : S) (hy : y ∈ integralClosureOfIdeal J)
    (Q : Ideal (normalizedBlowupChart I y)) (hQ : (1 : normalizedBlowupChart I y) ∉ Q) :
    ∃ x, ∃ hx : x ∈ J, (⟨_, Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.mem_blowupChart_of_mem I y (hJI hx)⟩ : normalizedBlowupChart I y) ∉ Q := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, c, _, hc, heq⟩ := hy
  have hC : ∀ x ∈ J, algebraMap S (Localization.Away y) x * IsLocalization.Away.invSelf y ∈
      normalizedBlowupChart I y := fun x hx =>
    Desingularization.FunctorialResolution.BlowupChartLocalizationMaps.mem_blowupChart_of_mem I y (hJI hx)
  have hpow := pow_ideal_chart_mem J y (normalizedBlowupChart I y) Q hC (fun x hx => hcon x hx)
  obtain ⟨hs, hqs⟩ := chart_sum_mem Q (Finset.range n)
    (fun i => algebraMap S (Localization.Away y) (c (n - i)) * IsLocalization.Away.invSelf y ^ (n - i))
    (fun i hi => by
      have e : n - i = n - i - 1 + 1 := by
        have := Finset.mem_range.1 hi
        omega
      rw [e]
      exact hpow _ _ (hc _))
  have hrel := integral_relation_away y y n c heq
  rw [IsLocalization.Away.mul_invSelf] at hrel
  simp only [one_pow, mul_one] at hrel
  apply hQ
  have h1 : (1 : normalizedBlowupChart I y) = -⟨_, hs⟩ := by
    ext
    simp only [OneMemClass.coe_one, NegMemClass.coe_neg]
    exact eq_neg_of_add_eq_zero_left hrel
  rw [h1]
  exact Q.neg_mem hqs

theorem isIntegral_of_compatible_ringHom {B₁ B₂ L : Type*} [CommRing B₁] [CommRing B₂] [CommRing L] [Algebra B₁ L] [Algebra B₂ L]
    (i : B₁ →+* B₂) (hi : ∀ b, algebraMap B₂ L (i b) = algebraMap B₁ L b) {z : L} (h : IsIntegral B₁ z) :
    IsIntegral B₂ z := by
  obtain ⟨p, hp, hev⟩ := h
  refine ⟨p.map i, hp.map i, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (algebraMap B₂ L).comp i = algebraMap B₁ L := RingHom.ext hi
  rw [this]
  exact hev

theorem mem_integralClosureIdeal_self (J : Ideal S) (z : S) (hz : z ∈ J) : z ∈ integralClosureOfIdeal J := by
  simp only [integralClosureOfIdeal, Set.mem_ofPred_eq]
  refine ⟨1, fun i => if i = 1 then -z else 0, one_pos, fun i => ?_, ?_⟩
  · show (if i = 1 then -z else 0) ∈ J ^ i
    split_ifs with h
    · subst h
      rw [pow_one]
      exact J.neg_mem hz
    · exact zero_mem _
  · simp

theorem isIntegral_chart_of_mem_integralClosure (J : Ideal S) (x y : S) (hy : y ∈ integralClosureOfIdeal J) :
    IsIntegral (blowupChart J x) (algebraMap S (Localization.Away x) y * IsLocalization.Away.invSelf x) := by
  obtain ⟨n, c, _, hc, heq⟩ := hy
  let b : ℕ → blowupChart J x := fun i =>
    ⟨algebraMap S (Localization.Away x) (c (n - i)) * IsLocalization.Away.invSelf x ^ (n - i),
      pow_mem_blowupChart J x (n - i) (c (n - i)) (hc _)⟩
  refine ⟨Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (b i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
  have hrel := integral_relation_away y x n c heq
  rw [Finset.sum_range] at hrel
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]
  exact hrel

theorem normalizedBlowupChart_integralClosure_eq (J : Ideal S) (x : S) : normalizedBlowupChart (Ideal.span (integralClosureOfIdeal J)) x = normalizedBlowupChart J x := by
  have hle : blowupChart J x ≤ blowupChart (Ideal.span (integralClosureOfIdeal J)) x := by
    unfold blowupChart
    apply Algebra.adjoin_mono
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, Ideal.subset_span (mem_integralClosureIdeal_self J a ha), rfl⟩
  have hgen : ∀ a (ha : a ∈ Ideal.span (integralClosureOfIdeal J)),
      IsIntegral (blowupChart J x) (algebraMap S (Localization.Away x) a * IsLocalization.Away.invSelf x) := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem z hz => exact isIntegral_chart_of_mem_integralClosure J x z hz
    | zero => simpa using isIntegral_zero
    | add z w _ _ hz hw =>
      rw [map_add, add_mul]
      exact hz.add hw
    | smul r z _ hz =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      have hr : IsIntegral (blowupChart J x) (algebraMap S (Localization.Away x) r) :=
        isIntegral_algebraMap (R := blowupChart J x) (x := (algebraMap S (blowupChart J x) r))
      exact hr.mul hz
  have hle2 : ∀ w ∈ blowupChart (Ideal.span (integralClosureOfIdeal J)) x, IsIntegral (blowupChart J x) w := by
    intro w hw
    have hsub : blowupChart (Ideal.span (integralClosureOfIdeal J)) x ≤
        (integralClosure (blowupChart J x) (Localization.Away x)).restrictScalars S := by
      show Algebra.adjoin S _ ≤ _
      refine Algebra.adjoin_le ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
      exact hgen a ha
    have := hsub hw
    rwa [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at this
  apply le_antisymm
  · intro z hz
    unfold normalizedBlowupChart at hz ⊢
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hz ⊢
    let i : blowupChart (Ideal.span (integralClosureOfIdeal J)) x →+*
        integralClosure (blowupChart J x) (Localization.Away x) :=
      { toFun := fun b => ⟨b.1, (mem_integralClosure_iff _ _).2 (hle2 b.1 b.2)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have h1 : IsIntegral (integralClosure (blowupChart J x) (Localization.Away x)) z :=
      isIntegral_of_compatible_ringHom i (fun _ => rfl) hz
    have h2 : z ∈ integralClosure (integralClosure (blowupChart J x) (Localization.Away x)) (Localization.Away x) :=
      (mem_integralClosure_iff _ _).2 h1
    rw [integralClosure_idem, Algebra.mem_bot] at h2
    obtain ⟨w, rfl⟩ := h2
    exact (mem_integralClosure_iff _ _).1 w.2
  · intro z hz
    unfold normalizedBlowupChart at hz ⊢
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hz ⊢
    exact isIntegral_of_compatible_ringHom (Subalgebra.inclusion hle).toRingHom (fun _ => rfl) hz

end

end Desingularization.FunctorialResolution.ChainConstruction.ChartRegularity
