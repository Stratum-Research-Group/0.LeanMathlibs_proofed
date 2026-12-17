import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange

open Desingularization.LogResolution.ThickLocalUniformization


section
variable {p : ℕ} [Fact p.Prime]

theorem isFFinite_of_ringEquiv {A B : Type u} [Field A] [Field B] [CharP A p] [CharP B p] (e : A ≃+* B)
    (h : IsFFinite A p) : IsFFinite B p := by
  unfold IsFFinite at *
  have hf : frobenius B p = ((e.toRingHom.comp (frobenius A p)).comp e.symm.toRingHom) := by
    ext x; simp [frobenius_def, map_pow]
  rw [hf]
  exact ((RingHom.Finite.of_surjective _ e.surjective).comp h).comp
    (RingHom.Finite.of_surjective _ e.symm.surjective)

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem groundChangeDirection_of_close (κ₁ κ₂ : Subfield Ω) (L₂ : IntermediateField κ₂ Ω) (h2 : ∀ c : κ₂, w (c : Ω) ≤ 1)
    (ι : κ₁ →+* κ₂) (ρ : ℝ≥0) (hρ : ρ < 1) (h : ∀ a, w ((ι a : Ω) - a) ≤ ρ) : GroundChangeDirection w κ₁ κ₂ L₂ := by
  let ι' : κ₁ →+* κ₂.toSubring :=
    { toFun := fun a => ⟨(ι a : Ω), (Subfield.mem_toSubring _ _).2 (ι a).2⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  refine ⟨⊥, κ₂.toSubring, ⊥, (Ideal.Quotient.mk ⊥).comp ι', ρ, Subalgebra.fg_bot, ?_, ?_, hρ, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hx
    exact ⟨IntermediateField.algebraMap_mem L₂ c, h2 c⟩
  · ext x
    simp only [Subfield.coe_toSubring, SetLike.mem_coe, Desingularization.LogResolution.LocalMonomialization.centerLocalization, Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨x, Algebra.mem_bot.2 ⟨⟨x, hx⟩, rfl⟩, 1, one_mem _, map_one w, (div_one x).symm⟩
    · rintro ⟨g, hg, k, hk, -, rfl⟩
      obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hg
      obtain ⟨d, rfl⟩ := Algebra.mem_bot.1 hk
      exact div_mem c.2 d.2
  · intro x hx
    rw [Ideal.mem_bot.1 hx]
    simp
  · intro a y hy
    have : y = ι' a := by
      have := Ideal.Quotient.eq.1 hy
      rw [Ideal.mem_bot, sub_eq_zero] at this
      exact this
    subst this
    exact h a

theorem exists_multiplicativelyIndependentValues_of_inValuationClosure {k₁ k₂ : Subfield Ω} {K₁ : IntermediateField k₁ Ω} {K₂ : IntermediateField k₂ Ω}
    (hd : InValuationClosure w K₁ K₂) {m : ℕ} (x : Fin m → K₁) (hx : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K₁) x) :
    ∃ y : Fin m → K₂, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K₂) y := by
  have hy : ∀ i, ∃ z ∈ K₂, w ((x i : Ω) - z) < w (x i : Ω) := by
    intro i
    have h0 : (x i : Ω) ≠ 0 := by simpa using hx.1 i
    exact hd (x i) (x i).2 _ (pos_iff_ne_zero.2 (fun h => h0 ((map_eq_zero w).1 h)))
  choose z hz hzl using hy
  have hv : ∀ i, w (z i) = w (x i : Ω) := by
    intro i
    have := hzl i
    rw [← neg_sub, Valuation.map_neg] at this
    exact Valuation.map_eq_of_sub_lt w this
  refine ⟨fun i => ⟨z i, hz i⟩, ?_, ?_⟩
  · intro i h
    have h0 : (x i : Ω) ≠ 0 := by simpa using hx.1 i
    have : w (z i) = 0 := by
      have := congrArg Subtype.val h
      simp only [ZeroMemClass.coe_zero] at this
      rw [this, map_zero]
    rw [hv i] at this
    exact h0 ((map_eq_zero w).1 this)
  · intro a ha
    apply hx.2 a
    simpa [Desingularization.restrict, hv] using ha

theorem rationalRank_eq_of_inValuationClosure {k₁ k₂ : Subfield Ω} {K₁ : IntermediateField k₁ Ω} {K₂ : IntermediateField k₂ Ω}
    (h12 : InValuationClosure w K₁ K₂) (h21 : InValuationClosure w K₂ K₁) : Desingularization.rationalRank (Desingularization.restrict w K₁) = Desingularization.rationalRank (Desingularization.restrict w K₂) := by
  unfold Desingularization.rationalRank
  congr 1
  ext m
  constructor
  · rintro ⟨x, hx⟩; exact exists_multiplicativelyIndependentValues_of_inValuationClosure w h12 x hx
  · rintro ⟨x, hx⟩; exact exists_multiplicativelyIndependentValues_of_inValuationClosure w h21 x hx

theorem isRankOneFunctionFieldValuation_sup_adjoin (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω) (hl : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l)) :
    Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w (l ⊔ κ⟮T⟯)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have h1 : l.FG := IntermediateField.essFiniteType_iff.1 hl.1
    obtain ⟨s, hs⟩ := h1
    refine IntermediateField.essFiniteType_iff.2 ⟨insert T s, ?_⟩
    rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union, hs, sup_comm]
  · intro c hc
    have := hl.2.1 c hc
    simpa [Desingularization.restrict] using this
  · obtain ⟨x, hx⟩ := hl.2.2
    refine ⟨⟨x, (le_sup_left : l ≤ l ⊔ κ⟮T⟯) x.2⟩, ?_⟩
    simpa [Desingularization.restrict] using hx

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem coe_aeval_eq_sum {k : Subfield Ω} (K : IntermediateField k Ω) {m : ℕ} (W : Fin m → K)
    (P : MvPolynomial (Fin m) k) :
    ((MvPolynomial.aeval W P : K) : Ω) = ∑ d ∈ P.support, ((MvPolynomial.coeff d P : k) : Ω) * ∏ i, (W i : Ω) ^ d i := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp
  rfl

theorem valuation_mul_sub_mul_lt_one {a a' b b' : Ω} (ha : w a ≤ 1) (hb : w b' ≤ 1) (h1 : w (a - a') < 1) (h2 : w (b - b') < 1) :
    w (a * b - a' * b') < 1 := by
  have : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
  rw [this]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) ha) h2
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hb) h1

theorem valuation_pow_sub_pow_lt_one {a a' : Ω} (ha : w a ≤ 1) (ha' : w a' ≤ 1) (h : w (a - a') < 1) (n : ℕ) :
    w (a ^ n - a' ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valuation_mul_sub_mul_lt_one w (by rw [map_pow]; exact pow_le_one₀ (by positivity) ha) ha' ih h

theorem valuation_prod_pow_sub_prod_pow_lt_one {m : ℕ} (a a' : Fin m → Ω) (ha : ∀ i, w (a i) ≤ 1) (ha' : ∀ i, w (a' i) ≤ 1)
    (h : ∀ i, w (a i - a' i) < 1) (d : Fin m → ℕ) : w (∏ i, a i ^ d i - ∏ i, a' i ^ d i) < 1 := by
  classical
  have key : ∀ s : Finset (Fin m), w (∏ i ∈ s, a i ^ d i - ∏ i ∈ s, a' i ^ d i) < 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      refine valuation_mul_sub_mul_lt_one w (by rw [map_pow]; exact pow_le_one₀ (by positivity) (ha j)) ?_
        (valuation_pow_sub_pow_lt_one w (ha j) (ha' j) (h j) _) ih
      rw [map_prod]
      exact Finset.prod_le_one₀ (fun _ _ => by positivity) (fun i _ => by rw [map_pow]; exact pow_le_one₀ (by positivity) (ha' i))
  exact key Finset.univ

theorem exists_algebraicIndependentResidues_of_inValuationClosure {k₁ k₂ : Subfield Ω} {K₁ : IntermediateField k₁ Ω} {K₂ : IntermediateField k₂ Ω}
    (j : k₂ →+* k₁) (hj : ∀ c : k₂, w ((c : Ω) - j c) < 1) (h1 : ∀ c : k₁, w (c : Ω) ≤ 1)
    (hd : InValuationClosure w K₁ K₂) {m : ℕ} (W : Fin m → K₁) (hW : Desingularization.AlgebraicIndependentResidues k₁ (Desingularization.restrict w K₁) W) :
    ∃ W' : Fin m → K₂, Desingularization.AlgebraicIndependentResidues k₂ (Desingularization.restrict w K₂) W' := by
  have hW1 : ∀ i, w (W i : Ω) = 1 := by
    intro i
    have := hW (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
    simpa [Desingularization.restrict] using this
  have hy : ∀ i, ∃ z ∈ K₂, w ((W i : Ω) - z) < 1 := fun i => hd (W i) (W i).2 1 one_pos
  choose z hz hzl using hy
  have hz1 : ∀ i, w (z i) = 1 := by
    intro i
    have := hzl i
    rw [← neg_sub, Valuation.map_neg, ← hW1 i] at this
    rw [Valuation.map_eq_of_sub_lt w this, hW1 i]
  refine ⟨fun i => ⟨z i, hz i⟩, ?_⟩
  intro Q hQ
  have hP : MvPolynomial.map j Q ≠ 0 := by
    intro h
    apply hQ
    exact MvPolynomial.map_injective j j.injective (by rw [h, map_zero])
  have hv := hW _ hP
  simp only [Desingularization.restrict, Valuation.comap_apply, IntermediateField.algebraMap_apply] at hv ⊢
  rw [coe_aeval_eq_sum] at hv ⊢
  rw [MvPolynomial.support_map_of_injective _ j.injective] at hv
  simp only [MvPolynomial.coeff_map] at hv
  rw [← hv]
  apply Valuation.map_eq_of_sub_lt
  rw [hv, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w one_ne_zero (fun d _ => ?_)
  have e : ((MvPolynomial.coeff d Q : k₂) : Ω) * ∏ i, z i ^ d i - (j (MvPolynomial.coeff d Q) : Ω) * ∏ i, (W i : Ω) ^ d i
      = (((MvPolynomial.coeff d Q : k₂) : Ω) - j (MvPolynomial.coeff d Q)) * ∏ i, z i ^ d i
        + (j (MvPolynomial.coeff d Q) : Ω) * (∏ i, z i ^ d i - ∏ i, (W i : Ω) ^ d i) := by ring
  simp only [] at e ⊢
  rw [e]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul, map_prod]
    simp only [map_pow, hz1, one_pow, Finset.prod_const_one, mul_one]
    exact hj _
  · rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (h1 _)) ?_
    exact valuation_prod_pow_sub_prod_pow_lt_one w _ _ (fun i => (hz1 i).le) (fun i => (hW1 i).le)
      (fun i => by rw [← neg_sub, Valuation.map_neg]; exact hzl i) _

theorem residueTrdeg_set_subset_of_inValuationClosure {k₁ k₂ : Subfield Ω} {K₁ : IntermediateField k₁ Ω} {K₂ : IntermediateField k₂ Ω}
    (j : k₂ →+* k₁) (hj : ∀ c : k₂, w ((c : Ω) - j c) < 1) (h1 : ∀ c : k₁, w (c : Ω) ≤ 1)
    (hd : InValuationClosure w K₁ K₂) :
    {m | ∃ W : Fin m → K₁, Desingularization.AlgebraicIndependentResidues k₁ (Desingularization.restrict w K₁) W} ⊆ {m | ∃ W : Fin m → K₂, Desingularization.AlgebraicIndependentResidues k₂ (Desingularization.restrict w K₂) W} := by
  rintro m ⟨W, hW⟩
  exact exists_algebraicIndependentResidues_of_inValuationClosure w j hj h1 hd W hW

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def topologicalClosure (S : Subfield Ω) : Subfield Ω where
  carrier := {x | ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ S, w (x - y) < ε}
  zero_mem' := fun ε hε => ⟨0, S.zero_mem, by simpa using hε⟩
  one_mem' := fun ε hε => ⟨1, S.one_mem, by simpa using hε⟩
  add_mem' := by
    intro x x' hx hx' ε hε
    obtain ⟨y, hy, h1⟩ := hx ε hε
    obtain ⟨y', hy', h2⟩ := hx' ε hε
    refine ⟨y + y', S.add_mem hy hy', ?_⟩
    have : x + x' - (y + y') = (x - y) + (x' - y') := by ring
    rw [this]
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt h1 h2)
  neg_mem' := by
    intro x hx ε hε
    obtain ⟨y, hy, h1⟩ := hx ε hε
    refine ⟨-y, S.neg_mem hy, ?_⟩
    have : -x - -y = -(x - y) := by ring
    rw [this, Valuation.map_neg]
    exact h1
  mul_mem' := by
    intro x x' hx hx' ε hε
    set A : ℝ≥0 := w x + w x' + 1 with hA
    have hA0 : 0 < A := by positivity
    set δ : ℝ≥0 := min 1 (ε / A) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (div_pos hε hA0)
    obtain ⟨y, hy, h1⟩ := hx δ hδ0
    obtain ⟨y', hy', h2⟩ := hx' δ hδ0
    refine ⟨y * y', S.mul_mem hy hy', ?_⟩
    have e : x * x' - y * y' = x * (x' - y') + y' * (x - y) := by ring
    rw [e]
    have hAδ : A * δ ≤ ε := by
      calc A * δ ≤ A * (ε / A) := by gcongr; exact min_le_right _ _
        _ = ε := mul_div_cancel₀ ε hA0.ne'
    have hy'A : w y' ≤ A := by
      have : y' = x' - (x' - y') := by ring
      rw [this]
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · rw [hA]; exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
      · rw [hA]; exact le_trans (le_trans h2.le (min_le_left _ _)) (le_add_of_nonneg_left (by positivity))
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      calc w x * w (x' - y') ≤ A * w (x' - y') := by
            gcongr; rw [hA]; exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
        _ < A * δ := mul_lt_mul_of_pos_left h2 hA0
        _ ≤ ε := hAδ
    · rw [map_mul]
      calc w y' * w (x - y) ≤ A * w (x - y) := by gcongr
        _ < A * δ := mul_lt_mul_of_pos_left h1 hA0
        _ ≤ ε := hAδ
  inv_mem' := by
    intro x hx ε hε
    by_cases h0 : x = 0
    · exact ⟨0, S.zero_mem, by simpa [h0] using hε⟩
    have ha : 0 < w x := pos_iff_ne_zero.2 (fun h => h0 ((map_eq_zero w).1 h))
    set δ : ℝ≥0 := min (w x) (ε * w x * w x)
    have hδ0 : 0 < δ := lt_min ha (by positivity)
    obtain ⟨y, hy, h1⟩ := hx δ hδ0
    have hyx : w y = w x := by
      apply Valuation.map_eq_of_sub_lt
      rw [← neg_sub, Valuation.map_neg]
      exact lt_of_lt_of_le h1 (min_le_left _ _)
    have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at hyx; exact ha.ne' hyx.symm
    refine ⟨y⁻¹, S.inv_mem hy, ?_⟩
    have e : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by field_simp
    rw [e, map_div₀, map_mul, hyx, ← neg_sub, Valuation.map_neg]
    rw [div_lt_iff₀ (by positivity)]
    calc w (x - y) < δ := h1
      _ ≤ ε * w x * w x := min_le_right _ _
      _ = ε * (w x * w x) := by ring

theorem le_topologicalClosure (S : Subfield Ω) : S ≤ topologicalClosure w S := fun x hx ε hε => ⟨x, hx, by simpa using hε⟩

theorem mem_topologicalClosure_of_forall_lt (S : Subfield Ω) (x : Ω) (hx : ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ topologicalClosure w S, w (x - y) < ε) :
    x ∈ topologicalClosure w S := by
  intro ε hε
  obtain ⟨y, hy, h1⟩ := hx ε hε
  obtain ⟨z, hz, h2⟩ := hy ε hε
  refine ⟨z, hz, ?_⟩
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt h1 h2)

end

section
variable (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

def frobeniusImage (K : Subfield Ω) : Subfield Ω := K.map (frobenius Ω p)

theorem mem_frobeniusImage {K : Subfield Ω} {x : Ω} : x ∈ frobeniusImage p K ↔ ∃ a ∈ K, a ^ p = x := by
  simp [frobeniusImage, Subfield.mem_map, frobenius_def]

end

section
variable (p : ℕ) [Fact p.Prime]
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

theorem pMonomial_mul_pow {K : Type u} [CommRing K] {ι : Type} [Fintype ι] [DecidableEq ι] (t c : ι → K)
    (I : ι → Fin p) : pMonomial p (fun i => t i * c i ^ p) I = pMonomial p t I * (∏ i, c i ^ (I i : ℕ)) ^ p := by
  unfold pMonomial
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm p]

theorem isPBasis_mul_pow {K : Type u} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (t c : ι → K)
    (hc : ∀ i, c i ≠ 0) (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => t i * c i ^ p) := by
  intro f
  have hD : ∀ I : ι → Fin p, (∏ i, c i ^ (I i : ℕ)) ≠ 0 :=
    fun I => Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (hc i))
  obtain ⟨a, ha, hu⟩ := ht f
  refine ⟨fun I => a I / ∏ i, c i ^ (I i : ℕ), ?_, ?_⟩
  · simp only []
    rw [ha]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [show (∏ x, (t x * c x ^ p) ^ (I x : ℕ)) = (∏ i, t i ^ (I i : ℕ)) * (∏ i, c i ^ (I i : ℕ)) ^ p
      from pMonomial_mul_pow p t c I, div_pow]
    have := pow_ne_zero p (hD I)
    field_simp
  · intro b hb
    have h2 : (fun I => b I * ∏ i, c i ^ (I i : ℕ)) = a := by
      apply hu
      rw [hb]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      rw [show (∏ x, (t x * c x ^ p) ^ (I x : ℕ)) = (∏ i, t i ^ (I i : ℕ)) * (∏ i, c i ^ (I i : ℕ)) ^ p
        from pMonomial_mul_pow p t c I, mul_pow]
      ring
    funext I
    rw [← h2]
    simp only []
    field_simp [hD I]

theorem isPBasis_map {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) {ι : Type} [Fintype ι]
    [DecidableEq ι] (t : ι → A) (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => e (t i)) := by
  intro f
  obtain ⟨a, ha, hu⟩ := ht (e.symm f)
  refine ⟨fun I => e (a I), ?_, ?_⟩
  · simp only []
    rw [← e.apply_symm_apply f, ha, map_sum]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    simp [map_prod]
  · intro b hb
    have : (fun I => e.symm (b I)) = a := by
      apply hu
      rw [hb, map_sum]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      simp [map_prod]
    funext I
    rw [← this]
    simp

end

section
variable {Ω : Type u} [Field Ω]

theorem card_le_of_linearIndependent_of_mem_span {E : Subfield Ω} {ι κ : Type} [Fintype ι] [Fintype κ] (b : ι → Ω) (c : κ → Ω)
    (hb : LinearIndependent E b) (h : ∀ i, b i ∈ Submodule.span E (Set.range c)) :
    Fintype.card ι ≤ Fintype.card κ := by
  have hle : Submodule.span E (Set.range b) ≤ Submodule.span E (Set.range c) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 h)
  have : FiniteDimensional E (Submodule.span E (Set.range c)) := FiniteDimensional.span_of_finite E (Set.finite_range c)
  rw [← finrank_span_eq_card hb]
  exact le_trans (Submodule.finrank_mono hle) (finrank_range_le_card c)

end

section
variable (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
variable {k : Subfield Ω} (K : IntermediateField k Ω) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_sum_pMonomial_mul_pow_of_isPBasis (t : ι → K) (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (f : Ω) (hf : f ∈ K) :
    ∃ a : (ι → Fin p) → Ω, (∀ I, a I ∈ K) ∧ f = ∑ I, pMonomial p (fun i => (t i : Ω)) I * a I ^ p := by
  obtain ⟨a, ha, -⟩ := ht ⟨f, hf⟩
  refine ⟨fun I => (a I : Ω), fun I => (a I).2, ?_⟩
  have := congrArg Subtype.val ha
  simpa [pMonomial] using this

theorem eq_of_sum_pMonomial_mul_pow_eq (t : ι → K) (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (a b : (ι → Fin p) → Ω) (ha : ∀ I, a I ∈ K)
    (hb : ∀ I, b I ∈ K)
    (h : ∑ I, pMonomial p (fun i => (t i : Ω)) I * a I ^ p = ∑ I, pMonomial p (fun i => (t i : Ω)) I * b I ^ p) :
    a = b := by
  set f : K := ∑ I, (∏ i, t i ^ (I i : ℕ)) * (⟨a I, ha I⟩ : K) ^ p
  obtain ⟨c, -, hu⟩ := ht f
  have h1 := hu (fun I => ⟨a I, ha I⟩) rfl
  have h2 := hu (fun I => ⟨b I, hb I⟩) (by
    apply Subtype.ext
    simp only [f]
    push_cast
    simpa [pMonomial] using h)
  funext I
  have := congrFun (h1.trans h2.symm) I
  exact congrArg Subtype.val this

theorem linearIndependent_pMonomial_frobeniusImage (t : ι → K) (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) :
    LinearIndependent (frobeniusImage p K.toSubfield) (fun I => pMonomial p (fun i => (t i : Ω)) I) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg I
  have hm : ∀ J, ∃ a ∈ K.toSubfield, a ^ p = (g J : Ω) := fun J => (mem_frobeniusImage p).1 (g J).2
  choose a ha hap using hm
  have hz := eq_of_sum_pMonomial_mul_pow_eq p K t ht a (fun _ => 0) (fun J => ha J) (fun _ => K.zero_mem) (by
    have := congrArg (fun x : Ω => x) hg
    simp only [Subfield.smul_def, smul_eq_mul] at hg
    simp only [zero_pow (NeZero.ne p), mul_zero, Finset.sum_const_zero]
    rw [← hg]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [hap J, mul_comm])
  apply Subtype.ext
  rw [← hap I, congrFun hz I]
  simp [zero_pow (NeZero.ne p)]

theorem mem_span_pMonomial (t : ι → K) (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (E : Subfield Ω) (hE : ∀ a ∈ K, a ^ p ∈ E) (f : Ω)
    (hf : f ∈ K) : f ∈ Submodule.span E (Set.range (fun I => pMonomial p (fun i => (t i : Ω)) I)) := by
  obtain ⟨a, ha, rfl⟩ := exists_sum_pMonomial_mul_pow_of_isPBasis p K t ht f hf
  refine Submodule.sum_mem _ (fun I _ => ?_)
  have : pMonomial p (fun i => (t i : Ω)) I * a I ^ p = (⟨a I ^ p, hE _ (ha I)⟩ : E) • pMonomial p (fun i => (t i : Ω)) I := by
    rw [Subfield.smul_def, smul_eq_mul, mul_comm]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)

end

section
variable (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem exists_pos_mul_pow_le_valuation_sum_of_isThick {K : Type u} [Field K] {v : Valuation K ℝ≥0} (h : IsThick p v) {ι : Type} [Fintype ι]
    (b : ι → K) (hb : ∀ a : ι → K, ∑ i, b i * a i ^ p = 0 → ∀ i, a i = 0) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (a : ι → K) (i : ι), c * v (a i) ^ p ≤ v (∑ j, b j * a j ^ p) := by
  set e := Fintype.equivFin ι
  obtain ⟨c, hc, hcb⟩ := h _ (fun j => b (e.symm j)) (by
    intro a' ha' j
    have := hb (fun i => a' (e i)) (by rw [← ha']; exact (e.sum_comp (fun j => b (e.symm j) * a' j ^ p)).symm ▸ by simp)
    simpa using this (e.symm j))
  refine ⟨c, hc, fun a i => ?_⟩
  have := hcb (fun j => a (e.symm j)) (e i)
  simp only [Equiv.symm_apply_apply] at this
  convert this using 2
  exact (e.symm.sum_comp (fun i => b i * a i ^ p)).symm

theorem linearIndependent_of_isThick {k : Subfield Ω} (K : IntermediateField k Ω) (hT : IsThick p (Desingularization.restrict w K)) {ι : Type}
    [Fintype ι] (b : ι → K) (hb : ∀ a : ι → K, ∑ i, b i * a i ^ p = 0 → ∀ i, a i = 0) (E : Subfield Ω)
    (hE : E ≤ topologicalClosure w (frobeniusImage p K.toSubfield)) : LinearIndependent E (fun i => (b i : Ω)) := by
  obtain ⟨c, hc, hcb⟩ := exists_pos_mul_pow_le_valuation_sum_of_isThick p hT b hb
  rw [Fintype.linearIndependent_iff]
  intro g hg i₀
  by_contra hne
  have hne' : (g i₀ : Ω) ≠ 0 := fun h => hne (Subtype.ext h)
  set δ := w (g i₀ : Ω) with hδ
  have hδ0 : 0 < δ := pos_iff_ne_zero.2 (fun h => hne' ((map_eq_zero w).1 h))
  set B : ℝ≥0 := ∑ i, w (b i : Ω) + 1 with hB
  have hB0 : 0 < B := by positivity
  have hbB : ∀ i, w (b i : Ω) ≤ B := fun i => by
    have := Finset.single_le_sum (f := fun j => w (b j : Ω)) (fun j _ => by positivity) (Finset.mem_univ i)
    exact le_trans this le_self_add
  set ε : ℝ≥0 := min (δ / 2) (c * δ / (2 * B)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hap : ∀ i, ∃ a ∈ K, w ((g i : Ω) - a ^ p) < ε := by
    intro i
    obtain ⟨y, hy, h1⟩ := hE (g i).2 ε hε0
    obtain ⟨a, ha, rfl⟩ := (mem_frobeniusImage p).1 hy
    exact ⟨a, ha, h1⟩
  choose a ha h1 using hap
  have hsum : w (∑ i, (b i : Ω) * a i ^ p) < B * ε := by
    have e : ∑ i, (b i : Ω) * a i ^ p = ∑ i, (b i : Ω) * (a i ^ p - g i) := by
      have hg' : ∑ i, (b i : Ω) * (g i : Ω) = 0 := by
        simp only [Subfield.smul_def, smul_eq_mul] at hg
        rw [← hg]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      simp only [mul_sub, Finset.sum_sub_distrib, hg', sub_zero]
    rw [e]
    refine Valuation.map_sum_lt w (by positivity) (fun i _ => ?_)
    rw [map_mul, ← neg_sub, Valuation.map_neg]
    calc w (b i : Ω) * w ((g i : Ω) - a i ^ p) ≤ B * w ((g i : Ω) - a i ^ p) := by gcongr; exact hbB i
      _ < B * ε := mul_lt_mul_of_pos_left (h1 i) hB0
  have hai : w (a i₀ ^ p) = δ := by
    apply Valuation.map_eq_of_sub_lt
    rw [← neg_sub, Valuation.map_neg]
    exact lt_of_lt_of_le (h1 i₀) (le_trans (min_le_left _ _) (by rw [hδ]; exact half_le_self (by positivity)))
  have key := hcb (fun i => ⟨a i, ha i⟩) i₀
  simp only [Desingularization.restrict, Valuation.comap_apply, IntermediateField.algebraMap_apply] at key
  push_cast at key
  rw [← map_pow, hai] at key
  have : B * ε ≤ c * δ / 2 := by
    calc B * ε ≤ B * (c * δ / (2 * B)) := by gcongr; exact min_le_right _ _
      _ = c * δ / 2 := by field_simp
  have : c * δ < c * δ / 2 := lt_of_le_of_lt key (lt_of_lt_of_le hsum this)
  have : 0 < c * δ := by positivity
  linarith [half_lt_self this]

end

section
variable {Ω : Type u} [Field Ω]

theorem trdeg_restrictScalars (κ : Subfield Ω) (l : IntermediateField κ Ω) (A : IntermediateField l Ω) :
    Algebra.trdeg κ (A.restrictScalars κ) = Algebra.trdeg κ A := by
  let e : (A.restrictScalars κ) ≃ₐ[κ] A :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact e.trdeg_eq

theorem trdeg_sup_adjoin_simple (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω) :
    Algebra.trdeg κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) =
      Algebra.trdeg κ l + Algebra.trdeg l (IntermediateField.adjoin l {T}) := by
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup, trdeg_restrictScalars]
  have : FaithfulSMul κ l := (faithfulSMul_iff_algebraMap_injective κ l).2 (algebraMap κ l).injective
  have : FaithfulSMul l (IntermediateField.adjoin l {T}) :=
    (faithfulSMul_iff_algebraMap_injective l _).2 (algebraMap l (IntermediateField.adjoin l {T})).injective
  exact (trdeg_add_eq κ l (A := IntermediateField.adjoin l {T})).symm

theorem trdeg_adjoin_simple_le_one (l : Type u) [Field l] [Algebra l Ω] (T : Ω) :
    Algebra.trdeg l (IntermediateField.adjoin l {T}) ≤ 1 := by
  set A := IntermediateField.adjoin l {T}
  let T' : A := ⟨T, IntermediateField.mem_adjoin_simple_self l T⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin l ({T'} : Set A)) A := by
    constructor
    intro x
    have hx : x.1 ∈ IntermediateField.adjoin l {T} := x.2
    rw [IntermediateField.mem_adjoin_simple_iff] at hx
    obtain ⟨r, s, hrs⟩ := hx
    have hR : Polynomial.aeval T' r ∈ Algebra.adjoin l ({T'} : Set A) := Polynomial.aeval_mem_adjoin_singleton l T'
    have hS : Polynomial.aeval T' s ∈ Algebra.adjoin l ({T'} : Set A) := Polynomial.aeval_mem_adjoin_singleton l T'
    have cR : ((Polynomial.aeval T' r : A) : Ω) = Polynomial.aeval T r := by
      rw [← IntermediateField.coe_val, ← Polynomial.aeval_algHom_apply]; rfl
    have cS : ((Polynomial.aeval T' s : A) : Ω) = Polynomial.aeval T s := by
      rw [← IntermediateField.coe_val, ← Polynomial.aeval_algHom_apply]; rfl
    by_cases h0 : Polynomial.aeval T s = 0
    · have : x = 0 := by apply Subtype.ext; rw [hrs, h0, div_zero]; rfl
      rw [this]; exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨_, hS⟩ * Polynomial.X - Polynomial.C ⟨_, hR⟩, ?_, ?_⟩
      · intro hq
        have := congrArg (fun q => Polynomial.coeff q 1) hq
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
        simp at this
        apply h0
        rw [← cS]
        have := congrArg Subtype.val this
        simpa using this
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        apply Subtype.ext
        show ((Polynomial.aeval T' s : A) : Ω) * (x : Ω) - ((Polynomial.aeval T' r : A) : Ω) = 0
        rw [cS, cR, hrs]
        field_simp
        simp
  have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk l ({T'} : Set A)
  simpa using h

theorem trdeg_adjoin_simple_eq_zero_of_isAlgebraic (l : Type u) [Field l] [Algebra l Ω] (T : Ω) (h : IsAlgebraic l T) :
    Algebra.trdeg l (IntermediateField.adjoin l {T}) = 0 := by
  have := IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  exact trdeg_eq_zero

end

def FiniteSpanNormEquivClosed : Prop :=
  ∀ (Ω : Type u) [Field Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (E : Subfield Ω), (∀ x : Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ E, w (x - y) < ε) → x ∈ E) →
      (∃ x ∈ E, w x ≠ 0 ∧ w x ≠ 1) →
      ∀ {ι : Type} [Fintype ι] (b : ι → Ω),
        (LinearIndependent E b →
          ∃ c : ℝ≥0, 0 < c ∧ ∀ (a : ι → E) (i : ι), c * w (a i : Ω) ≤ w (∑ j, (a j : Ω) * b j)) ∧
        (∀ x : Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ Submodule.span E (Set.range b), w (x - y) < ε) →
          x ∈ Submodule.span E (Set.range b))

section
variable {Ω : Type u} [Field Ω]

theorem linearIndependent_of_card_le {E : Subfield Ω} {ι κ : Type} [Fintype ι] [Fintype κ] (b : ι → Ω) (c : κ → Ω)
    (hb : LinearIndependent E b) (h : ∀ i, b i ∈ Submodule.span E (Set.range c))
    (hcard : Fintype.card κ ≤ Fintype.card ι) : LinearIndependent E c := by
  have hle : Submodule.span E (Set.range b) ≤ Submodule.span E (Set.range c) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 h)
  have : FiniteDimensional E (Submodule.span E (Set.range c)) := FiniteDimensional.span_of_finite E (Set.finite_range c)
  rw [linearIndependent_iff_card_eq_finrank_span]
  apply le_antisymm
  · calc Fintype.card κ ≤ Fintype.card ι := hcard
      _ = Module.finrank E (Submodule.span E (Set.range b)) := (finrank_span_eq_card hb).symm
      _ ≤ _ := Submodule.finrank_mono hle
  · exact finrank_range_le_card c

theorem mem_span_of_card_le {E : Subfield Ω} {ι κ : Type} [Fintype ι] [Fintype κ] (b : ι → Ω) (c : κ → Ω)
    (hb : LinearIndependent E b) (h : ∀ i, b i ∈ Submodule.span E (Set.range c))
    (hcard : Fintype.card κ ≤ Fintype.card ι) (x : Ω) (hx : x ∈ Submodule.span E (Set.range c)) :
    x ∈ Submodule.span E (Set.range b) := by
  have hle : Submodule.span E (Set.range b) ≤ Submodule.span E (Set.range c) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 h)
  have : FiniteDimensional E (Submodule.span E (Set.range c)) := FiniteDimensional.span_of_finite E (Set.finite_range c)
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    apply le_antisymm (Submodule.finrank_mono hle)
    calc Module.finrank E (Submodule.span E (Set.range c)) ≤ Fintype.card κ := finrank_range_le_card c
      _ ≤ Fintype.card ι := hcard
      _ = _ := (finrank_span_eq_card hb).symm)
  rw [heq]; exact hx

theorem linearIndependent_of_le {E F : Subfield Ω} (hEF : E ≤ F) {ι : Type} [Fintype ι] (b : ι → Ω)
    (hb : LinearIndependent F b) : LinearIndependent E b := by
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro g hg i
  have := hb (fun j => ⟨g j, hEF (g j).2⟩) (by
    simp only [Subfield.smul_def, smul_eq_mul] at hg ⊢
    exact hg) i
  apply Subtype.ext
  have := congrArg Subtype.val this
  simpa using this

end

section
variable (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

theorem isThick_of_isPBasis {k : Subfield Ω} (K : IntermediateField k Ω) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → K) (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (E : Subfield Ω) (hE : ∀ a ∈ K, a ^ p ∈ E) (c₀ : ℝ≥0) (hc₀ : 0 < c₀)
    (hlow : ∀ (x : (ι → Fin p) → E) (I : ι → Fin p),
      c₀ * w (x I : Ω) ≤ w (∑ J, (x J : Ω) * pMonomial p (fun i => (t i : Ω)) J)) :
    IsThick p (Desingularization.restrict w K) := by
  classical
  intro m b hb
  have hco : ∀ j, ∃ co : (ι → Fin p) → K, b j = ∑ I, (∏ i, t i ^ (I i : ℕ)) * co I ^ p :=
    fun j => (ht (b j)).exists
  choose co hco using hco
  let M : Matrix (ι → Fin p) (Fin m) K := Matrix.of fun I j => co j I
  let φ := M.mulVecLin
  have hφ : ∀ a I, φ a I = ∑ j, co j I * a j := fun a I => rfl
  have hid : ∀ a : Fin m → K, ∑ j, b j * a j ^ p = ∑ I, (∏ i, t i ^ (I i : ℕ)) * (φ a I) ^ p := by
    intro a
    simp_rw [hφ, sum_pow_char, mul_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hco j, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun I _ => by ring)
  have hinj : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    have := hb a (by rw [hid, ha]; simp [zero_pow (NeZero.ne p)])
    funext j; exact this j
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective φ hinj
  let Mi : Fin m → (ι → Fin p) → K := fun i I => ψ (fun J => if I = J then 1 else 0) i
  have hrec : ∀ a i, a i = ∑ I, φ a I * Mi i I := by
    intro a i
    have h1 : ψ (φ a) = a := by rw [← LinearMap.comp_apply, hψ, LinearMap.id_apply]
    conv_lhs => rw [← h1]
    rw [LinearMap.pi_apply_eq_sum_univ ψ (φ a)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Mi]
  set C : ℝ≥0 := 1 + ∑ i, ∑ I, w (Mi i I : Ω) with hCdef
  have hC : ∀ i I, w (Mi i I : Ω) ≤ C := by
    intro i I
    have h1 := Finset.single_le_sum (f := fun I => w (Mi i I : Ω)) (fun _ _ => by positivity) (Finset.mem_univ I)
    have h2 := Finset.single_le_sum (f := fun i => ∑ I, w (Mi i I : Ω)) (fun _ _ => by positivity) (Finset.mem_univ i)
    exact le_trans h1 (le_trans h2 le_add_self)
  have hC0 : 0 < C := by positivity
  refine ⟨c₀ / C ^ p, by positivity, fun a i => ?_⟩
  set g := ∑ j, b j * a j ^ p with hgdef
  have hg : ((g : K) : Ω) = ∑ I, ((φ a I : K) : Ω) ^ p * pMonomial p (fun i => (t i : Ω)) I := by
    rw [hgdef, hid]
    push_cast
    refine Finset.sum_congr rfl (fun I _ => ?_)
    simp [pMonomial, mul_comm]
  have hlowI : ∀ I, w ((φ a I : Ω)) ^ p ≤ w (g : Ω) / c₀ := by
    intro I
    have := hlow (fun J => ⟨((φ a J : K) : Ω) ^ p, hE _ (φ a J).2⟩) I
    rw [← hg] at this
    rw [le_div_iff₀ hc₀, mul_comm, ← map_pow]
    exact this
  have hai : w ((a i : Ω)) ^ p ≤ w (g : Ω) / c₀ * C ^ p := by
    rw [← map_pow, hrec a i]
    push_cast
    rw [sum_pow_char]
    apply Valuation.map_sum_le
    intro I _
    rw [mul_pow, map_mul, map_pow, map_pow]
    exact mul_le_mul' (hlowI I) (pow_le_pow_left₀ (by positivity) (hC i I) p)
  show c₀ / C ^ p * (Desingularization.restrict w K (a i)) ^ p ≤ Desingularization.restrict w K g
  simp only [Desingularization.restrict, Valuation.comap_apply, IntermediateField.algebraMap_apply]
  calc c₀ / C ^ p * w (a i : Ω) ^ p ≤ c₀ / C ^ p * (w (g : Ω) / c₀ * C ^ p) := by gcongr
    _ = w (g : Ω) := by field_simp

end

section
variable (p : ℕ) [Fact p.Prime]
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

theorem eq_zero_of_sum_pMonomial_mul_pow_eq_zero {K : Type u} [CommRing K] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K)
    (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (a : (ι → Fin p) → K) (ha : ∑ I, pMonomial p t I * a I ^ p = 0) : ∀ I, a I = 0 := by
  obtain ⟨c, -, hu⟩ := ht 0
  have h1 := hu a ha.symm
  have h2 := hu (fun _ => 0) (by simp [zero_pow (NeZero.ne p)])
  intro I
  rw [congrFun (h1.trans h2.symm) I]

theorem valuation_le_one_of_isRankOneFunctionFieldValuation {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {k : Subfield Ω} {K : IntermediateField k Ω}
    (h : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w K)) (c : k) : w (c : Ω) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · have := h.2.1 c hc
    simp only [Desingularization.restrict, Valuation.comap_apply, IntermediateField.algebraMap_apply] at this
    exact le_of_eq this

variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem isPBasis_of_exists_unique_repr {k : Subfield Ω} (K : IntermediateField k Ω) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → Ω)
    (htK : ∀ i, t i ∈ K)
    (hsp : ∀ f ∈ K, ∃ a : (ι → Fin p) → Ω, (∀ I, a I ∈ K) ∧ f = ∑ I, pMonomial p t I * a I ^ p)
    (hun : ∀ a b : (ι → Fin p) → Ω, (∀ I, a I ∈ K) → (∀ I, b I ∈ K) →
      ∑ I, pMonomial p t I * a I ^ p = ∑ I, pMonomial p t I * b I ^ p → a = b) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => (⟨t i, htK i⟩ : K)) := by
  intro f
  obtain ⟨a, ha, hf⟩ := hsp f f.2
  refine ⟨fun I => ⟨a I, ha I⟩, ?_, ?_⟩
  · apply Subtype.ext
    push_cast
    simpa [pMonomial] using hf
  · intro b hb
    have := hun (fun I => b I) a (fun I => (b I).2) ha (by
      rw [← hf]
      have := congrArg Subtype.val hb
      push_cast at this
      simpa [pMonomial] using this.symm)
    funext I
    exact Subtype.ext (congrFun this I)

noncomputable def toUnitBall {ι : Type} (t : ι → Ω) (i : ι) : Ω := t i * (if 1 < w (t i) then (t i)⁻¹ else 1) ^ p

theorem valuation_toUnitBall_le_one {ι : Type} (t : ι → Ω) (i : ι) : w (toUnitBall p w t i) ≤ 1 := by
  unfold toUnitBall
  split_ifs with h
  · have h0 : w (t i) ≠ 0 := by intro h'; rw [h'] at h; exact not_lt.2 (zero_le_one) h
    rw [map_mul, map_pow, map_inv₀]
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Nat.Prime.pos Fact.out)).symm⟩
    rw [hq, pow_succ, ← mul_assoc, mul_comm (w (t i)), mul_assoc, mul_inv_cancel₀ h0, mul_one]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h.le)
  · simpa using not_lt.1 h

theorem isPBasis_toUnitBall {k : Subfield Ω} (K : IntermediateField k Ω) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → Ω) (htK : ∀ i, t i ∈ K) (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => (⟨t i, htK i⟩ : K))) :
    ∃ h : ∀ i, toUnitBall p w t i ∈ K, Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => (⟨toUnitBall p w t i, h i⟩ : K)) := by
  have hcK : ∀ i, (if 1 < w (t i) then (t i)⁻¹ else 1) ∈ K := by
    intro i; split_ifs
    · exact inv_mem (htK i)
    · exact one_mem _
  have hc : ∀ i, (⟨_, hcK i⟩ : K) ≠ 0 := by
    intro i h
    have h' := congrArg Subtype.val h
    simp only [ZeroMemClass.coe_zero] at h'
    split_ifs at h' with h1
    · have : t i ≠ 0 := by intro h0; rw [h0, map_zero] at h1; exact not_lt.2 zero_le_one h1
      exact this (inv_eq_zero.1 h')
    · exact one_ne_zero h'
  have := isPBasis_mul_pow p (fun i => (⟨t i, htK i⟩ : K)) (fun i => ⟨_, hcK i⟩) hc ht
  refine ⟨fun i => mul_mem (htK i) (pow_mem (hcK i) p), ?_⟩
  convert this using 2 with i
  apply Subtype.ext
  simp [toUnitBall]

theorem residueTrdeg_eq_of_inValuationClosure {k₁ k₂ : Subfield Ω} {K₁ : IntermediateField k₁ Ω} {K₂ : IntermediateField k₂ Ω}
    (ι : k₁ ≃+* k₂) (ρ : ℝ≥0) (hρ : ρ < 1) (hι : ∀ a : k₁, w ((ι a : Ω) - a) ≤ ρ)
    (h1 : ∀ c : k₁, w (c : Ω) ≤ 1) (h2 : ∀ c : k₂, w (c : Ω) ≤ 1)
    (hd12 : InValuationClosure w K₁ K₂) (hd21 : InValuationClosure w K₂ K₁) :
    Desingularization.residueTrdeg k₁ (Desingularization.restrict w K₁) = Desingularization.residueTrdeg k₂ (Desingularization.restrict w K₂) := by
  unfold Desingularization.residueTrdeg
  congr 1
  apply Set.Subset.antisymm
  · refine residueTrdeg_set_subset_of_inValuationClosure w ι.symm.toRingHom (fun c => ?_) h1 hd12
    have := hι (ι.symm c)
    simp only [RingEquiv.apply_symm_apply] at this
    exact lt_of_le_of_lt this hρ
  · refine residueTrdeg_set_subset_of_inValuationClosure w ι.toRingHom (fun c => ?_) h2 hd21
    have := hι c
    rw [← neg_sub, Valuation.map_neg]
    exact lt_of_le_of_lt this hρ

end

section
variable (p : ℕ) [Fact p.Prime]
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

theorem terminalDatumYieldsRefinedSetting_of_pDegree (hP : PDegreeAddTrdeg.{u} p) (hF : HasUniquePDegreeOfFrobeniusFinite.{u} p) (hN : FiniteSpanNormEquivClosed.{u}) :
    TerminalDatumYieldsRefinedSetting.{u} p := by
  classical
  intro Ω _ _ _ w hc κ L κ'' l T hκ hL hT hD
  obtain ⟨⟨ι, ρ, hρ, hι⟩, hl, -, htr, hrr, hrt, hcl1, hcl2, N, t, htL, htp⟩ := hD
  have hκ'' : IsFFinite κ'' p := isFFinite_of_ringEquiv ι hκ
  have hκ1 : ∀ c : κ, w (c : Ω) ≤ 1 := valuation_le_one_of_isRankOneFunctionFieldValuation w hL
  have hκ''1 : ∀ c : κ'', w (c : Ω) ≤ 1 := valuation_le_one_of_isRankOneFunctionFieldValuation w hl
  have hlV : Desingularization.IsRankOneFunctionFieldValuation κ'' (Desingularization.restrict w (l ⊔ κ''⟮T⟯)) := isRankOneFunctionFieldValuation_sup_adjoin w κ'' l T hl
  obtain ⟨⟨e, s₀, hs₀⟩, -⟩ := hF κ hκ
  have : Algebra.EssFiniteType κ L := hL.1
  have : Algebra.EssFiniteType κ'' l := hl.1
  have : Algebra.EssFiniteType κ'' (l ⊔ κ''⟮T⟯ : IntermediateField κ'' Ω) := hlV.1
  obtain ⟨n0, hn0⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 κ L)
  obtain ⟨d', hd'⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 κ'' (l ⊔ κ''⟮T⟯ : IntermediateField κ'' Ω))
  obtain ⟨d0, hd0⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 κ'' l)
  obtain ⟨s, hs⟩ := hP κ L e n0 ⟨s₀, hs₀⟩ hn0
  obtain ⟨t', ht'⟩ := hP κ'' (l ⊔ κ''⟮T⟯ : IntermediateField κ'' Ω) e d'
    ⟨fun i => ι (s₀ i), isPBasis_map p ι s₀ hs₀⟩ hd'
  set E : Subfield Ω := topologicalClosure w (frobeniusImage p L.toSubfield) with hEdef
  have hEcl : ∀ x : Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ E, w (x - y) < ε) → x ∈ E := mem_topologicalClosure_of_forall_lt w _
  have hEL : ∀ a ∈ L, a ^ p ∈ E := fun a ha => le_topologicalClosure w _ ((mem_frobeniusImage p).2 ⟨a, ha, rfl⟩)
  have hEnt : ∃ x ∈ E, w x ≠ 0 ∧ w x ≠ 1 := by
    obtain ⟨x, hx0, hx1⟩ := hL.2.2
    refine ⟨(x : Ω) ^ p, hEL _ x.2, ?_, ?_⟩
    · rw [map_pow]; exact pow_ne_zero _ hx0
    · rw [map_pow, Ne, pow_eq_one_iff_of_nonneg (by positivity) (NeZero.ne p)]; exact hx1
  have hEl' : ∀ a ∈ (l ⊔ κ''⟮T⟯ : IntermediateField κ'' Ω), a ^ p ∈ E := by
    intro a ha ε hε
    obtain ⟨g, hg, h1⟩ := hcl1 a ha (min ε 1) (lt_min hε one_pos)
    refine ⟨g ^ p, (mem_frobeniusImage p).2 ⟨g, hg, rfl⟩, ?_⟩
    rw [← sub_pow_char, map_pow]
    exact lt_of_le_of_lt (pow_le_of_le_one (by positivity) (le_trans h1.le (min_le_right _ _)) (NeZero.ne p))
      (lt_of_lt_of_le h1 (min_le_left _ _))
  set sm : (Fin (e + n0) → Fin p) → Ω := fun I => pMonomial p (fun i => (s i : Ω)) I with hsm
  set tm : (Fin N → Fin p) → Ω := fun I => pMonomial p (fun i => (t i : Ω)) I with htm
  have hsmL : ∀ I, sm I ∈ L := fun I => prod_mem (fun i _ => pow_mem (s i).2 _)
  have htmL : ∀ I, tm I ∈ L := fun I => prod_mem (fun i _ => pow_mem (htL i) _)
  have html' : ∀ I, tm I ∈ (l ⊔ κ''⟮T⟯ : IntermediateField κ'' Ω) := fun I => prod_mem (fun i _ => pow_mem (t i).2 _)
  have hsmE : LinearIndependent E sm := by
    have := linearIndependent_of_isThick p w L hT (fun I => pMonomial p s I) (eq_zero_of_sum_pMonomial_mul_pow_eq_zero p s hs) E le_rfl
    convert this using 2 with I
    simp [sm, pMonomial]
  have hLsp : ∀ f ∈ L, f ∈ Submodule.span E (Set.range tm) := by
    intro f hf
    apply (hN Ω w hc E hEcl hEnt tm).2 f
    intro ε hε
    obtain ⟨y, hy, h1⟩ := hcl2 f hf ε hε
    exact ⟨y, mem_span_pMonomial p _ t htp E hEl' y hy, h1⟩
  have hp1 : 1 < p := Nat.Prime.one_lt Fact.out
  have hnN : e + n0 ≤ N := by
    have := card_le_of_linearIndependent_of_mem_span sm tm hsmE (fun I => hLsp _ (hsmL I))
    simp only [Fintype.card_fun, Fintype.card_fin] at this
    exact (Nat.pow_le_pow_iff_right hp1).1 this
  have hNd : N ≤ e + d' := by
    have := card_le_of_linearIndependent_of_mem_span (E := frobeniusImage p (l ⊔ κ''⟮T⟯ : IntermediateField κ'' Ω).toSubfield) tm
      (fun I => pMonomial p (fun i => (t' i : Ω)) I) (linearIndependent_pMonomial_frobeniusImage p _ t htp)
      (fun I => mem_span_pMonomial p _ t' ht' _ (fun a ha => (mem_frobeniusImage p).2 ⟨a, ha, rfl⟩) _ (html' I))
    simp only [Fintype.card_fun, Fintype.card_fin] at this
    exact (Nat.pow_le_pow_iff_right hp1).1 this
  have hsum := trdeg_sup_adjoin_simple κ'' l T
  have hA1 := trdeg_adjoin_simple_le_one l T
  obtain ⟨c, hcA⟩ := Cardinal.lt_aleph0.1 (lt_of_le_of_lt hA1 Cardinal.one_lt_aleph0)
  rw [hd', hd0, hcA] at hsum
  have hsum' : d' = d0 + c := by exact_mod_cast hsum
  have hc1 : c ≤ 1 := by rw [hcA] at hA1; exact_mod_cast hA1
  have hdn : d0 < n0 := by rw [hd0, hn0] at htr; exact_mod_cast htr
  have hTr : Transcendental l T := by
    intro halg
    have h0 := trdeg_adjoin_simple_eq_zero_of_isAlgebraic l T halg
    rw [hcA] at h0
    have : c = 0 := by exact_mod_cast h0
    omega
  have hNn : N = e + n0 := by omega
  have htmE : LinearIndependent E tm :=
    linearIndependent_of_card_le sm tm hsmE (fun I => hLsp _ (hsmL I)) (by simp [hNn])
  have hLpE : frobeniusImage p L.toSubfield ≤ E := le_topologicalClosure w _
  have htLp : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => (⟨(t i : Ω), htL i⟩ : L)) := by
    refine isPBasis_of_exists_unique_repr p L (fun i => (t i : Ω)) htL (fun f hf => ?_) (fun a b ha hb hab => ?_)
    · have h1 := mem_span_pMonomial p L s hs (frobeniusImage p L.toSubfield) (fun a ha => (mem_frobeniusImage p).2 ⟨a, ha, rfl⟩) f hf
      have h2 := mem_span_of_card_le tm sm (linearIndependent_of_le hLpE tm htmE)
        (fun I => mem_span_pMonomial p L s hs (frobeniusImage p L.toSubfield) (fun a ha => (mem_frobeniusImage p).2 ⟨a, ha, rfl⟩) _ (htmL I))
        (by simp [hNn]) f h1
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h2
      have hm : ∀ I, ∃ a ∈ L.toSubfield, a ^ p = (g I : Ω) := fun I => (mem_frobeniusImage p).1 (g I).2
      choose a ha hap using hm
      refine ⟨a, ha, ?_⟩
      rw [← hg]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      rw [Subfield.smul_def, smul_eq_mul, ← hap I, mul_comm]
    · have hli := (Fintype.linearIndependent_iff.1 htmE) (fun I => ⟨(a I - b I) ^ p, hEL _ (sub_mem (ha I) (hb I))⟩) (by
        simp only [Subfield.smul_def, smul_eq_mul]
        simp only [sub_pow_char, sub_mul, Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        convert hab using 1 <;> exact Finset.sum_congr rfl (fun I _ => mul_comm _ _))
      funext I
      have := congrArg Subtype.val (hli I)
      simp only [ZeroMemClass.coe_zero] at this
      exact sub_eq_zero.1 (pow_eq_zero_iff (NeZero.ne p) |>.1 this)
  obtain ⟨hτL, hτLp⟩ := isPBasis_toUnitBall p w L (fun i => (t i : Ω)) htL htLp
  obtain ⟨hτl, hτlp⟩ := isPBasis_toUnitBall p w (l ⊔ κ''⟮T⟯ : IntermediateField κ'' Ω) (fun i => (t i : Ω))
    (fun i => (t i).2) (by convert htp using 2)
  obtain ⟨c₀, hc₀, hlow⟩ := (hN Ω w hc E hEcl hEnt tm).1 htmE
  have hThl : IsThick p (Desingularization.restrict w (l ⊔ κ''⟮T⟯)) := isThick_of_isPBasis p w _ t htp E hEl' c₀ hc₀ hlow
  refine ⟨hκ'', hTr, hThl, ⟨?_, ?_⟩, ⟨⟨hκ, hκ'', hL, hlV, hcl2, hcl1, N, fun i => ⟨_, hτL i⟩, fun i => ⟨_, hτl i⟩,
    fun i => ⟨rfl, valuation_toUnitBall_le_one p w (fun i => (t i : Ω)) i⟩, hτLp, hτlp⟩, groundChangeDirection_of_close w κ κ'' _ hκ''1 ι.toRingHom ρ hρ hι,
    groundChangeDirection_of_close w κ'' κ L hκ1 ι.symm.toRingHom ρ hρ (fun a => ?_)⟩, hT, hThl⟩
  · rw [hrr]; exact rationalRank_eq_of_inValuationClosure w hcl2 hcl1
  · rw [hrt]; exact residueTrdeg_eq_of_inValuationClosure w ι ρ hρ hι hκ1 hκ''1 hcl2 hcl1
  · have := hι (ι.symm a)
    simp only [RingEquiv.apply_symm_apply] at this
    rw [← neg_sub, Valuation.map_neg]
    exact this

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange
