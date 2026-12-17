import Foliation.Curves.Local.Derivations.MonomialNormHenselRoot

namespace Foliation.Curves.Local.Derivations
open Polynomial

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

noncomputable def valueMonomials (F : MonomialFrame K) : Set Ω := F.valuePow '' (divisibleValueGroup K : Set ℝ)

noncomputable def monomialField (F : MonomialFrame K) : IntermediateField k Ω :=
  (IntermediateField.adjoin (residueCoordAlgClosure F) (valueMonomials F)).restrictScalars k

def IsMonomialSum (F : MonomialFrame K) (f : Ω) : Prop :=
  ∃ (A : Finset ℝ) (c : ℝ → Ω), (∀ γ ∈ A, γ ∈ divisibleValueGroup K ∧ c γ ∈ residueCoordAlgClosure F) ∧
    f = ∑ γ ∈ A, c γ * F.valuePow γ

theorem isMonomialSum_zero : IsMonomialSum F 0 := ⟨∅, fun _ => 0, by simp, by simp⟩

theorem isMonomialSum_add {f g : Ω} (hf : IsMonomialSum F f) (hg : IsMonomialSum F g) : IsMonomialSum F (f + g) := by
  classical
  obtain ⟨A, c, hA, rfl⟩ := hf
  obtain ⟨B, d, hB, rfl⟩ := hg
  refine ⟨A ∪ B, fun γ => (if γ ∈ A then c γ else 0) + (if γ ∈ B then d γ else 0), ?_, ?_⟩
  · intro γ hγ
    refine ⟨?_, (residueCoordAlgClosure F).add_mem ?_ ?_⟩
    · rcases Finset.mem_union.1 hγ with h | h
      · exact (hA γ h).1
      · exact (hB γ h).1
    · split_ifs with h
      · exact (hA γ h).2
      · exact (residueCoordAlgClosure F).zero_mem
    · split_ifs with h
      · exact (hB γ h).2
      · exact (residueCoordAlgClosure F).zero_mem
  · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right]

theorem isMonomialSum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, IsMonomialSum F (f i)) :
    IsMonomialSum F (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMonomialSum_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isMonomialSum_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isMonomialSum_const_mul_xpow_mul (hF : F.IsMonomialFrame) {f : Ω} (hf : IsMonomialSum F f) {c0 : Ω} (hc0 : c0 ∈ residueCoordAlgClosure F)
    {γ0 : ℝ} (hγ0 : γ0 ∈ divisibleValueGroup K) : IsMonomialSum F (c0 * F.valuePow γ0 * f) := by
  classical
  obtain ⟨A, c, hA, rfl⟩ := hf
  refine ⟨A.image (· + γ0), fun γ => c0 * c (γ - γ0), ?_, ?_⟩
  · intro γ hγ
    obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.1 hγ
    refine ⟨(divisibleValueGroup K).add_mem (hA γ' hγ').1 hγ0, ?_⟩
    simp only [add_sub_cancel_right]
    exact (residueCoordAlgClosure F).mul_mem hc0 (hA γ' hγ').2
  · rw [Finset.sum_image (fun x _ y _ h => by simpa using h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    simp only [add_sub_cancel_right]
    rw [hF.valuePow_add γ (hA γ hγ).1 γ0 hγ0]
    ring

theorem isMonomialSum_mul (hF : F.IsMonomialFrame) {f g : Ω} (hf : IsMonomialSum F f) (hg : IsMonomialSum F g) :
    IsMonomialSum F (f * g) := by
  obtain ⟨B, d, hB, rfl⟩ := hg
  rw [Finset.mul_sum]
  refine isMonomialSum_finset_sum _ _ fun δ hδ => ?_
  have := isMonomialSum_const_mul_xpow_mul hF hf (hB δ hδ).2 (hB δ hδ).1
  convert this using 1
  ring

theorem isMonomialSum_of_mem_adjoin (hF : F.IsMonomialFrame) {f : Ω} (hf : f ∈ Algebra.adjoin (residueCoordAlgClosure F) (valueMonomials F)) :
    IsMonomialSum F f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨γ, hγ, rfl⟩ := hx
    refine ⟨{γ}, fun _ => 1, fun γ' hγ' => ?_, by simp⟩
    rw [Finset.mem_singleton] at hγ'; subst hγ'; exact ⟨hγ, (residueCoordAlgClosure F).one_mem⟩
  | algebraMap r =>
    refine ⟨{0}, fun _ => (r : Ω), fun γ' hγ' => ?_, ?_⟩
    · rw [Finset.mem_singleton] at hγ'; subst hγ'; exact ⟨(divisibleValueGroup K).zero_mem, r.2⟩
    · simp [xpow_zero_of_isMonomialFrame hF]
  | add x y _ _ hx hy => exact isMonomialSum_add hx hy
  | mul x y _ _ hx hy => exact isMonomialSum_mul hF hx hy

theorem isMonomialSum_exists_coeffs_ne_zero {f : Ω} (hf : IsMonomialSum F f) :
    ∃ (A : Finset ℝ) (c : ℝ → Ω), (∀ γ ∈ A, γ ∈ divisibleValueGroup K ∧ c γ ∈ residueCoordAlgClosure F ∧ c γ ≠ 0) ∧
      f = ∑ γ ∈ A, c γ * F.valuePow γ := by
  classical
  obtain ⟨A, c, hA, rfl⟩ := hf
  refine ⟨A.filter (fun γ => c γ ≠ 0), c, fun γ hγ => ?_, ?_⟩
  · rw [Finset.mem_filter] at hγ
    exact ⟨(hA γ hγ.1).1, (hA γ hγ.1).2, hγ.2⟩
  · rw [Finset.sum_filter_of_ne]
    intro γ _ h
    intro hc; apply h; rw [hc, zero_mul]

theorem monomialSum_ne_zero_and_addValReal_eq_min (hL1 : MonomialExpansionFacts K F) {A : Finset ℝ} (hAne : A.Nonempty) {c : ℝ → Ω}
    (hA : ∀ γ ∈ A, γ ∈ divisibleValueGroup K ∧ c γ ∈ residueCoordAlgClosure F ∧ c γ ≠ 0) :
    (∑ γ ∈ A, c γ * F.valuePow γ) ≠ 0 ∧ addValReal (∑ γ ∈ A, c γ * F.valuePow γ) = A.min' hAne := by
  classical
  have h := hL1.2.2.1 A c (fun γ hγ => ⟨(hA γ hγ).1, (hA γ hγ).2.1⟩)
  have hfil : ∀ inst : DecidablePred (fun γ => c γ ≠ 0),
      @Finset.filter ℝ (fun γ => c γ ≠ 0) inst A = A := fun inst =>
    Finset.filter_true_of_mem fun γ hγ => (hA γ hγ).2.2
  rw [hfil] at h
  have hinf : (⨅ γ ∈ A, ((γ : ℝ) : EReal)) = ((A.min' hAne : ℝ) : EReal) := by
    apply le_antisymm
    · exact iInf₂_le _ (Finset.min'_mem A hAne)
    · exact le_iInf₂ fun γ hγ => EReal.coe_le_coe_iff.2 (Finset.min'_le A γ hγ)
  rw [hinf] at h
  unfold addVal at h
  split_ifs at h with h0
  · exact absurd h.symm (EReal.coe_ne_top _)
  · exact ⟨h0, EReal.coe_eq_coe_iff.1 h⟩

theorem norm_eq_exp_neg_addValReal_of_ne_zero {a : Ω} (ha : a ≠ 0) : ‖a‖ = Real.exp (-addValReal a) := by
  unfold addValReal
  rw [neg_neg, Real.exp_log (norm_pos_iff.2 ha)]

section step2
variable [IsUltrametricDist Ω]

theorem mem_divisibleValueGroup_of_mem_closure_gam (b : BaseChart F) (hgam : ∀ i, b.exponent i ∈ divisibleValueGroup K) {m : ℝ}
    (hm : m ∈ AddSubmonoid.closure (Set.range b.exponent)) : m ∈ divisibleValueGroup K := by
  induction hm using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hgam i
  | zero => exact (divisibleValueGroup K).zero_mem
  | add x y _ _ hx hy => exact (divisibleValueGroup K).add_mem hx hy

theorem xpow_mem_baseRing_of_mem_closure_gam (hF : F.IsMonomialFrame) (b : BaseChart F) (hgam : ∀ i, b.exponent i ∈ divisibleValueGroup K) {m : ℝ}
    (hm : m ∈ AddSubmonoid.closure (Set.range b.exponent)) : F.valuePow m ∈ b.baseRing := by
  induction hm using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact subset_henselizationIn_self _ (Or.inr ⟨i, rfl⟩)
  | zero => rw [xpow_zero_of_isMonomialFrame hF]; exact (b.baseRing).one_mem
  | add x y hx' hy' hx hy =>
    rw [hF.valuePow_add x (mem_divisibleValueGroup_of_mem_closure_gam b hgam hx') y (mem_divisibleValueGroup_of_mem_closure_gam b hgam hy')]
    exact (b.baseRing).mul_mem hx hy

theorem monomialSum_div_mem_baseRing (hF : F.IsMonomialFrame) (hL1 : MonomialExpansionFacts K F) (b : BaseChart F)
    (hgam : ∀ i, b.exponent i ∈ divisibleValueGroup K) (hR : IsDominatedHenselianSubring b.baseRing) (hkap : (b.residueField : Set Ω) ⊆ b.baseRing)
    {A B : Finset ℝ} {c d : ℝ → Ω} (hA : ∀ γ ∈ A, γ ∈ divisibleValueGroup K ∧ c γ ∈ b.residueField)
    (hB : ∀ δ ∈ B, δ ∈ divisibleValueGroup K ∧ d δ ∈ residueCoordAlgClosure F ∧ d δ ≠ 0 ∧ d δ ∈ b.residueField) (hBne : B.Nonempty)
    (hmonA : ∀ γ ∈ A, γ - B.min' hBne ∈ AddSubmonoid.closure (Set.range b.exponent))
    (hmonB : ∀ δ ∈ B, δ - B.min' hBne ∈ AddSubmonoid.closure (Set.range b.exponent)) :
    (∑ γ ∈ A, c γ * F.valuePow γ) / (∑ δ ∈ B, d δ * F.valuePow δ) ∈ b.baseRing := by
  set δ0 := B.min' hBne with hδ0
  have hδ0B : δ0 ∈ B := Finset.min'_mem B hBne
  have hδ0G : δ0 ∈ divisibleValueGroup K := (hB δ0 hδ0B).1
  have hx0 : F.valuePow δ0 ≠ 0 := hF.valuePow_ne_zero δ0 hδ0G
  have hnum : (F.valuePow δ0)⁻¹ * ∑ γ ∈ A, c γ * F.valuePow γ ∈ b.baseRing := by
    rw [Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun γ hγ => ?_
    have : (F.valuePow δ0)⁻¹ * (c γ * F.valuePow γ) = c γ * F.valuePow (γ - δ0) := by
      rw [xpow_sub_of_mem_divisibleValueGroup hF (hA γ hγ).1 hδ0G]; ring
    rw [this]
    exact (b.baseRing).mul_mem (hkap (hA γ hγ).2) (xpow_mem_baseRing_of_mem_closure_gam hF b hgam (hmonA γ hγ))
  have hden_eq : (F.valuePow δ0)⁻¹ * ∑ δ ∈ B, d δ * F.valuePow δ =
      d δ0 + ∑ δ ∈ B.erase δ0, d δ * F.valuePow (δ - δ0) := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hδ0B]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun δ hδ => ?_
      rw [xpow_sub_of_mem_divisibleValueGroup hF (hB δ (Finset.mem_of_mem_erase hδ)).1 hδ0G]; ring
  have hden : (F.valuePow δ0)⁻¹ * ∑ δ ∈ B, d δ * F.valuePow δ ∈ b.baseRing := by
    rw [hden_eq]
    refine (b.baseRing).add_mem (hkap (hB δ0 hδ0B).2.2.2) (Subalgebra.sum_mem _ fun δ hδ => ?_)
    have hδB := Finset.mem_of_mem_erase hδ
    exact (b.baseRing).mul_mem (hkap (hB δ hδB).2.2.2) (xpow_mem_baseRing_of_mem_closure_gam hF b hgam (hmonB δ hδB))
  have hden1 : ‖(F.valuePow δ0)⁻¹ * ∑ δ ∈ B, d δ * F.valuePow δ‖ = 1 := by
    rw [hden_eq]
    apply norm_add_eq_one_of_norm_lt_one (hL1.1 _ (hB δ0 hδ0B).2.1 (hB δ0 hδ0B).2.2.1)
    apply norm_finset_sum_lt_one
    intro δ hδ
    have hδB := Finset.mem_of_mem_erase hδ
    have hne : δ ≠ δ0 := Finset.ne_of_mem_erase hδ
    have hlt : δ0 < δ := lt_of_le_of_ne (Finset.min'_le B δ hδB) (Ne.symm hne)
    rw [norm_mul]
    have h1 : ‖d δ‖ ≤ 1 := by rw [hL1.1 _ (hB δ hδB).2.1 (hB δ hδB).2.2.1]
    have h2 := norm_xpow_lt_one_of_pos hF ((divisibleValueGroup K).sub_mem (hB δ hδB).1 hδ0G) (by linarith)
    calc ‖d δ‖ * ‖F.valuePow (δ - δ0)‖ ≤ 1 * ‖F.valuePow (δ - δ0)‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact h2
  have hinv := hR.1.2 _ hden hden1
  have : (∑ γ ∈ A, c γ * F.valuePow γ) / (∑ δ ∈ B, d δ * F.valuePow δ) =
      ((F.valuePow δ0)⁻¹ * ∑ γ ∈ A, c γ * F.valuePow γ) *
        ((F.valuePow δ0)⁻¹ * ∑ δ ∈ B, d δ * F.valuePow δ)⁻¹ := by
    rw [← div_eq_mul_inv, mul_div_mul_left _ _ (inv_ne_zero hx0)]
  rw [this]
  exact (b.baseRing).mul_mem hnum hinv

end step2

end Foliation.Curves.Local.Derivations
