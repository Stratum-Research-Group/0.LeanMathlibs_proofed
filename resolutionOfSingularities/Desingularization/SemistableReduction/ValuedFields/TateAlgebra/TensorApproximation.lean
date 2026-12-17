import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TensorRepresentation
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TensorApproximation

def seminorm {X : Type*} {r : ℕ} (f : Fin r → X) (x : X) : Fin (r + 1) → X := Fin.snoc (α := fun _ => X) f x

@[simp] lemma partialSum_cons {X : Type*} {r : ℕ} (f : Fin r → X) (x : X) (i : Fin r) : seminorm f x i.castSucc = f i := by
  simp [seminorm]

@[simp] lemma partialSum_last {X : Type*} {r : ℕ} (f : Fin r → X) (x : X) : seminorm f x (Fin.last r) = x := by
  simp [seminorm]

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (A : Subfield P)

def ApproximationCondition {r : ℕ} (y : Fin r → P) (δ c : ℝ) : Prop :=
  ∃ (r' : ℕ) (y' : Fin r' → P) (a : Fin r → Fin r' → P) (b : Fin r' → Fin r → P),
    (∀ s s', a s s' ∈ A) ∧ (∀ s' s, b s' s ∈ A) ∧ (∀ s', y' s' = ∑ s, b s' s * y s) ∧
    (∀ s, ‖y s - ∑ s', a s s' * y' s'‖ ≤ δ) ∧
    ∀ α : Fin r' → P, (∀ s', α s' ∈ A) → ∀ s', ‖α s'‖ * ‖y' s'‖ ≤ c * ‖∑ s'', α s'' * y' s''‖

lemma exists_approximation_zero (y : Fin 0 → P) (δ c : ℝ) : ApproximationCondition A y δ c :=
  ⟨0, Fin.elim0, fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun s => Fin.elim0 s,
    fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun _ _ s => Fin.elim0 s⟩

variable {A}

lemma exists_approximation_of_le {r : ℕ} (y : Fin (r + 1) → P) {δ c c' : ℝ} (hcc : c' ≤ c)
    {r' : ℕ} (y' : Fin r' → P) (a : Fin r → Fin r' → P) (b : Fin r' → Fin r → P)
    (ha : ∀ s s', a s s' ∈ A) (hb : ∀ s' s, b s' s ∈ A) (hy' : ∀ s', y' s' = ∑ s, b s' s * y s.castSucc)
    (hδ : ∀ s, ‖y s.castSucc - ∑ s', a s s' * y' s'‖ ≤ δ)
    (ho : ∀ α : Fin r' → P, (∀ s', α s' ∈ A) → ∀ s', ‖α s'‖ * ‖y' s'‖ ≤ c' * ‖∑ s'', α s'' * y' s''‖)
    (α₀ : Fin r' → P) (hα₀ : ∀ s', α₀ s' ∈ A) (h1 : ‖y (Fin.last r) - ∑ s', α₀ s' * y' s'‖ ≤ δ) :
    ApproximationCondition A y δ c := by
  refine ⟨r', y', seminorm a α₀, fun s' => seminorm (b s') 0, fun s s' => ?_, fun s' s => ?_, fun s' => ?_,
    fun s => ?_, fun α hα s' => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) s
    · simpa using hα₀ s'
    · simpa using ha i s'
  · refine Fin.lastCases ?_ (fun i => ?_) s
    · simpa using A.zero_mem
    · simpa using hb s' i
  · rw [Fin.sum_univ_castSucc]; simp [hy' s']
  · refine Fin.lastCases ?_ (fun i => ?_) s
    · simpa using h1
    · simpa using hδ i
  · have := ho α hα s'
    have h0 : 0 ≤ ‖∑ s'', α s'' * y' s''‖ := norm_nonneg _
    nlinarith

lemma exists_approximation_of_lt {r : ℕ} (y : Fin (r + 1) → P) {δ c c' : ℝ} (hδ0 : 0 < δ) (hc' : 1 < c')
    (hcc : c' * c' ≤ c)
    {r' : ℕ} (y' : Fin r' → P) (a : Fin r → Fin r' → P) (b : Fin r' → Fin r → P)
    (ha : ∀ s s', a s s' ∈ A) (hb : ∀ s' s, b s' s ∈ A) (hy' : ∀ s', y' s' = ∑ s, b s' s * y s.castSucc)
    (hδ : ∀ s, ‖y s.castSucc - ∑ s', a s s' * y' s'‖ ≤ δ)
    (ho : ∀ α : Fin r' → P, (∀ s', α s' ∈ A) → ∀ s', ‖α s'‖ * ‖y' s'‖ ≤ c' * ‖∑ s'', α s'' * y' s''‖)
    (h2 : ∀ α : Fin r' → P, (∀ s', α s' ∈ A) → δ < ‖y (Fin.last r) - ∑ s', α s' * y' s'‖) :
    ApproximationCondition A y δ c := by
  classical
  set z := y (Fin.last r)
  set S : Set ℝ := {t | ∃ α : Fin r' → P, (∀ s', α s' ∈ A) ∧ t = ‖z - ∑ s', α s' * y' s'‖}
  have hSne : S.Nonempty := ⟨_, 0, fun _ => A.zero_mem, rfl⟩
  have hSbdd : BddBelow S := ⟨0, fun t ⟨_, _, ht⟩ => ht ▸ norm_nonneg _⟩
  set d := sInf S
  have hd : δ ≤ d := le_csInf hSne fun t ⟨α, hα, ht⟩ => ht ▸ (h2 α hα).le
  have hdle : ∀ α : Fin r' → P, (∀ s', α s' ∈ A) → d ≤ ‖z - ∑ s', α s' * y' s'‖ :=
    fun α hα => csInf_le hSbdd ⟨α, hα, rfl⟩
  have hd0 : 0 < d := lt_of_lt_of_le hδ0 hd
  obtain ⟨t, ⟨α₀, hα₀, rfl⟩, ht⟩ := exists_lt_of_csInf_lt hSne (show d < c' * d by nlinarith)
  set w := z - ∑ s', α₀ s' * y' s'
  refine ⟨r' + 1, seminorm y' w, fun s => Fin.lastCases (seminorm α₀ 1) (fun i => seminorm (a i) 0) s,
    seminorm (fun s' => seminorm (b s') 0) (seminorm (fun s => -∑ s', α₀ s' * b s' s) 1), fun s s' => ?_, fun s' s => ?_,
    fun s' => ?_, fun s => ?_, fun γ hγ s' => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) s
    · refine Fin.lastCases ?_ (fun i' => ?_) s' <;> simp [hα₀, A.one_mem]
    · refine Fin.lastCases ?_ (fun i' => ?_) s' <;> simp [ha, A.zero_mem]
  · refine Fin.lastCases ?_ (fun i' => ?_) s'
    · refine Fin.lastCases ?_ (fun i => ?_) s
      · rw [partialSum_last, partialSum_last]; exact A.one_mem
      · simp only [partialSum_last, partialSum_cons]
        exact A.neg_mem (A.sum_mem fun s'' _ => A.mul_mem (hα₀ s'') (hb s'' i))
    · refine Fin.lastCases ?_ (fun i => ?_) s <;> simp [hb, A.zero_mem]
  · refine Fin.lastCases ?_ (fun i' => ?_) s'
    · rw [Fin.sum_univ_castSucc]
      simp only [partialSum_last, partialSum_cons, one_mul, w, z, hy', Finset.mul_sum, Finset.sum_mul, neg_mul,
        Finset.sum_neg_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp only [mul_assoc]
      abel
    · simp [Fin.sum_univ_castSucc, hy' i']
  · refine Fin.lastCases ?_ (fun i => ?_) s
    · simp only [Fin.lastCases_last, Fin.sum_univ_castSucc, partialSum_cons, partialSum_last, one_mul, w]
      rw [show z - (∑ x, α₀ x * y' x + (z - ∑ s', α₀ s' * y' s')) = 0 by ring, norm_zero]
      exact hδ0.le
    · simp only [Fin.lastCases_castSucc, Fin.sum_univ_castSucc, partialSum_cons, partialSum_last, zero_mul, add_zero]
      exact hδ i
  · set γ₀ : Fin r' → P := fun i => γ i.castSucc
    set β := γ (Fin.last r')
    have htot : ∑ s'', γ s'' * seminorm y' w s'' = ∑ i, γ₀ i * y' i + β * w := by
      rw [Fin.sum_univ_castSucc]; simp [γ₀, β]
    set tot := ∑ s'', γ s'' * seminorm y' w s''
    have hA : ‖β‖ * ‖w‖ ≤ c' * ‖tot‖ := by
      by_cases hβ : β = 0
      · rw [hβ, norm_zero, zero_mul]; positivity
      · have e : tot = β * (z - ∑ i, (α₀ i - γ₀ i / β) * y' i) := by
          rw [htot]; simp only [w, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
          field_simp
          ring_nf
        have hmem : ∀ i, α₀ i - γ₀ i / β ∈ A := fun i =>
          A.sub_mem (hα₀ i) (A.div_mem (hγ _) (hγ _))
        have := hdle _ hmem
        rw [e, norm_mul]
        have hw : ‖w‖ ≤ c' * d := ht.le
        calc ‖β‖ * ‖w‖ ≤ ‖β‖ * (c' * d) := by gcongr
          _ = c' * (‖β‖ * d) := by ring
          _ ≤ c' * (‖β‖ * ‖z - ∑ i, (α₀ i - γ₀ i / β) * y' i‖) := by gcongr
    have hB : ‖∑ i, γ₀ i * y' i‖ ≤ c' * ‖tot‖ := by
      have e : ∑ i, γ₀ i * y' i = tot - β * w := by rw [htot]; ring
      rw [e, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · have : 0 ≤ ‖tot‖ := norm_nonneg _
        nlinarith
      · rw [norm_neg, norm_mul]; exact hA
    refine Fin.lastCases ?_ (fun i => ?_) s'
    · simp only [partialSum_last]
      have : 0 ≤ ‖tot‖ := norm_nonneg _
      change ‖β‖ * ‖w‖ ≤ c * ‖tot‖
      have hc'c : c' ≤ c := by nlinarith
      calc ‖β‖ * ‖w‖ ≤ c' * ‖tot‖ := hA
        _ ≤ c * ‖tot‖ := by gcongr
    · simp only [partialSum_cons]
      have h1 := ho γ₀ (fun i => hγ _) i
      change ‖γ₀ i‖ * ‖y' i‖ ≤ c * ‖tot‖
      have : 0 ≤ ‖tot‖ := norm_nonneg _
      calc ‖γ₀ i‖ * ‖y' i‖ ≤ c' * ‖∑ i, γ₀ i * y' i‖ := h1
        _ ≤ c' * (c' * ‖tot‖) := by gcongr
        _ ≤ c * ‖tot‖ := by nlinarith

theorem exists_approximation {r : ℕ} (y : Fin r → P) {δ : ℝ} (hδ : 0 < δ) {c : ℝ} (hc : 1 < c) :
    ApproximationCondition A y δ c := by
  induction r generalizing c with
  | zero => exact exists_approximation_zero A y δ c
  | succ r ih =>
    set c' := Real.sqrt c
    have hc' : 1 < c' := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one hc
    have hcc : c' * c' = c := Real.mul_self_sqrt (by linarith)
    obtain ⟨r', y', a, b, ha, hb, hy', hδ', ho⟩ := ih (fun s => y s.castSucc) hc'
    by_cases h : ∃ α₀ : Fin r' → P, (∀ s', α₀ s' ∈ A) ∧ ‖y (Fin.last r) - ∑ s', α₀ s' * y' s'‖ ≤ δ
    · obtain ⟨α₀, hα₀, h1⟩ := h
      exact exists_approximation_of_le y (by nlinarith) y' a b ha hb hy' hδ' ho α₀ hα₀ h1
    · push Not at h
      exact exists_approximation_of_lt y hδ hc' hcc.le y' a b ha hb hy' hδ' ho h

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TensorApproximation
