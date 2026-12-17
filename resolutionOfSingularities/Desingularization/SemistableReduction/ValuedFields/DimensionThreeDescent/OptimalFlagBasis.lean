import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ReductionSeminorm
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.WindowBases
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M]

def scalarSetGenerator (P : Subfield M) {N : ℕ} (h : Fin N → M) (i : Fin N) : Set M :=
  {y | ∃ d : Fin N → P, (∀ l, i ≤ l → d l = 0) ∧ y = ∑ l, (d l : M) * h l}

theorem partialSum_zero (P : Subfield M) {N : ℕ} (h : Fin N → M) (i : Fin N) : (0 : M) ∈ scalarSetGenerator P h i :=
  ⟨0, fun _ _ => rfl, by simp⟩

theorem partialSum_add (P : Subfield M) {N : ℕ} (h : Fin N → M) (i : Fin N) {x y : M}
    (hx : x ∈ scalarSetGenerator P h i) (hy : y ∈ scalarSetGenerator P h i) : x + y ∈ scalarSetGenerator P h i := by
  obtain ⟨d, hd, rfl⟩ := hx
  obtain ⟨e, he, rfl⟩ := hy
  refine ⟨d + e, fun l hl => by simp [hd l hl, he l hl], ?_⟩
  simp only [Pi.add_apply, Subfield.coe_add, add_mul, Finset.sum_add_distrib]

theorem partialSum_mul (P : Subfield M) {N : ℕ} (h : Fin N → M) (i : Fin N) {a y : M} (ha : a ∈ P)
    (hy : y ∈ scalarSetGenerator P h i) : a * y ∈ scalarSetGenerator P h i := by
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨fun l => ⟨a, ha⟩ * d l, fun l hl => by simp [hd l hl], ?_⟩
  simp only [Subfield.coe_mul, Finset.mul_sum, mul_assoc]

theorem partialSum_sub (P : Subfield M) {N : ℕ} (h : Fin N → M) (i : Fin N) {x y : M}
    (hx : x ∈ scalarSetGenerator P h i) (hy : y ∈ scalarSetGenerator P h i) : x - y ∈ scalarSetGenerator P h i := by
  rw [sub_eq_add_neg, neg_eq_neg_one_mul]
  exact partialSum_add P h i hx (partialSum_mul P h i (P.neg_mem P.one_mem) hy)

theorem partialSum_sum (P : Subfield M) {N : ℕ} (h : Fin N → M) (i : Fin N) {ι : Type*} (s : Finset ι)
    (f : ι → M) (hf : ∀ j ∈ s, f j ∈ scalarSetGenerator P h i) : ∑ j ∈ s, f j ∈ scalarSetGenerator P h i :=
  Finset.sum_induction f (· ∈ scalarSetGenerator P h i) (fun _ _ => partialSum_add P h i) (partialSum_zero P h i) hf

theorem exists_optimal (hB : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.BestApproximation.{u}) (P : Subfield M) (hP : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P)
    {N : ℕ} (h : Fin N → M) (i : Fin N) : ∃ c : Fin N → P, (∀ l, i ≤ l → c l = 0) ∧
    ∀ y ∈ scalarSetGenerator P h i, ‖h i - ∑ l, (c l : M) * h l‖ ≤ ‖h i - y‖ := by
  obtain ⟨c0, hc0⟩ := hB M P hP 1 N (fun l _ => if l < i then h l else 0) (fun _ => h i)
  have key : ∀ d : Fin N → P, ‖(fun _ : Fin 1 => h i) -
      ∑ l, (d l : M) • (fun _ : Fin 1 => if l < i then h l else 0)‖ =
      ‖h i - ∑ l, (d l : M) * (if l < i then h l else 0)‖ := by
    intro d
    have : (fun _ : Fin 1 => h i) - ∑ l, (d l : M) • (fun _ : Fin 1 => if l < i then h l else 0) =
        fun _ : Fin 1 => h i - ∑ l, (d l : M) * (if l < i then h l else 0) := by
      funext j
      simp [Finset.sum_apply]
    rw [this]
    exact pi_norm_const (ι := Fin 1) _
  refine ⟨fun l => if i ≤ l then 0 else c0 l, fun l hl => by simp [hl], ?_⟩
  rintro y ⟨d, hd, rfl⟩
  have e1 : ∑ l, (((fun l => if i ≤ l then 0 else c0 l) l : P) : M) * h l =
      ∑ l, (c0 l : M) * (if l < i then h l else 0) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l < i
    · simp [hl, not_le.mpr hl]
    · simp [hl, not_lt.mp hl]
  have e2 : ∑ l, (d l : M) * h l = ∑ l, (d l : M) * (if l < i then h l else 0) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l < i
    · simp [hl]
    · simp [hl, hd l (not_lt.mp hl)]
  rw [e1, e2, ← key, ← key]
  exact hc0 d

theorem optimal_ne_zero (P : Subfield M) {N : ℕ} (h : Fin N → M) (hind : LinearIndependent P h)
    (d : Fin N → P) (i : Fin N) (hd : ∀ l, i ≤ l → d l = 0) : h i - ∑ l, (d l : M) * h l ≠ 0 := by
  classical
  intro he
  let g : Fin N → P := Pi.single i 1 - d
  have hsum : ∑ l, g l • h l = 0 := by
    have e : ∀ l, g l • h l = (if l = i then h l else 0) - (d l : M) * h l := by
      intro l
      rw [Subfield.smul_def, smul_eq_mul]
      by_cases hl : l = i
      · subst hl; simp [g, sub_mul]
      · simp [g, hl]
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simpa using he
  have := Fintype.linearIndependent_iff.mp hind _ hsum i
  simp [g, hd i le_rfl] at this

end

theorem flag_basis {M : Type u} [NormedField M] [IsUltrametricDist M] (hB : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.BestApproximation.{u})
    (P : Subfield M) (hP : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r)
    {N : ℕ} (h : Fin N → M) (hind : LinearIndependent P h) :
    ∃ w : Fin N → M,
      (∀ i, ∃ a : Fin N → P, w i = ∑ l, (a l : M) * h l ∧ (∀ l, i < l → a l = 0) ∧ a i ≠ 0) ∧
      (∀ i, h i ∈ Submodule.span P (w '' {l | l ≤ i})) ∧
      (∀ i, ‖w i‖ = 1) ∧
      (∀ (c : Fin N → P) i, ‖(c i : M)‖ ≤ ‖∑ l, (c l : M) * w l‖) := by
  classical
  choose c hcsupp hcmin using fun i => exists_optimal hB P hP h i
  set z : Fin N → M := fun i => ∑ l, (c i l : M) * h l with hz
  have hzS : ∀ i, z i ∈ scalarSetGenerator P h i := fun i => ⟨c i, hcsupp i, rfl⟩
  have hv0 : ∀ i, h i - z i ≠ 0 := fun i => optimal_ne_zero P h hind (c i) i (hcsupp i)
  choose t htP htn using fun i => honto ‖h i - z i‖ (norm_nonneg _)
  have ht0 : ∀ i, t i ≠ 0 := fun i he => hv0 i (norm_eq_zero.mp (by rw [← htn i, he, norm_zero]))
  set w : Fin N → M := fun i => (t i)⁻¹ * (h i - z i) with hw
  have htri : ∀ i, ∃ a : Fin N → P, w i = ∑ l, (a l : M) * h l ∧ (∀ l, i < l → a l = 0) ∧
      a i ≠ 0 := by
    intro i
    let ti : P := ⟨t i, htP i⟩
    have hti : ti ≠ 0 := fun he => ht0 i (congrArg Subtype.val he)
    refine ⟨fun l => ti⁻¹ * ((if l = i then 1 else 0) - c i l), ?_, ?_, ?_⟩
    · have e : ∀ l, (((ti⁻¹ * ((if l = i then 1 else 0) - c i l) : P)) : M) * h l =
          (t i)⁻¹ * ((if l = i then h l else 0) - (c i l : M) * h l) := by
        intro l
        by_cases hl : l = i
        · subst hl; simp [ti, sub_mul, mul_assoc]
        · simp [hl, ti, mul_assoc]
      rw [Finset.sum_congr rfl (fun l _ => e l), ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq']
      simp [hw, hz]
    · intro l hl
      simp [ne_of_gt hl, hcsupp i l hl.le]
    · simp [hcsupp i i le_rfl, hti]
  have hwS : ∀ i l, l < i → w l ∈ scalarSetGenerator P h i := by
    intro i l hl
    obtain ⟨a, ha, ha2, -⟩ := htri l
    exact ⟨a, fun m hm => ha2 m (lt_of_lt_of_le hl hm), ha⟩
  have hkey : ∀ i, ∀ y ∈ scalarSetGenerator P h i, 1 ≤ ‖w i + y‖ := by
    intro i y hy
    have hm : z i - t i * y ∈ scalarSetGenerator P h i := partialSum_sub P h i (hzS i) (partialSum_mul P h i (htP i) hy)
    have e : w i + y = (t i)⁻¹ * (h i - (z i - t i * y)) := by
      simp only [hw]
      field_simp [ht0 i]
      ring
    rw [e, norm_mul, norm_inv, htn i]
    have hpos : 0 < ‖h i - z i‖ := norm_pos_iff.mpr (hv0 i)
    rw [le_inv_mul_iff₀ hpos, mul_one]
    exact hcmin i _ hm
  have hnorm : ∀ i, ‖w i‖ = 1 := by
    intro i
    simp only [hw]
    rw [norm_mul, norm_inv, htn i, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv0 i))]
  refine ⟨w, htri, ?_, hnorm, ?_⟩
  · intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
    have e : h i = t i * w i + z i := by
      simp only [hw]
      rw [← mul_assoc, mul_inv_cancel₀ (ht0 i), one_mul]
      ring
    rw [e]
    refine Submodule.add_mem _ ?_ ?_
    · have : t i * w i = (⟨t i, htP i⟩ : P) • w i := by rw [Subfield.smul_def]; rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, le_refl i, rfl⟩)
    · simp only [hz]
      refine Submodule.sum_mem _ fun l _ => ?_
      by_cases hl : l < i
      · have : (c i l : M) * h l = c i l • h l := by rw [Subfield.smul_def]; rfl
        rw [this]
        refine Submodule.smul_mem _ _ ?_
        exact Submodule.span_mono (Set.image_mono fun m (hm : m ∈ Set.Iic l) => (le_trans hm hl.le : m ∈ Set.Iic i))
          (ih l hl)
      · simp [hcsupp i l (not_lt.mp hl)]
  · intro cc j
    have hT : ∀ k : ℕ, ∀ j : Fin N, (j : ℕ) < k → ‖(cc j : M)‖ ≤
        ‖∑ l : Fin N, if (l : ℕ) < k then (cc l : M) * w l else 0‖ := by
      intro k
      induction k with
      | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
      | succ k ihk =>
        intro j hj
        by_cases hkN : k < N
        · obtain ⟨i, hi⟩ : ∃ i : Fin N, (i : ℕ) = k := ⟨⟨k, hkN⟩, rfl⟩
          have hpt : ∀ l : Fin N, (if (l : ℕ) < k + 1 then (cc l : M) * w l else 0) =
              (if (l : ℕ) < k then (cc l : M) * w l else 0) +
                (if l = i then (cc l : M) * w l else 0) := by
            intro l
            rcases lt_trichotomy (l : ℕ) k with h1 | h1 | h1
            · have : l ≠ i := fun e => by rw [e, hi] at h1; exact lt_irrefl _ h1
              simp [h1, Nat.lt_succ_of_lt h1, this]
            · have : l = i := Fin.ext (h1.trans hi.symm)
              subst this
              simp [h1]
            · have : l ≠ i := fun e => by rw [e, hi] at h1; exact lt_irrefl _ h1
              simp [this, not_lt.mpr h1.le, not_lt.mpr (Nat.succ_le_of_lt h1)]
          have hTS : (∑ l : Fin N, if (l : ℕ) < k then (cc l : M) * w l else 0) ∈ scalarSetGenerator P h i := by
            refine partialSum_sum P h i _ _ fun l _ => ?_
            split_ifs with hl
            · exact partialSum_mul P h i (cc l).2 (hwS i l (Fin.lt_def.mpr (hi ▸ hl)))
            · exact partialSum_zero P h i
          rw [Finset.sum_congr rfl (fun l _ => hpt l), Finset.sum_add_distrib,
            Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
          set T := ∑ l : Fin N, if (l : ℕ) < k then (cc l : M) * w l else 0 with hTdef
          have hci : ‖(cc i : M)‖ ≤ ‖T + (cc i : M) * w i‖ := by
            by_cases hc0 : (cc i : M) = 0
            · rw [hc0, norm_zero]; exact norm_nonneg _
            · have e : T + (cc i : M) * w i = (cc i : M) * (w i + (cc i : M)⁻¹ * T) := by
                field_simp
                ring
              rw [e, norm_mul]
              have := hkey i _ (partialSum_mul P h i (P.inv_mem (cc i).2) hTS)
              calc ‖(cc i : M)‖ = ‖(cc i : M)‖ * 1 := (mul_one _).symm
                _ ≤ _ := mul_le_mul_of_nonneg_left this (norm_nonneg _)
          have hTle : ‖T‖ ≤ ‖T + (cc i : M) * w i‖ := by
            calc ‖T‖ = ‖(T + (cc i : M) * w i) + -((cc i : M) * w i)‖ := by
                  rw [add_neg_cancel_right]
              _ ≤ max ‖T + (cc i : M) * w i‖ ‖-((cc i : M) * w i)‖ :=
                  IsUltrametricDist.norm_add_le_max _ _
              _ ≤ _ := max_le le_rfl (by rw [norm_neg, norm_mul, hnorm i, mul_one]; exact hci)
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · exact (ihk j hj).trans hTle
          · have : j = i := Fin.ext (hj.trans hi.symm)
            rw [this]
            exact hci
        · have hjk : (j : ℕ) < k := lt_of_lt_of_le j.2 (not_lt.mp hkN)
          have : (∑ l : Fin N, if (l : ℕ) < k + 1 then (cc l : M) * w l else 0) =
              ∑ l : Fin N, if (l : ℕ) < k then (cc l : M) * w l else 0 := by
            refine Finset.sum_congr rfl fun l _ => ?_
            have h1 : (l : ℕ) < k := lt_of_lt_of_le l.2 (not_lt.mp hkN)
            simp [h1, Nat.lt_succ_of_lt h1]
          rw [this]
          exact ihk j hjk
    have := hT N j j.2
    simpa [Fin.is_lt] using this

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
