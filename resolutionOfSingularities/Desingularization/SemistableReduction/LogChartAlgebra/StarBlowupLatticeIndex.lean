import Desingularization.SemistableReduction.LogChartAlgebra.OrderLatticeMultiplicity
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}

theorem sum_mul_cast_sub {C C' : Type u} [Fintype C] (Φ : C' → C → ℚ) (ξ : C') (a b : C → ℤ) :
    ∑ j, Φ ξ j * (((a - b) j : ℤ) : ℚ) = ∑ j, Φ ξ j * (a j : ℚ) - ∑ j, Φ ξ j * (b j : ℚ) := by
  simp [mul_sub, Finset.sum_sub_distrib]

theorem sum_mul_cast_add {C C' : Type u} [Fintype C] (Φ : C' → C → ℚ) (ξ : C') (a b : C → ℤ) :
    ∑ j, Φ ξ j * (((a + b) j : ℤ) : ℚ) = ∑ j, Φ ξ j * (a j : ℚ) + ∑ j, Φ ξ j * (b j : ℚ) := by
  simp [mul_add, Finset.sum_add_distrib]

theorem sum_mul_cast_neg {C C' : Type u} [Fintype C] (Φ : C' → C → ℚ) (ξ : C') (a : C → ℤ) :
    ∑ j, Φ ξ j * (((-a) j : ℤ) : ℚ) = - ∑ j, Φ ξ j * (a j : ℚ) := by
  simp [Finset.sum_neg_distrib]

theorem monomialLattice_index_lt_of_star_blowup_point (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hL : LocalToricStructure k) (hS : Desingularization.CommutativeAlgebraAndCones.RationalCones.StarSubdivisionIndexLt) {V W : Desingularization.LogRegularModels.Model k K}
    (hG : IsGoodModelOver X π₀ V) (hGW : IsGoodModelOver X π₀ W) {η : Subalgebra k K} (w : components V (Desingularization.LogRegularModels.pullback X π₀) η → ℚ)
    (hw0 : ∀ ξ, 0 < w ξ) (hw1 : ∀ ξ, w ξ < 1) {R R' : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η)
    (hSR : IsSimplicial V (Desingularization.LogRegularModels.pullback X π₀) R) (hR' : R' ∈ W) (hd : Desingularization.LogRegularModels.Dominates R' R)
    (hmono : ∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R', ∃ m₁ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, ∃ m₂ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R,
      Desingularization.LogRegularModels.IsUnitIn R' (m' * m₂ / m₁))
    {ρ : Subalgebra k K} (hRρ : R ≤ ρ) (hnot : ¬ components V (Desingularization.LogRegularModels.pullback X π₀) η ⊆ components V (Desingularization.LogRegularModels.pullback X π₀) ρ)
    {ξ' : Subalgebra k K} {c : ℕ} (hc : 0 < c) (hcomps : components W (Desingularization.LogRegularModels.pullback X π₀) R' = insert ξ' (components V (Desingularization.LogRegularModels.pullback X π₀) ρ))
    (hord : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, (c : ℚ) * (ord (Desingularization.LogRegularModels.pullback X π₀) ξ' m : ℚ) = weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w m) :
    (monomialLattice W (Desingularization.LogRegularModels.pullback X π₀) R').FiniteIndex ∧ (monomialLattice W (Desingularization.LogRegularModels.pullback X π₀) R').index < (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R).index := by
  classical
  letI : Fintype (components V (Desingularization.LogRegularModels.pullback X π₀) R) := (hL.fin K X π₀ V hG R hR).fintype
  letI : Fintype (components W (Desingularization.LogRegularModels.pullback X π₀) R') := (hL.fin K X π₀ W hGW R' hR').fintype
  have hsubη : components V (Desingularization.LogRegularModels.pullback X π₀) η ⊆ components V (Desingularization.LogRegularModels.pullback X π₀) R := fun ξ h => ⟨h.1, hRη.trans h.2.1, h.2.2⟩
  obtain ⟨i0, hi0, hi0ρ⟩ := Set.not_subset.1 hnot
  let iC : components V (Desingularization.LogRegularModels.pullback X π₀) R := ⟨i0, hsubη hi0⟩
  let v : components V (Desingularization.LogRegularModels.pullback X π₀) R → ℚ := fun j => extendWeightsByZero w j / c
  let o : components W (Desingularization.LogRegularModels.pullback X π₀) R' := ⟨ξ', by rw [hcomps]; exact Set.mem_insert _ _⟩
  have hρmem : ∀ ξ : components W (Desingularization.LogRegularModels.pullback X π₀) R', ξ ≠ o → ξ.1 ∈ components V (Desingularization.LogRegularModels.pullback X π₀) ρ := by
    intro ξ hξ
    have h : ξ.1 ∈ insert ξ' (components V (Desingularization.LogRegularModels.pullback X π₀) ρ) := by rw [← hcomps]; exact ξ.2
    rcases h with h | h
    · exact absurd (Subtype.ext h) hξ
    · exact h
  have hmemR : ∀ ξ : components W (Desingularization.LogRegularModels.pullback X π₀) R', ξ ≠ o → ξ.1 ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R := by
    intro ξ hξ
    have h := hρmem ξ hξ
    exact ⟨h.1, hRρ.trans h.2.1, h.2.2⟩
  let g : components W (Desingularization.LogRegularModels.pullback X π₀) R' → components V (Desingularization.LogRegularModels.pullback X π₀) R := fun ξ => if h : ξ.1 ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R then ⟨ξ.1, h⟩ else iC
  have hgval : ∀ ξ, ξ ≠ o → (g ξ).1 = ξ.1 := by
    intro ξ hξ; simp [g, hmemR ξ hξ]
  let Φ : components W (Desingularization.LogRegularModels.pullback X π₀) R' → components V (Desingularization.LogRegularModels.pullback X π₀) R → ℚ := fun ξ => if ξ = o then v else Pi.single (g ξ) 1
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hphi : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, ∀ ξ, (ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 m : ℚ) = ∑ j, Φ ξ j * (ord (Desingularization.LogRegularModels.pullback X π₀) j.1 m : ℚ) := by
    intro m hm ξ
    by_cases hξ : ξ = o
    · subst hξ
      simp only [Φ, if_true, v]
      have h1 := hord m hm
      rw [weightedOrderSum_eq_sum_extendWeightsByZero (W := V) (R := R) hsubη] at h1
      have e : ∑ x : components V (Desingularization.LogRegularModels.pullback X π₀) R, extendWeightsByZero w x / (c : ℚ) * (ord (Desingularization.LogRegularModels.pullback X π₀) x.1 m : ℚ) =
          (∑ x : components V (Desingularization.LogRegularModels.pullback X π₀) R, extendWeightsByZero w x * (ord (Desingularization.LogRegularModels.pullback X π₀) x.1 m : ℚ)) / c := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x _; ring
      rw [e, ← h1, mul_div_cancel_left₀ _ hcq]
    · simp only [Φ, hξ, if_false, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      rw [hgval ξ hξ]
  have hLR' : IsLocalSubalgebra R' := NormalVarietyProperties.isLocalSubalgebra_of_mem_variety hB hGW.2.2.1 hR'
  have hdecomp : ∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R', ∃ m₁ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, ∃ m₂ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R,
      ∀ ξ : components W (Desingularization.LogRegularModels.pullback X π₀) R', ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 m' = ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 m₁ - ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 m₂ := by
    intro m' hm'
    obtain ⟨m₁, h₁, m₂, h₂, hu⟩ := hmono m' hm'
    refine ⟨m₁, h₁, m₂, h₂, fun ξ => ?_⟩
    have hP := isPoint_of_mem hGW.2.2.1 ξ.2.1
    have hC := ξ.2.2.2
    have h₁' := mem_mono_of_le hI hGW hR' ξ.2.1 ξ.2.2.1 (mem_mono_of_dominates hB hI hG hR hLR' hd h₁)
    have h₂' := mem_mono_of_le hI hGW hR' ξ.2.1 ξ.2.2.1 (mem_mono_of_dominates hB hI hG hR hLR' hd h₂)
    have e : m' * m₂ / m₁ * (m₁ / m₂) = m' := by
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h₁.2.1 h₂.2.1)]; ring
    have e2 : ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 m' = ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 (m' * m₂ / m₁ * (m₁ / m₂)) := by rw [e]
    rw [e2, ord_unit_mul hL hP hC (isUnitIn_of_le ξ.2.2.1 hu), ord_div hL hP hC h₁' h₂']
  have hback : ∀ l ∈ monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R, ∃ μ' ∈ monomialLattice W (Desingularization.LogRegularModels.pullback X π₀) R',
      ∀ ξ, (μ' ξ : ℚ) = ∑ j, Φ ξ j * (l j : ℚ) := by
    intro l hl
    induction hl using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      exact ⟨tropicalization W (Desingularization.LogRegularModels.pullback X π₀) R' m, AddSubgroup.subset_closure ⟨m, mem_mono_of_dominates hB hI hG hR hLR' hd hm, rfl⟩,
        fun ξ => hphi m hm ξ⟩
    | zero => exact ⟨0, zero_mem _, fun ξ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨l₁, hl₁, e₁⟩ := hx
      obtain ⟨l₂, hl₂, e₂⟩ := hy
      exact ⟨l₁ + l₂, add_mem hl₁ hl₂, fun ξ => by rw [sum_mul_cast_add, ← e₁ ξ, ← e₂ ξ]; simp⟩
    | neg x _ hx =>
      obtain ⟨l, hl, e⟩ := hx
      exact ⟨-l, neg_mem hl, fun ξ => by rw [sum_mul_cast_neg, ← e ξ]; simp⟩
  have key := index_lt_of_star_subdivision hS (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R) (monomialLattice W (Desingularization.LogRegularModels.pullback X π₀) R') Φ o g v iC hSR ?_ (by simp [Φ]) ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · exact key
  · intro μ
    constructor
    · intro hμ
      induction hμ using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨m', hm', rfl⟩ := hx
        obtain ⟨m₁, h₁, m₂, h₂, he⟩ := hdecomp m' hm'
        refine ⟨tropicalization V (Desingularization.LogRegularModels.pullback X π₀) R m₁ - tropicalization V (Desingularization.LogRegularModels.pullback X π₀) R m₂,
          AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨m₁, h₁, rfl⟩) (AddSubgroup.subset_closure ⟨m₂, h₂, rfl⟩),
          fun ξ => ?_⟩
        rw [sum_mul_cast_sub]
        have a1 := hphi m₁ h₁ ξ
        have a2 := hphi m₂ h₂ ξ
        simp only [tropicalization] at a1 a2 ⊢
        rw [← a1, ← a2, he ξ]; push_cast; ring
      | zero => exact ⟨0, zero_mem _, fun ξ => by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨l₁, hl₁, e₁⟩ := hx
        obtain ⟨l₂, hl₂, e₂⟩ := hy
        exact ⟨l₁ + l₂, add_mem hl₁ hl₂, fun ξ => by rw [sum_mul_cast_add, ← e₁ ξ, ← e₂ ξ]; simp⟩
      | neg x _ hx =>
        obtain ⟨l, hl, e⟩ := hx
        exact ⟨-l, neg_mem hl, fun ξ => by rw [sum_mul_cast_neg, ← e ξ]; simp⟩
    · rintro ⟨l, hl, hμ⟩
      obtain ⟨μ', hμ', e⟩ := hback l hl
      have : μ = μ' := funext fun ξ => by
        have := (hμ ξ).trans (e ξ).symm
        exact_mod_cast this
      rw [this]; exact hμ'
  · intro ξ hξ; simp [Φ, hξ]
  · intro ξ ξ₂ hξ hξ₂ he
    apply Subtype.ext
    rw [← hgval ξ hξ, ← hgval ξ₂ hξ₂, he]
  · intro j
    apply div_nonneg _ (Nat.cast_nonneg c)
    unfold extendWeightsByZero; split_ifs
    · exact (hw0 _).le
    · exact le_rfl
  · refine forall_mem_closure_weightedSum_int v _ (fun s hs => ?_)
    obtain ⟨m, hm, rfl⟩ := hs
    refine ⟨ord (Desingularization.LogRegularModels.pullback X π₀) ξ' m, ?_⟩
    have := hphi m hm o
    simp only [Φ, if_true] at this
    exact this.symm
  · intro j
    have h0 : 0 ≤ extendWeightsByZero w j := by
      unfold extendWeightsByZero; split_ifs
      · exact (hw0 _).le
      · exact le_rfl
    have h1 : extendWeightsByZero w j < 1 := by
      unfold extendWeightsByZero; split_ifs
      · exact hw1 _
      · exact one_pos
    exact lt_of_le_of_lt (div_le_self h0 (Nat.one_le_cast.2 hc)) h1
  · have : extendWeightsByZero w iC = w ⟨i0, hi0⟩ := by simp [extendWeightsByZero, iC, hi0]
    show 0 < extendWeightsByZero w iC / c
    rw [this]; exact div_pos (hw0 _) (by exact_mod_cast hc)
  · intro ξ hξ h
    apply hi0ρ
    have := congrArg Subtype.val h
    rw [hgval ξ hξ] at this
    rw [← show ξ.1 = i0 from this]; exact hρmem ξ hξ

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices
