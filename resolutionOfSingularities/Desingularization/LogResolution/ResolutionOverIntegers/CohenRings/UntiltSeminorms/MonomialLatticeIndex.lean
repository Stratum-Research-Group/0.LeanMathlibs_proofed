import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.SimplicialStrata
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.MonomialLatticeIndex
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice
open Desingularization.CommutativeAlgebraAndCones.RationalCones (StarSubdivisionIndexLt ExistsNonzeroBoxPoint)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (LocalToricStructure)
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {π₀ : IdealSheaf k K}
  {mt : ℕ} {τ : Fin mt → k}

theorem index_monomialLattice_lt_of_dominates (hB : ChartAxioms k) (hI : IdealSheafProperties k) (hL : LocalToricStructure k τ) (hS : Desingularization.CommutativeAlgebraAndCones.RationalCones.StarSubdivisionIndexLt) {V W : PointSpace k K}
    (hG : IsGoodLogSetting X π₀ V) (hGW : IsGoodLogSetting X π₀ W)
    (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) {η : Subalgebra k K} (w : components V (pullback X π₀) η → ℚ)
    (hw0 : ∀ ξ, 0 < w ξ) (hw1 : ∀ ξ, w ξ < 1) {R R' : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η)
    (hSR : IsSimplicial V (pullback X π₀) R) (hR' : R' ∈ W) (hd : Dominates R' R)
    (hmono : ∀ m' ∈ boundaryMonoid (pullback X π₀) R', ∃ m₁ ∈ boundaryMonoid (pullback X π₀) R, ∃ m₂ ∈ boundaryMonoid (pullback X π₀) R,
      IsUnitIn R' (m' * m₂ / m₁))
    {ρ : Subalgebra k K} (hRρ : R ≤ ρ) (hnot : ¬ components V (pullback X π₀) η ⊆ components V (pullback X π₀) ρ)
    {ξ' : Subalgebra k K} {c : ℕ} (hc : 0 < c) (hcomps : components W (pullback X π₀) R' = insert ξ' (components V (pullback X π₀) ρ))
    (hord : ∀ m ∈ boundaryMonoid (pullback X π₀) R, (c : ℚ) * (ord (pullback X π₀) ξ' m : ℚ) = weightedOrderSum V (pullback X π₀) η w m) :
    (monomialLattice W (pullback X π₀) R').FiniteIndex ∧ (monomialLattice W (pullback X π₀) R').index < (monomialLattice V (pullback X π₀) R).index := by
  classical
  letI : Fintype (components V (pullback X π₀) R) := (hL.fin K X π₀ V hG hτ R hR).fintype
  letI : Fintype (components W (pullback X π₀) R') := (hL.fin K X π₀ W hGW hτ R' hR').fintype
  have hsubη : components V (pullback X π₀) η ⊆ components V (pullback X π₀) R := fun ξ h => ⟨h.1, hRη.trans h.2.1, h.2.2⟩
  obtain ⟨i0, hi0, hi0ρ⟩ := Set.not_subset.1 hnot
  let iC : components V (pullback X π₀) R := ⟨i0, hsubη hi0⟩
  let v : components V (pullback X π₀) R → ℚ := fun j => extendWeightByZero w j / c
  let o : components W (pullback X π₀) R' := ⟨ξ', by rw [hcomps]; exact Set.mem_insert _ _⟩
  have hρmem : ∀ ξ : components W (pullback X π₀) R', ξ ≠ o → ξ.1 ∈ components V (pullback X π₀) ρ := by
    intro ξ hξ
    have h : ξ.1 ∈ insert ξ' (components V (pullback X π₀) ρ) := by rw [← hcomps]; exact ξ.2
    rcases h with h | h
    · exact absurd (Subtype.ext h) hξ
    · exact h
  have hmemR : ∀ ξ : components W (pullback X π₀) R', ξ ≠ o → ξ.1 ∈ components V (pullback X π₀) R := by
    intro ξ hξ
    have h := hρmem ξ hξ
    exact ⟨h.1, hRρ.trans h.2.1, h.2.2⟩
  let g : components W (pullback X π₀) R' → components V (pullback X π₀) R :=
    fun ξ => if h : ξ.1 ∈ components V (pullback X π₀) R then ⟨ξ.1, h⟩ else iC
  have hgval : ∀ ξ, ξ ≠ o → (g ξ).1 = ξ.1 := by
    intro ξ hξ; simp [g, hmemR ξ hξ]
  let Φ : components W (pullback X π₀) R' → components V (pullback X π₀) R → ℚ :=
    fun ξ => if ξ = o then v else Pi.single (g ξ) 1
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hphi : ∀ m ∈ boundaryMonoid (pullback X π₀) R, ∀ ξ,
      (ord (pullback X π₀) ξ.1 m : ℚ) = ∑ j, Φ ξ j * (ord (pullback X π₀) j.1 m : ℚ) := by
    intro m hm ξ
    by_cases hξ : ξ = o
    · subst hξ
      simp only [Φ, if_true, v]
      have h1 := hord m hm
      rw [weightedOrderSum_eq_sum_extendWeightByZero (W := V) (R := R) hsubη] at h1
      have e : ∑ x : components V (pullback X π₀) R, extendWeightByZero w x / (c : ℚ) * (ord (pullback X π₀) x.1 m : ℚ) =
          (∑ x : components V (pullback X π₀) R, extendWeightByZero w x * (ord (pullback X π₀) x.1 m : ℚ)) / c := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x _; ring
      rw [e, ← h1, mul_div_cancel_left₀ _ hcq]
    · simp only [Φ, hξ, if_false, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [hgval ξ hξ]
  have hLR' : IsLocalSubalgebra R' := VarietyProperties.isLocalSubalgebra_of_mem hB hGW.2.2.1 hR'
  have hdecomp : ∀ m' ∈ boundaryMonoid (pullback X π₀) R', ∃ m₁ ∈ boundaryMonoid (pullback X π₀) R, ∃ m₂ ∈ boundaryMonoid (pullback X π₀) R,
      ∀ ξ : components W (pullback X π₀) R',
        ord (pullback X π₀) ξ.1 m' = ord (pullback X π₀) ξ.1 m₁ - ord (pullback X π₀) ξ.1 m₂ := by
    intro m' hm'
    obtain ⟨m₁, h₁, m₂, h₂, hu⟩ := hmono m' hm'
    refine ⟨m₁, h₁, m₂, h₂, fun ξ => ?_⟩
    have hP := isChartPoint_of_mem hGW.2.2.1 ξ.2.1
    have hC := ξ.2.2.2
    have h₁' := mem_boundaryMonoid_of_le hI hGW hR' ξ.2.1 ξ.2.2.1 (mem_boundaryMonoid_of_dominates hB hI hG hR hLR' hd h₁)
    have h₂' := mem_boundaryMonoid_of_le hI hGW hR' ξ.2.1 ξ.2.2.1 (mem_boundaryMonoid_of_dominates hB hI hG hR hLR' hd h₂)
    have e : m' * m₂ / m₁ * (m₁ / m₂) = m' := by
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h₁.2.1 h₂.2.1)]; ring
    have e2 : ord (pullback X π₀) ξ.1 m' = ord (pullback X π₀) ξ.1 (m' * m₂ / m₁ * (m₁ / m₂)) := by rw [e]
    rw [e2, ord_isUnitIn_mul hL hP hC (isUnitIn_mono ξ.2.2.1 hu), ord_div hL hP hC h₁' h₂']
  have hback : ∀ l ∈ monomialLattice V (pullback X π₀) R, ∃ μ' ∈ monomialLattice W (pullback X π₀) R',
      ∀ ξ, (μ' ξ : ℚ) = ∑ j, Φ ξ j * (l j : ℚ) := by
    intro l hl
    induction hl using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      exact ⟨tropicalization W (pullback X π₀) R' m,
        AddSubgroup.subset_closure ⟨m, mem_boundaryMonoid_of_dominates hB hI hG hR hLR' hd hm, rfl⟩,
        fun ξ => hphi m hm ξ⟩
    | zero => exact ⟨0, zero_mem _, fun ξ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨l₁, hl₁, e₁⟩ := hx
      obtain ⟨l₂, hl₂, e₂⟩ := hy
      exact ⟨l₁ + l₂, add_mem hl₁ hl₂, fun ξ => by rw [sum_mul_intCast_add, ← e₁ ξ, ← e₂ ξ]; simp⟩
    | neg x _ hx =>
      obtain ⟨l, hl, e⟩ := hx
      exact ⟨-l, neg_mem hl, fun ξ => by rw [sum_mul_intCast_neg, ← e ξ]; simp⟩
  have key := finiteIndex_and_index_lt_of_starSubdivision hS (monomialLattice V (pullback X π₀) R) (monomialLattice W (pullback X π₀) R') Φ o g v iC hSR ?_
    (by simp [Φ]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact key
  · intro μ
    constructor
    · intro hμ
      induction hμ using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨m', hm', rfl⟩ := hx
        obtain ⟨m₁, h₁, m₂, h₂, he⟩ := hdecomp m' hm'
        refine ⟨tropicalization V (pullback X π₀) R m₁ - tropicalization V (pullback X π₀) R m₂,
          AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨m₁, h₁, rfl⟩)
            (AddSubgroup.subset_closure ⟨m₂, h₂, rfl⟩),
          fun ξ => ?_⟩
        rw [sum_mul_intCast_sub]
        have a1 := hphi m₁ h₁ ξ
        have a2 := hphi m₂ h₂ ξ
        simp only [tropicalization] at a1 a2 ⊢
        rw [← a1, ← a2, he ξ]; push_cast; ring
      | zero => exact ⟨0, zero_mem _, fun ξ => by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨l₁, hl₁, e₁⟩ := hx
        obtain ⟨l₂, hl₂, e₂⟩ := hy
        exact ⟨l₁ + l₂, add_mem hl₁ hl₂, fun ξ => by rw [sum_mul_intCast_add, ← e₁ ξ, ← e₂ ξ]; simp⟩
      | neg x _ hx =>
        obtain ⟨l, hl, e⟩ := hx
        exact ⟨-l, neg_mem hl, fun ξ => by rw [sum_mul_intCast_neg, ← e ξ]; simp⟩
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
    unfold extendWeightByZero; split_ifs
    · exact (hw0 _).le
    · exact le_rfl
  · refine exists_int_weightedSum_eq_of_mem_closure v _ (fun s hs => ?_)
    obtain ⟨m, hm, rfl⟩ := hs
    refine ⟨ord (pullback X π₀) ξ' m, ?_⟩
    have := hphi m hm o
    simp only [Φ, if_true] at this
    exact this.symm
  · intro j
    have h0 : 0 ≤ extendWeightByZero w j := by
      unfold extendWeightByZero; split_ifs
      · exact (hw0 _).le
      · exact le_rfl
    have h1 : extendWeightByZero w j < 1 := by
      unfold extendWeightByZero; split_ifs
      · exact hw1 _
      · exact one_pos
    exact lt_of_le_of_lt (div_le_self h0 (Nat.one_le_cast.2 hc)) h1
  · have : extendWeightByZero w iC = w ⟨i0, hi0⟩ := by simp [extendWeightByZero, iC, hi0]
    show 0 < extendWeightByZero w iC / c
    rw [this]; exact div_pos (hw0 _) (by exact_mod_cast hc)
  · intro ξ hξ h
    apply hi0ρ
    have := congrArg Subtype.val h
    rw [hgval ξ hξ] at this
    rw [← show ξ.1 = i0 from this]; exact hρmem ξ hξ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.MonomialLatticeIndex
