import Mathlib
open Polynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.FarPrimitiveElement

section
variable {k : Type*} [Field k] (v : Valuation k ℝ≥0)

theorem exists_far [IsAlgClosed k] {ι : Type*} [Fintype ι] (β : ι → k) (hβ : ∀ i, v (β i) ≤ 1) :
    ∃ lam : k, v lam ≤ 1 ∧ ∀ i, v (lam - β i) = 1 := by
  classical
  set Q : k[X] := X * ∏ i, (X - C (β i)) with hQ
  have hmon : Q.Monic := (monic_X).mul (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _)
  have hQd : Q.natDegree = Fintype.card ι + 1 := by
    rw [hQ, (monic_X).natDegree_mul (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _),
      natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp [add_comm]
  have h1 : (1 : k[X]).degree < Q.degree := by
    rw [degree_one, degree_eq_natDegree hmon.ne_zero, hQd]
    exact_mod_cast Nat.succ_pos _
  have hPd : (Q - 1).degree ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt h1, degree_eq_natDegree hmon.ne_zero, hQd]
    exact_mod_cast Nat.succ_ne_zero (Fintype.card ι)
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root (Q - 1) hPd
  have hprod : lam * ∏ i, (lam - β i) = 1 := by
    have h := hlam
    simp only [IsRoot.def, hQ, eval_sub, eval_mul, eval_X, eval_prod, eval_C, eval_one] at h
    exact sub_eq_zero.1 h
  have hv : v lam * ∏ i, v (lam - β i) = 1 := by
    rw [← map_prod, ← map_mul, hprod, map_one]
  have hlam1 : v lam ≤ 1 := by
    by_contra hc
    push Not at hc
    have hge : ∀ i, v lam ≤ v (lam - β i) := by
      intro i
      have h2 : lam = (lam - β i) + β i := by ring
      have h3 := v.map_add (lam - β i) (β i)
      rw [← h2] at h3
      rcases le_max_iff.1 h3 with h4 | h4
      · exact h4
      · exact absurd (h4.trans (hβ i)) (not_le.2 hc)
    have h5 : 1 ≤ ∏ i, v (lam - β i) :=
      Finset.one_le_prod' fun i _ => hc.le.trans (hge i)
    have h6 : v lam ≤ v lam * ∏ i, v (lam - β i) := by
      calc v lam = v lam * 1 := (mul_one _).symm
        _ ≤ v lam * ∏ i, v (lam - β i) := mul_le_mul_of_nonneg_left h5 zero_le
    rw [hv] at h6
    exact absurd h6 (not_le.2 hc)
  have hle : ∀ i, v (lam - β i) ≤ 1 := fun i =>
    (v.map_sub lam (β i)).trans (max_le hlam1 (hβ i))
  refine ⟨lam, hlam1, fun i => le_antisymm (hle i) ?_⟩
  by_contra hc
  push Not at hc
  have hP1 : ∏ j ∈ Finset.univ.erase i, v (lam - β j) ≤ 1 :=
    Finset.prod_le_one' fun j _ => hle j
  have h7 : ∏ j, v (lam - β j) < 1 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    calc v (lam - β i) * ∏ j ∈ Finset.univ.erase i, v (lam - β j) ≤ v (lam - β i) * 1 :=
          mul_le_mul_of_nonneg_left hP1 zero_le
      _ < 1 := by rw [mul_one]; exact hc
  have h8 : v lam * ∏ j, v (lam - β j) < 1 :=
    calc v lam * ∏ j, v (lam - β j) ≤ 1 * ∏ j, v (lam - β j) :=
          mul_le_mul_of_nonneg_right hlam1 zero_le
      _ < 1 := by rw [one_mul]; exact h7
  rw [hv] at h8
  exact lt_irrefl _ h8

theorem exists_avoid [IsAlgClosed k] {ι : Type*} [Finite ι] (S : ι → Set k)
    (hS : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, v a ≤ 1 → v b ≤ 1 → v (a - b) < 1) :
    ∃ lam : k, v lam ≤ 1 ∧ ∀ i, lam ∉ S i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let β : ι → k := fun i => if h : ∃ b ∈ S i, v b ≤ 1 then h.choose else 0
  have hβ : ∀ i, v (β i) ≤ 1 := by
    intro i
    by_cases h : ∃ b ∈ S i, v b ≤ 1
    · simp only [β, dif_pos h]
      exact h.choose_spec.2
    · simp only [β, dif_neg h, map_zero]
      exact zero_le
  obtain ⟨lam, hl1, hl⟩ := exists_far v β hβ
  refine ⟨lam, hl1, fun i hi => ?_⟩
  have h : ∃ b ∈ S i, v b ≤ 1 := ⟨lam, hi, hl1⟩
  have hb : β i ∈ S i ∧ v (β i) ≤ 1 := by
    simp only [β, dif_pos h]
    exact h.choose_spec
  have := hS i lam hi (β i) hb.1 hl1 hb.2
  rw [hl i] at this
  exact lt_irrefl _ this

end

section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem bad_of_close (r : ℝ≥0) (A B : Ω) (h : r ≤ w A ∨ r ≤ w B) (a b : k)
    (ha : w (A + algebraMap k Ω a * B) < r) (hb : w (A + algebraMap k Ω b * B) < r)
    (ha1 : w (algebraMap k Ω a) ≤ 1) :
    w (algebraMap k Ω (a - b)) < 1 := by
  have h1 : algebraMap k Ω (a - b) * B =
      (A + algebraMap k Ω a * B) - (A + algebraMap k Ω b * B) := by
    rw [map_sub]; ring
  have h2 : w (algebraMap k Ω (a - b) * B) < r := by
    rw [h1]; exact lt_of_le_of_lt (w.map_sub _ _) (max_lt ha hb)
  rw [w.map_mul] at h2
  by_cases hB : r ≤ w B
  · by_contra hc
    push Not at hc
    have h3 : 1 * w B ≤ w (algebraMap k Ω (a - b)) * w B := mul_le_mul_of_nonneg_right hc zero_le
    rw [one_mul] at h3
    exact absurd (lt_of_le_of_lt (hB.trans h3) h2) (lt_irrefl _)
  · push Not at hB
    have hA : r ≤ w A := h.resolve_right (not_le.2 hB)
    have h4 : A = (A + algebraMap k Ω a * B) - algebraMap k Ω a * B := by ring
    have h5 : w (algebraMap k Ω a * B) < r := by
      rw [w.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ha1) hB
    have h6 : w A < r := by
      rw [h4]; exact lt_of_le_of_lt (w.map_sub _ _) (max_lt ha h5)
    exact absurd hA (not_le.2 h6)

theorem bad_zero (A B : Ω) (h : A ≠ 0 ∨ B ≠ 0) (a b : k)
    (ha : A + algebraMap k Ω a * B = 0) (hb : A + algebraMap k Ω b * B = 0) : a = b := by
  by_contra hne
  have hd : algebraMap k Ω (a - b) ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 hne)
  have hB : B = 0 := by
    have h1 : algebraMap k Ω (a - b) * B = 0 := by
      rw [map_sub]; linear_combination ha - hb
    exact (mul_eq_zero.1 h1).resolve_left hd
  have hA : A = 0 := by simpa [hB] using ha
  rcases h with h | h
  · exact h hA
  · exact h hB

end

section
universe u
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem comp_pair {E L : Type*} [Field E] [Field L] [Algebra E L] [Algebra E Ω] (φ : L →ₐ[E] Ω)
    (a b : L) (P : MvPolynomial (Fin 2) E) :
    φ (MvPolynomial.aeval ![a, b] P) = MvPolynomial.aeval ![φ a, φ b] P := by
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  ext i
  fin_cases i <;> rfl

theorem exists_far_of_exists_avoid {E : Type u} [Field E] [Algebra k E] [Algebra E Ω] [IsScalarTower k E Ω]
    [IsAlgClosed Ω] [IsAlgClosed k] (u v : Ω) (ρ : ℝ≥0)
    (hu : IsSeparable E u) (hv : IsSeparable E v)
    (hyp : ∀ u' v' : Ω, (∀ P : MvPolynomial (Fin 2) E, MvPolynomial.aeval ![u, v] P = 0 →
        MvPolynomial.aeval ![u', v'] P = 0) → w (u' - u) < ρ → w (v' - v) < ρ → u' = u ∧ v' = v) :
    ∃ (lam : k), w (algebraMap k Ω lam) ≤ 1 ∧ ∃ (m : E[X]), aeval (u + algebraMap k Ω lam * v) m = 0 ∧
      aeval (u + algebraMap k Ω lam * v) (derivative m) ≠ 0 ∧
      (∀ b : Ω, aeval b m = 0 → b ≠ u + algebraMap k Ω lam * v →
        ρ ≤ w (b - (u + algebraMap k Ω lam * v))) ∧
      u ∈ adjoin E {u + algebraMap k Ω lam * v} ∧ v ∈ adjoin E {u + algebraMap k Ω lam * v} := by
  classical
  let L : IntermediateField E Ω := adjoin E {u, v}
  have : FiniteDimensional E L := finiteDimensional_adjoin (by
    intro x hx
    rcases hx with rfl | rfl
    · exact hu.isIntegral
    · exact hv.isIntegral)
  have : Algebra.IsSeparable E L := isSeparable_adjoin_pair_of_isSeparable E Ω hu hv
  have hA : ∀ x : L, ((minpoly E x).map (algebraMap E Ω)).Splits := fun x => IsAlgClosed.splits _
  let uL : L := ⟨u, subset_adjoin _ _ (by simp)⟩
  let vL : L := ⟨v, subset_adjoin _ _ (by simp)⟩
  have hext : ∀ φ ψ : L →ₐ[E] Ω, φ uL = ψ uL → φ vL = ψ vL → φ = ψ := by
    intro φ ψ h1 h2
    refine algHom_ext_of_eq_adjoin E (s := {u, v}) rfl ?_
    intro x hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hrel : ∀ (φ : L →ₐ[E] Ω) (P : MvPolynomial (Fin 2) E), MvPolynomial.aeval ![u, v] P = 0 →
      MvPolynomial.aeval ![φ uL, φ vL] P = 0 := by
    intro φ P hP
    have h1 : MvPolynomial.aeval ![uL, vL] P = 0 := by
      exact Subtype.ext ((comp_pair L.val uL vL P).trans hP)
    rw [← comp_pair, h1, map_zero]
  have : Finite (L →ₐ[E] Ω) := inferInstance
  let S : ((L →ₐ[E] Ω) × (L →ₐ[E] Ω)) ⊕ (L →ₐ[E] Ω) → Set k := fun i => match i with
    | Sum.inl q => {lam | q.1 ≠ q.2 ∧
        (q.1 uL - q.2 uL) + algebraMap k Ω lam * (q.1 vL - q.2 vL) = 0}
    | Sum.inr φ => {lam | φ ≠ L.val ∧ w ((φ uL - u) + algebraMap k Ω lam * (φ vL - v)) < ρ}
  have hS : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, (w.comap (algebraMap k Ω)) a ≤ 1 →
      (w.comap (algebraMap k Ω)) b ≤ 1 → (w.comap (algebraMap k Ω)) (a - b) < 1 := by
    rintro (q | φ) a ha b hb ha1 _
    · have h0 : q.1 uL - q.2 uL ≠ 0 ∨ q.1 vL - q.2 vL ≠ 0 := by
        by_contra hc
        push Not at hc
        exact ha.1 (hext _ _ (sub_eq_zero.1 hc.1) (sub_eq_zero.1 hc.2))
      rw [bad_zero (k := k) _ _ h0 a b ha.2 hb.2, sub_self, map_zero]
      exact zero_lt_one
    · have h0 : ρ ≤ w (φ uL - u) ∨ ρ ≤ w (φ vL - v) := by
        by_contra hc
        push Not at hc
        obtain ⟨h1, h2⟩ := hyp _ _ (hrel φ) hc.1 hc.2
        exact ha.1 (hext _ _ h1 h2)
      rw [Valuation.comap_apply] at ha1 ⊢
      exact bad_of_close ρ _ _ h0 a b ha.2 hb.2 ha1
  obtain ⟨lam, hl1, hlam⟩ := exists_avoid (w.comap (algebraMap k Ω)) S hS
  rw [Valuation.comap_apply] at hl1
  refine ⟨lam, hl1, ?_⟩
  let lE : E := algebraMap k E lam
  have hlE : algebraMap E Ω lE = algebraMap k Ω lam := (IsScalarTower.algebraMap_apply k E Ω lam).symm
  let c : L := uL + lE • vL
  have hφc : ∀ φ : L →ₐ[E] Ω, φ c = φ uL + algebraMap k Ω lam * φ vL := by
    intro φ
    show φ (uL + lE • vL) = _
    rw [map_add, map_smul, Algebra.smul_def, hlE]
  have hcΩ : (c : Ω) = u + algebraMap k Ω lam * v := hφc L.val
  have hinj : Function.Injective fun φ : L →ₐ[E] Ω => φ c := by
    intro φ ψ h
    by_contra hne
    apply hlam (Sum.inl (φ, ψ))
    refine ⟨hne, ?_⟩
    have h' : φ c = ψ c := h
    rw [hφc, hφc] at h'
    linear_combination h'
  have htop : adjoin E {c} = ⊤ := (Field.primitive_element_iff_algHom_eq_of_eval' E Ω hA c).2 hinj
  have hmem : ∀ x : L, (x : Ω) ∈ adjoin E {(c : Ω)} := by
    intro x
    have hle : adjoin E {c} ≤ (adjoin E {(c : Ω)}).comap L.val := by
      rw [adjoin_le_iff]
      rintro _ rfl
      exact subset_adjoin _ _ rfl
    have hx : x ∈ adjoin E {c} := by rw [htop]; trivial
    exact hle hx
  refine ⟨minpoly E c, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcΩ]
    exact (aeval_algHom_apply L.val c (minpoly E c)).trans (by simp)
  · rw [← hcΩ]
    have h1 : aeval c (derivative (minpoly E c)) ≠ 0 :=
      (Algebra.IsSeparable.isSeparable E c).aeval_derivative_ne_zero (minpoly.aeval _ _)
    intro h2
    apply h1
    apply L.val.injective
    rw [map_zero, ← h2]
    exact (aeval_algHom_apply L.val c _).symm
  · intro b hb hne
    have hroot : b ∈ (minpoly E c).rootSet Ω := by
      rw [mem_rootSet]
      exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral c), hb⟩
    rw [← (Algebra.IsAlgebraic.of_finite E L).range_eval_eq_rootSet_minpoly_of_splits Ω hA c] at hroot
    obtain ⟨φ, rfl⟩ := hroot
    have hφ : φ ≠ L.val := by
      rintro rfl
      exact hne hcΩ
    by_contra hc
    apply hlam (Sum.inr φ)
    refine ⟨hφ, ?_⟩
    rw [not_le] at hc
    convert hc using 2
    simp only [hφc]
    ring
  · rw [← hcΩ]; exact hmem uL
  · rw [← hcΩ]; exact hmem vL

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.FarPrimitiveElement
