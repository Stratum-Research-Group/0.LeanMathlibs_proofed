import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Invariant.SepParamIndependence

noncomputable section

universe u

namespace LargeCharacteristic

namespace Excellent

private theorem jacobianSeriesField_isIntegral {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime]
    (E : Subfield K) {x : K} (hxp : x ^ p ∈ E) : IsIntegral E x := by
  refine ⟨Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hxp⟩ : E),
    Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
  rw [← Polynomial.aeval_def, map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C]
  exact sub_self _

private theorem jacobianSeriesField_relfinrank_insert {K : Type*} [Field K] {p : ℕ}
    [hp : Fact p.Prime] [CharP K p] {E : Subfield K} {x : K} (hxE : x ∉ E) (hxp : x ^ p ∈ E) :
    Subfield.relfinrank E (Subfield.closure (insert x (E : Set K))) = p := by
  have hle : E ≤ Subfield.closure (insert x (E : Set K)) := fun y hy =>
    Subfield.subset_closure (Set.mem_insert_of_mem _ hy)
  rw [Subfield.relfinrank_eq_finrank_of_le hle]
  have hrange : Set.range (algebraMap E K) = (E : Set K) := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact w.2
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
  have heq : Subfield.extendScalars hle = IntermediateField.adjoin E {x} := by
    apply IntermediateField.toSubfield_injective
    rw [Subfield.extendScalars_toSubfield, IntermediateField.adjoin_toSubfield, hrange,
      Set.union_singleton]
  rw [heq]
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hxp⟩ : E)) := by
    apply X_pow_sub_C_irreducible_of_prime hp.out
    intro c hc
    apply hxE
    have h1 : (c : K) ^ p = x ^ p := by
      have := congrArg Subtype.val hc
      simpa using this
    have h2 : (c : K) = x := frobenius_inj K p (by rw [frobenius_def, frobenius_def]; exact h1)
    rw [← h2]
    exact c.2
  have hroot : Polynomial.aeval x (Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hxp⟩ : E)) = 0 := by
    rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C]
    exact sub_self _
  have hmon : (Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hxp⟩ : E)).Monic :=
    Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero
  rw [IntermediateField.adjoin.finrank (jacobianSeriesField_isIntegral E hxp),
    ← minpoly.eq_of_irreducible_of_monic hirr hroot hmon]
  exact Polynomial.natDegree_X_pow_sub_C _

private theorem jacobianSeriesField_closure_insert {K : Type*} [Field K] (E : Subfield K) {N : ℕ}
    (b : Fin N → K) (T : Finset (Fin N)) (j : Fin N) :
    Subfield.closure ((E : Set K) ∪ b '' ↑(insert j T)) =
      Subfield.closure (insert (b j) (Subfield.closure ((E : Set K) ∪ b '' ↑T) : Set K)) := by
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro y (hy | ⟨i, hi, rfl⟩)
    · exact Subfield.subset_closure
        (Set.mem_insert_of_mem _ (Subfield.subset_closure (Or.inl hy)))
    · rw [Finset.coe_insert, Set.mem_insert_iff] at hi
      rcases hi with rfl | hi
      · exact Subfield.subset_closure (Set.mem_insert _ _)
      · exact Subfield.subset_closure
          (Set.mem_insert_of_mem _ (Subfield.subset_closure (Or.inr ⟨i, hi, rfl⟩)))
  · rw [Subfield.closure_le]
    rintro y (rfl | hy)
    · exact Subfield.subset_closure (Or.inr ⟨j, by simp, rfl⟩)
    · have hle : Subfield.closure ((E : Set K) ∪ b '' ↑T) ≤
          Subfield.closure ((E : Set K) ∪ b '' ↑(insert j T)) :=
        Subfield.closure_mono (Set.union_subset_union_right _
          (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert j T))))
      exact hle hy

private theorem jacobianSeriesField_greedy {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]
    [CharP K p] (E : Subfield K) (hE : ∀ x : K, x ^ p ∈ E) {N : ℕ} (b : Fin N → K)
    (S : Finset (Fin N)) :
    ∃ T ⊆ S, Subfield.relfinrank E (Subfield.closure ((E : Set K) ∪ b '' ↑T)) = p ^ T.card ∧
      ∀ j ∈ S, b j ∈ Subfield.closure ((E : Set K) ∪ b '' ↑T) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, subset_rfl, ?_, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    rw [Finset.coe_empty, Set.image_empty, Set.union_empty, Subfield.closure_eq,
      Subfield.relfinrank_self, Finset.card_empty, pow_zero]
  | insert j S hj ih =>
    obtain ⟨T, hTS, hdeg, hmem⟩ := ih
    by_cases hbj : b j ∈ Subfield.closure ((E : Set K) ∪ b '' ↑T)
    · refine ⟨T, hTS.trans (Finset.subset_insert j S), hdeg, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hbj
      · exact hmem i hi
    · have hjT : j ∉ T := fun h => hj (hTS h)
      have hEF : E ≤ Subfield.closure ((E : Set K) ∪ b '' ↑T) := fun y hy =>
        Subfield.subset_closure (Or.inl hy)
      have hFF : Subfield.closure ((E : Set K) ∪ b '' ↑T) ≤ Subfield.closure
          (insert (b j) (Subfield.closure ((E : Set K) ∪ b '' ↑T) : Set K)) := fun y hy =>
        Subfield.subset_closure (Set.mem_insert_of_mem _ hy)
      refine ⟨insert j T, Finset.insert_subset_insert j hTS, ?_, fun i hi => ?_⟩
      · rw [jacobianSeriesField_closure_insert E b T j,
          ← Subfield.relfinrank_mul_relfinrank hEF hFF, hdeg,
          jacobianSeriesField_relfinrank_insert hbj (hEF (hE (b j))),
          Finset.card_insert_of_notMem hjT, pow_succ]
      · rw [jacobianSeriesField_closure_insert E b T j]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Subfield.subset_closure (Set.mem_insert _ _)
        · exact hFF (hmem i hi)

theorem jacobianSeries_field_basis {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p]
    (E : Subfield K) (hE : ∀ x : K, x ^ p ∈ E) {N : ℕ} (b : Fin N → K)
    (hb : Subfield.closure ((E : Set K) ∪ Set.range b) = ⊤) :
    ∃ T : Finset (Fin N), FiniteDimensional E K ∧ Module.finrank E K = p ^ T.card ∧
      ∀ j ∉ T, b j ∈ Algebra.adjoin E (b '' (T : Set (Fin N))) := by
  obtain ⟨T, -, hdeg, hmem⟩ := jacobianSeriesField_greedy E hE b Finset.univ
  have htop : Subfield.closure ((E : Set K) ∪ b '' ↑T) = ⊤ := by
    rw [eq_top_iff, ← hb, Subfield.closure_le]
    rintro y (hy | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hy)
    · exact hmem i (Finset.mem_univ i)
  rw [htop, Subfield.relfinrank_top_right] at hdeg
  have hfin : FiniteDimensional E K :=
    Module.finite_of_finrank_pos (by rw [hdeg]; exact pow_pos (Fact.out : p.Prime).pos _)
  refine ⟨T, hfin, hdeg, fun j _ => ?_⟩
  have hrange : Set.range (algebraMap E K) = (E : Set K) := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact w.2
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
  have halg : ∀ x ∈ b '' (T : Set (Fin N)), IsAlgebraic E x := fun x _ =>
    (jacobianSeriesField_isIntegral E (hE x)).isAlgebraic
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg,
    IntermediateField.mem_toSubalgebra, ← IntermediateField.mem_toSubfield,
    IntermediateField.adjoin_toSubfield, hrange]
  exact hmem j (Finset.mem_univ j)

theorem jacobianSeries_field_degree {p : ℕ} [Fact p.Prime] {K₁ K : Type u} [Field K₁] [Field K]
    [CharP K₁ p] [CharP K p] [Algebra K₁ K] [FiniteDimensional K₁ K] {β : Type u}
    (L : Finset β → Subfield K₁) (hL : ∀ Γ Γ', Γ ⊆ Γ' → L Γ' ≤ L Γ)
    (hint : ∀ z, (∀ Γ, z ∈ L Γ) → ∃ w, w ^ p = z) :
    ∃ Γ, ∀ (E : Subfield K) (c : ℕ), (∀ x : K, x ^ p ∈ E) →
      (∀ z ∈ L Γ, algebraMap K₁ K z ∈ E) → FiniteDimensional (L Γ) K₁ →
        Module.finrank (L Γ) K₁ ≤ c → Module.finrank E K ≤ c := by
  classical
  have hp : p.Prime := Fact.out
  let e := Module.finBasis K₁ K
  have hv : ∀ c : Fin (Module.finrank K₁ K) → K₁, (∀ t, c t ∈ (frobenius K₁ p).fieldRange) →
      ∑ t, c t • (e t) ^ p = 0 → ∀ t, c t = 0 := by
    intro c hc hs t
    have hc' : ∀ t, ∃ w, frobenius K₁ p w = c t := fun t => RingHom.mem_fieldRange.mp (hc t)
    choose w hw using hc'
    have hsum : ∑ t, c t • (e t) ^ p = (∑ t, w t • e t) ^ p := by
      rw [sum_pow_char]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← hw t, frobenius_def, Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow]
    rw [hsum] at hs
    have h0 : ∑ t, w t • e t = 0 := (pow_eq_zero_iff hp.ne_zero).mp hs
    have hwt : w t = 0 := Fintype.linearIndependent_iff.mp e.linearIndependent w h0 t
    rw [← hw t, hwt, map_zero]
  obtain ⟨Γ, hΓ⟩ := sepIndep_exists (K := K₁) (L := K) L (frobenius K₁ p).fieldRange
    (fun Γ Γ' => ⟨Γ ∪ Γ', hL _ _ Finset.subset_union_left, hL _ _ Finset.subset_union_right⟩)
    (fun x hx => by
      obtain ⟨w, hw⟩ := hint x hx
      exact RingHom.mem_fieldRange.mpr ⟨w, by rw [frobenius_def, hw]⟩)
    (fun t => (e t) ^ p) hv
  refine ⟨Γ, fun E c hEp hLE hfin hc => le_trans ?_ hc⟩
  by_cases hEf : FiniteDimensional E K
  swap
  · rw [Module.finrank_of_not_finite hEf]
    exact Nat.zero_le _
  have : Module.Finite (L Γ) K := Module.Finite.trans K₁ K
  let f := Module.finBasis E K
  have hind : LinearIndependent (L Γ)
      (fun q : Fin (Module.finrank K₁ K) × Fin (Module.finrank E K) => (e q.1) ^ p * f q.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg q
    have hg' : ∑ l, (∑ j, algebraMap K₁ K (g (j, l)) * (e j) ^ p) * f l = 0 := by
      refine Eq.trans ?_ hg
      symm
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, ← mul_assoc]
      rfl
    have hμ : ∀ l, ∑ j, algebraMap K₁ K (g (j, l)) * (e j) ^ p ∈ E := fun l =>
      E.sum_mem fun j _ => E.mul_mem (hLE _ (g (j, l)).2) (hEp _)
    have hl : ∀ l, ∑ j, algebraMap K₁ K (g (j, l)) * (e j) ^ p = 0 := by
      intro l
      have h := Fintype.linearIndependent_iff.mp f.linearIndependent
        (fun l => (⟨_, hμ l⟩ : E)) hg' l
      exact congrArg Subtype.val h
    have hq := hΓ (fun j => (g (j, q.2) : K₁)) (fun j => (g (j, q.2)).2)
      (by simpa only [Algebra.smul_def] using hl q.2) q.1
    exact Subtype.ext hq
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ← Module.finrank_mul_finrank (F := L Γ) (K := K₁) (A := K), mul_comm] at hcard
  exact Nat.le_of_mul_le_mul_right hcard Module.finrank_pos

end Excellent

end LargeCharacteristic

end
