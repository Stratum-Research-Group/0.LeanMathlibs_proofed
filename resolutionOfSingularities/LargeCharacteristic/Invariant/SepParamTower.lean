import LargeCharacteristic.Foundations.CoefficientFields

noncomputable section

namespace LargeCharacteristic

private theorem sepTower_relfinrank_insert {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime]
    [CharP K p] {E : Subfield K} {x : K} (hxE : x ∉ E) (hxp : x ^ p ∈ E) :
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
    intro b hb
    apply hxE
    have h1 : (b : K) ^ p = x ^ p := by
      have := congrArg Subtype.val hb
      simpa using this
    have h2 : (b : K) = x := frobenius_inj K p (by rw [frobenius_def, frobenius_def]; exact h1)
    rw [← h2]
    exact b.2
  have hroot : Polynomial.aeval x (Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hxp⟩ : E)) = 0 := by
    rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C]
    exact sub_self _
  have hmon : (Polynomial.X ^ p - Polynomial.C (⟨x ^ p, hxp⟩ : E)).Monic :=
    Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero
  have hint : IsIntegral E x := ⟨_, hmon, by rw [← Polynomial.aeval_def]; exact hroot⟩
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr hroot hmon]
  exact Polynomial.natDegree_X_pow_sub_C _

private theorem sepTower_exists_not_mem {C K : Type*} [CommRing C] [IsDomain C] [Field K]
    [Algebra C K] [IsFractionRing C K] (m : Ideal C) (hm : m ≠ ⊥) (E : Subfield K) (hE : E ≠ ⊤)
    (b : C) : ∃ θ ∈ m, algebraMap C K (b + θ) ∉ E := by
  by_cases hb : algebraMap C K b ∈ E
  · by_contra hcon
    apply hE
    have hθ : ∀ θ ∈ m, algebraMap C K θ ∈ E := fun θ hθm => by
      by_contra hθE
      apply hcon
      refine ⟨θ, hθm, fun h => hθE ?_⟩
      have := E.sub_mem h hb
      rwa [map_add, add_sub_cancel_left] at this
    obtain ⟨t, htm, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
    have htK : algebraMap C K t ≠ 0 := fun h =>
      ht0 (IsFractionRing.injective C K (by rw [h, map_zero]))
    have hall : ∀ a : C, algebraMap C K a ∈ E := fun a => by
      have h1 : algebraMap C K a = algebraMap C K (a * t) / algebraMap C K t := by
        rw [map_mul, mul_div_assoc, div_self htK, mul_one]
      rw [h1]
      exact E.div_mem (hθ _ (m.mul_mem_left a htm)) (hθ t htm)
    rw [eq_top_iff]
    intro y _
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors C) y
    show IsLocalization.mk' K a s ∈ E
    rw [IsFractionRing.mk'_eq_div]
    exact E.div_mem (hall a) (hall (s : C))
  · exact ⟨0, m.zero_mem, by rwa [add_zero]⟩

theorem sepTower_exists {C K : Type*} [CommRing C] [IsDomain C] [Field K] [Algebra C K]
    [IsFractionRing C K] {p : ℕ} [Fact p.Prime] [CharP K p] (m : Ideal C) (hm : m ≠ ⊥)
    (M : Subfield K) (hMp : ∀ x : K, x ^ p ∈ M) {s : ℕ} [FiniteDimensional M K]
    (hdeg : Module.finrank M K ≤ p ^ (s + 1)) (b : Fin s → C) :
    ∃ z ∈ m, z ≠ 0 ∧ ∃ θ : Fin s → C, (∀ i, θ i ∈ m) ∧
      Subfield.closure ((M : Set K) ∪
        insert (algebraMap C K z) (Set.range fun i => algebraMap C K (b i + θ i))) = ⊤ := by
  classical
  have hfin : 0 < Module.finrank M K := Module.finrank_pos
  have hrelpos : ∀ E E' : Subfield K, M ≤ E → E ≤ E' → 0 < Subfield.relfinrank E E' := by
    intro E E' h1 h2
    have h3 := Subfield.relfinrank_mul_relfinrank h1 h2
    have h4 := Subfield.relfinrank_mul_finrank_top (h1.trans h2)
    rw [← h3] at h4
    rcases Nat.eq_zero_or_pos (Subfield.relfinrank E E') with h | h
    · rw [h, mul_zero, zero_mul] at h4
      omega
    · exact h
  have hmono : ∀ (E E' : Subfield K) (r : ℕ), M ≤ E → E ≤ E' →
      (E = ⊤ ∨ p ^ r ≤ Subfield.relfinrank M E) → (E' = ⊤ ∨ p ^ r ≤ Subfield.relfinrank M E') := by
    rintro E E' r h1 h2 (h | h)
    · left
      rw [h] at h2
      exact top_le_iff.mp h2
    · right
      rw [← Subfield.relfinrank_mul_relfinrank h1 h2]
      exact h.trans (Nat.le_mul_of_pos_right _ (hrelpos E E' h1 h2))
  have hle : ∀ (y : K) (E : Subfield K), E ≤ Subfield.closure (insert y (E : Set K)) :=
    fun y E x hx => Subfield.subset_closure (Set.mem_insert_of_mem _ hx)
  have hstep : ∀ (E : Subfield K) (r : ℕ) (c : C), M ≤ E →
      (E = ⊤ ∨ p ^ r ≤ Subfield.relfinrank M E) → ∃ θ ∈ m,
        (Subfield.closure (insert (algebraMap C K (c + θ)) (E : Set K)) = ⊤ ∨
          p ^ (r + 1) ≤
            Subfield.relfinrank M (Subfield.closure (insert (algebraMap C K (c + θ)) (E : Set K)))) := by
    intro E r c hME hgood
    by_cases hE : E = ⊤
    · refine ⟨0, m.zero_mem, Or.inl ?_⟩
      exact top_le_iff.mp ((top_le_iff.mpr hE).trans (hle _ E))
    · rcases hgood with h | h
      · exact absurd h hE
      obtain ⟨θ, hθm, hθ⟩ := sepTower_exists_not_mem m hm E hE c
      refine ⟨θ, hθm, Or.inr ?_⟩
      rw [← Subfield.relfinrank_mul_relfinrank hME (hle _ E),
        sepTower_relfinrank_insert hθ (hME (hMp _)), pow_succ]
      exact Nat.mul_le_mul_right _ h
  have hQ : ∀ (n : ℕ) (c : Fin n → C) (E : Subfield K) (r : ℕ), M ≤ E →
      (E = ⊤ ∨ p ^ r ≤ Subfield.relfinrank M E) →
      ∃ θ : Fin n → C, (∀ i, θ i ∈ m) ∧ ∀ E' : Subfield K, E ≤ E' →
        (∀ i, algebraMap C K (c i + θ i) ∈ E') →
        (E' = ⊤ ∨ p ^ (r + n) ≤ Subfield.relfinrank M E') := by
    intro n
    induction n with
    | zero =>
      intro c E r hME hgood
      exact ⟨Fin.elim0, fun i => i.elim0, fun E' hEE' _ => hmono E E' r hME hEE' hgood⟩
    | succ n ih =>
      intro c E r hME hgood
      obtain ⟨θ₀, hθ₀m, hgood₁⟩ := hstep E r (c 0) hME hgood
      obtain ⟨θ', hθ'm, hθ'⟩ := ih (fun i => c i.succ)
        (Subfield.closure (insert (algebraMap C K (c 0 + θ₀)) (E : Set K))) (r + 1)
        (hME.trans (hle _ E)) hgood₁
      refine ⟨Fin.cons θ₀ θ', ?_, fun E' hEE' hc => ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa using hθ₀m
        · intro j
          simpa using hθ'm j
      · have hE₁E' : Subfield.closure (insert (algebraMap C K (c 0 + θ₀)) (E : Set K)) ≤ E' := by
          rw [Subfield.closure_le]
          intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx
          · simpa using hc 0
          · exact hEE' hx
        have := hθ' E' hE₁E' (fun i => by simpa using hc i.succ)
        rwa [show r + 1 + n = r + (n + 1) by omega] at this
  obtain ⟨t, htm, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  have hz : ∃ z ∈ m, z ≠ 0 ∧
      (Subfield.closure (insert (algebraMap C K z) (M : Set K)) = ⊤ ∨
        p ^ 1 ≤ Subfield.relfinrank M (Subfield.closure (insert (algebraMap C K z) (M : Set K)))) := by
    by_cases hM : M = ⊤
    · refine ⟨t, htm, ht0, Or.inl ?_⟩
      exact top_le_iff.mp ((top_le_iff.mpr hM).trans (hle _ M))
    · obtain ⟨θ, hθm, hθ⟩ := sepTower_exists_not_mem m hm M hM 0
      rw [zero_add] at hθ
      refine ⟨θ, hθm, fun h => hθ (by rw [h, map_zero]; exact M.zero_mem), Or.inr ?_⟩
      rw [sepTower_relfinrank_insert hθ (hMp _), pow_one]
  obtain ⟨z, hzm, hz0, hgood0⟩ := hz
  obtain ⟨θ, hθm, hθ⟩ := hQ s b _ 1 (hle _ M) hgood0
  refine ⟨z, hzm, hz0, θ, hθm, ?_⟩
  set F := Subfield.closure ((M : Set K) ∪
    insert (algebraMap C K z) (Set.range fun i => algebraMap C K (b i + θ i))) with hF
  have hE₀F : Subfield.closure (insert (algebraMap C K z) (M : Set K)) ≤ F := by
    rw [Subfield.closure_le]
    intro x hx
    apply Subfield.subset_closure
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Or.inr (Set.mem_insert _ _)
    · exact Or.inl hx
  have hmem : ∀ i, algebraMap C K (b i + θ i) ∈ F := fun i =>
    Subfield.subset_closure (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  rcases hθ F hE₀F hmem with h | h
  · exact h
  · have hMF : M ≤ F := (hle (algebraMap C K z) M).trans hE₀F
    have h1 := Subfield.relfinrank_mul_finrank_top hMF
    have h2 : 0 < Module.finrank F K := by
      rcases Nat.eq_zero_or_pos (Module.finrank F K) with h0 | h0
      · rw [h0, mul_zero] at h1
        omega
      · exact h0
    have h3 : Module.finrank F K ≤ 1 := by
      have h4 : Subfield.relfinrank M F * Module.finrank F K ≤ Subfield.relfinrank M F * 1 := by
        rw [h1, mul_one]
        rw [show 1 + s = s + 1 by omega] at h
        exact hdeg.trans h
      exact Nat.le_of_mul_le_mul_left h4 (lt_of_lt_of_le (pow_pos (Fact.out : p.Prime).pos _) h)
    have h5 : Subfield.relfinrank F ⊤ = 1 := by
      rw [Subfield.relfinrank_top_right]
      omega
    exact top_le_iff.mp (Subfield.relfinrank_eq_one_iff.mp h5)

end LargeCharacteristic
