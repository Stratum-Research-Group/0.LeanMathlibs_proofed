import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.KummerExtensions.NoRoot
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.KummerExtension
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem coeff_prod_le (r : ℝ≥0) (g : Ω → ℝ≥0) (t : Multiset Ω) (h : ∀ β ∈ t, r ≤ g β ∧ w β ≤ g β) (i : ℕ) :
    w ((t.map fun β => X - C β).prod.coeff i) * r ^ i ≤ (t.map g).prod := by
  induction t using Multiset.induction_on generalizing i with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs with h0
    · subst h0; simp
    · simp
  | cons β t ih =>
    have ih' := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    obtain ⟨h1, h2⟩ := h β (Multiset.mem_cons_self β t)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub,
      coeff_C_mul]
    set P := (t.map fun β => X - C β).prod
    set T := (t.map g).prod
    have hb : w (β * P.coeff i) * r ^ i ≤ g β * T := by
      rw [map_mul, mul_assoc]; exact mul_le_mul' h2 (ih' i)
    cases i with
    | zero =>
      rw [coeff_X_mul_zero, zero_sub, Valuation.map_neg]; exact hb
    | succ i =>
      rw [coeff_X_mul]
      have ha : w (P.coeff i) * r ^ (i + 1) ≤ g β * T := by
        rw [pow_succ, ← mul_assoc, mul_comm (g β)]; exact mul_le_mul' (ih' i) h1
      rcases le_max_iff.1 (w.map_sub (P.coeff i) (β * P.coeff (i + 1))) with h3 | h3
      · exact (mul_le_mul_left h3 _).trans ha
      · exact (mul_le_mul_left h3 _).trans hb

theorem gaussNorm_le [IsAlgClosed Ω] (G : Polynomial Ω) (u : Ω) (r : ℝ≥0) (hu : w u ≤ r)
    (hroots : ∀ β, G.eval β = 0 → r ≤ w (u - β)) (hG : G ≠ 0) (i : ℕ) :
    w (G.coeff i) * r ^ i ≤ w (G.eval u) := by
  obtain ⟨L, t, hs, ht⟩ : ∃ (L : Ω) (t : Multiset Ω),
      G = C L * (t.map fun β => X - C β).prod ∧ ∀ β ∈ t, G.eval β = 0 :=
    ⟨_, _, (IsAlgClosed.splits G).eq_prod_roots, fun β hβ => (mem_roots hG).1 hβ⟩
  have h1 := coeff_prod_le w r (fun β => w (u - β)) t (fun β hβ => by
    have h2 := hroots β (ht β hβ)
    refine ⟨h2, ?_⟩
    have e : β = u - (u - β) := by ring
    calc w β = w (u - (u - β)) := by rw [← e]
      _ ≤ max (w u) (w (u - β)) := w.map_sub _ _
      _ ≤ w (u - β) := max_le (hu.trans h2) le_rfl) i
  have e2 : w (G.eval u) = w L * (t.map fun β => w (u - β)).prod := by
    rw [hs, eval_mul, eval_C, eval_multiset_prod, map_mul, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro β _
    simp
  rw [e2, hs, coeff_C_mul, map_mul, mul_assoc]
  exact mul_le_mul' le_rfl h1

end

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem exists_best_approximation (K : IntermediateField k Ω) (b : Ω) (S : Finset Ω)
    (h : ∀ α ∈ S, ∃ h ∈ K, w (b - h) ≤ w (b - α)) :
    ∃ h ∈ K, ∀ α ∈ S, w (b - h) ≤ w (b - α) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, K.zero_mem, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert a S _ ih =>
    obtain ⟨h1, hh1, H1⟩ := ih fun α hα => h α (Finset.mem_insert_of_mem hα)
    obtain ⟨h2, hh2, H2⟩ := h a (Finset.mem_insert_self a S)
    rcases le_total (w (b - h1)) (w (b - h2)) with hle | hle
    · refine ⟨h1, hh1, fun α hα => ?_⟩
      rcases Finset.mem_insert.1 hα with rfl | hα
      · exact hle.trans H2
      · exact H1 α hα
    · refine ⟨h2, hh2, fun α hα => ?_⟩
      rcases Finset.mem_insert.1 hα with rfl | hα
      · exact H2
      · exact hle.trans (H1 α hα)

variable [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω]

theorem wild_bound {p : ℕ} (hp : p.Prime) (hp1 : w (p : Ω) < 1) (K : IntermediateField k Ω) {b : Ω}
    (hpow : b ^ p ∈ K) (hd : 0 < LocalUniformization.dist w b K) (F : K[X]) (hdeg : F.natDegree < p) :
    ∃ h ∈ K, ∃ G : K[X], G.natDegree < p ∧ aeval (b - h) G = aeval b F ∧
      ∀ i, w (G.coeff i : Ω) * w (b - h) ^ i ≤ w (aeval b F) := by
  classical
  by_cases hF : F = 0
  · exact ⟨0, K.zero_mem, 0, by simpa using hp.pos, by simp [hF], fun i => by simp⟩
  obtain ⟨h, hh, H⟩ := exists_best_approximation w K b (F.aroots Ω).toFinset fun α hα => by
    rw [Multiset.mem_toFinset, mem_aroots'] at hα
    exact not_exists_root w hp hp1 K hpow hd hF hdeg hα.2
  have hev : ∀ x : Ω, aeval x (F.comp (X + C (⟨h, hh⟩ : K))) = aeval (x + h) F := fun x => by
    rw [aeval_comp]; simp only [map_add, aeval_X, aeval_C]; rfl
  have hG0 : F.comp (X + C (⟨h, hh⟩ : K)) ≠ 0 := fun h0 => hF (by
    have := congrArg (fun q : K[X] => q.comp (X - C (⟨h, hh⟩ : K))) h0
    simpa [comp_assoc] using this)
  refine ⟨h, hh, F.comp (X + C ⟨h, hh⟩), by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact hdeg,
    by rw [hev, sub_add_cancel], fun i => ?_⟩
  have := gaussNorm_le w ((F.comp (X + C (⟨h, hh⟩ : K))).map (algebraMap K Ω)) (b - h) (w (b - h)) le_rfl
    (fun β hβ => by
      rw [eval_map_algebraMap, hev] at hβ
      have h1 := H (β + h) (by rw [Multiset.mem_toFinset, mem_aroots']; exact ⟨(Polynomial.map_ne_zero_iff (algebraMap K Ω).injective).2 hF, hβ⟩)
      have e : b - h - β = b - (β + h) := by ring
      rw [e]; exact h1)
    ((Polynomial.map_ne_zero_iff (algebraMap K Ω).injective).2 hG0) i
  rw [eval_map_algebraMap, hev, sub_add_cancel, coeff_map] at this
  exact this

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.KummerExtension
