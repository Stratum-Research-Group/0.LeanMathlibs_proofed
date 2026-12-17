import Desingularization.SemistableReduction.ImmediateRadicialExtensions.StableArcs

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace IsometryExtension

variable {P : Type u} [NormedField P] {p : ℕ} [Fact p.Prime] [CharP P p]

lemma mem_iterateFrobeniusImage {N : Subfield P} {a : ℕ} {x : P} : x ∈ iterateFrobeniusImage p a N ↔ ∃ n ∈ N, n ^ p ^ a = x := by
  simp [iterateFrobeniusImage, Subfield.mem_map, iterateFrobenius_def]

lemma iterateFrobeniusImage_mono {F N : Subfield P} (a : ℕ) (h : F ≤ N) : iterateFrobeniusImage p a F ≤ iterateFrobeniusImage p a N := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := mem_iterateFrobeniusImage.1 hx
  exact mem_iterateFrobeniusImage.2 ⟨n, h hn, rfl⟩

def mulPowSubmonoid (L N : Subfield P) (q : ℕ) : Submonoid P where
  carrier := {z | ∃ l ∈ L, ∃ m ∈ N, z = l * m ^ q}
  one_mem' := ⟨1, L.one_mem, 1, N.one_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨l, hl, m, hm, rfl⟩ ⟨l', hl', m', hm', rfl⟩
    exact ⟨l * l', L.mul_mem hl hl', m * m', N.mul_mem hm hm', by ring⟩

def IsSumMulPow (L N : Subfield P) (q : ℕ) (y : P) : Prop :=
  ∃ (r : ℕ) (l m : Fin r → P), (∀ s, l s ∈ L) ∧ (∀ s, m s ∈ N) ∧ y = ∑ s, l s * m s ^ q

lemma isSumMulPow_of_mem_closure_mulPowSubmonoid {L N : Subfield P} {q : ℕ} {y : P}
    (hy : y ∈ AddSubgroup.closure (mulPowSubmonoid L N q : Set P)) : IsSumMulPow L N q y := by
  induction hy using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, m, hm, rfl⟩ := hx
    exact ⟨1, fun _ => l, fun _ => m, fun _ => hl, fun _ => hm, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun s => s.elim0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, l, m, hl, hm, rfl⟩ := hx
    obtain ⟨r', l', m', hl', hm', rfl⟩ := hy
    refine ⟨r + r', Fin.append l l', Fin.append m m', ?_, ?_, ?_⟩
    · intro s; refine Fin.addCases (fun i => ?_) (fun i => ?_) s <;> simp [hl, hl']
    · intro s; refine Fin.addCases (fun i => ?_) (fun i => ?_) s <;> simp [hm, hm']
    · rw [Fin.sum_univ_add]; simp
  | neg x _ hx =>
    obtain ⟨r, l, m, hl, hm, rfl⟩ := hx
    exact ⟨r, fun s => -l s, m, fun s => L.neg_mem (hl s), hm, by simp [Finset.sum_neg_distrib]⟩

def mulPowClosureSubfield (L F N : Subfield P) (a : ℕ) (hLF : L ≤ F) (hFN : F ≤ N) : Subfield P :=
  { Subring.closure (mulPowSubmonoid L N (p ^ a) : Set P) with
    inv_mem' := by
      intro z hz
      have hfr : ∀ x ∈ Subring.closure (mulPowSubmonoid L N (p ^ a) : Set P), x ^ p ^ a ∈ iterateFrobeniusImage p a N := by
        intro x hx
        have h1 : (iterateFrobenius P p a) x ∈
            (Subring.closure (mulPowSubmonoid L N (p ^ a) : Set P)).map (iterateFrobenius P p a) :=
          Subring.mem_map.2 ⟨x, hx, rfl⟩
        rw [RingHom.map_closure] at h1
        rw [← iterateFrobenius_def]
        refine (Subring.closure_le (t := (iterateFrobeniusImage p a N).toSubring)).2 ?_ h1
        rintro _ ⟨_, ⟨l, hl, m, hm, rfl⟩, rfl⟩
        simp only [map_mul, map_pow, iterateFrobenius_def]
        refine (iterateFrobeniusImage p a N).mul_mem (iterateFrobeniusImage_mono a hFN (mem_iterateFrobeniusImage.2 ⟨l, hLF hl, rfl⟩)) ?_
        exact mem_iterateFrobeniusImage.2 ⟨m ^ p ^ a, N.pow_mem hm _, by ring⟩
      by_cases h0 : z = 0
      · simp [h0]
      obtain ⟨n, hn, hnz⟩ := mem_iterateFrobeniusImage.1 (hfr z hz)
      have hq : 1 ≤ p ^ a := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      have key : z⁻¹ = z ^ (p ^ a - 1) * (1 * (n⁻¹) ^ p ^ a) := by
        rw [one_mul, inv_pow, hnz]
        have : z ^ p ^ a = z ^ (p ^ a - 1) * z := by rw [← pow_succ]; congr 1; omega
        rw [this, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]
      rw [key]
      refine Subring.mul_mem _ (Subring.pow_mem _ hz _) (Subring.subset_closure ?_)
      exact ⟨1, L.one_mem, n⁻¹, N.inv_mem hn, rfl⟩ }

lemma isSumMulPow_of_mem_sup_iterateFrobeniusImage {L F N : Subfield P} {a : ℕ} (hLF : L ≤ F) (hFN : F ≤ N) {y : P}
    (hy : y ∈ L ⊔ iterateFrobeniusImage p a N) : IsSumMulPow L N (p ^ a) y := by
  have hle : L ⊔ iterateFrobeniusImage p a N ≤ mulPowClosureSubfield L F N a hLF hFN := by
    refine sup_le (fun l hl => Subring.subset_closure ⟨l, hl, 1, N.one_mem, by simp⟩) ?_
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_iterateFrobeniusImage.1 hx
    exact Subring.subset_closure ⟨1, L.one_mem, n, hn, by simp⟩
  have h2 := hle hy
  change y ∈ Subring.closure _ at h2
  rw [Subring.mem_closure_iff, Submonoid.closure_eq] at h2
  exact isSumMulPow_of_mem_closure_mulPowSubmonoid h2

end IsometryExtension
end Desingularization.SemistableReduction.AlgClosedValuedFields
