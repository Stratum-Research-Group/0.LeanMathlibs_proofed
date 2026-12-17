import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GordanLemma

open scoped BigOperators

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) {r m : ℕ} (t : Fin m → Fin r → kˣ)

noncomputable def monomialTermValuation (q : k × (Fin r → ℤ)) (s : Fin m) : NNReal := vk (q.1 * ((unitMonomial t s q.2 : kˣ) : k))

variable {vk t}

theorem monomialTermValuation_mul (q q' : k × (Fin r → ℤ)) (s : Fin m) :
    monomialTermValuation vk t ((q.1 * q'.1, q.2 + q'.2) : k × (Fin r → ℤ)) s = monomialTermValuation vk t q s * monomialTermValuation vk t q' s := by
  simp only [monomialTermValuation, unitMonomial_add, Units.val_mul, ← map_mul]; ring_nf

theorem monomialTermValuation_pow (q : k × (Fin r → ℤ)) (N : ℕ) (s : Fin m) :
    monomialTermValuation vk t ((q.1 ^ N, N • q.2) : k × (Fin r → ℤ)) s = monomialTermValuation vk t q s ^ N := by
  simp only [monomialTermValuation, unitMonomial_nsmul, Units.val_pow_eq_pow_val, ← map_pow, mul_pow]

theorem monomialTermValuation_one (s : Fin m) : monomialTermValuation vk t (((1 : k), (0 : Fin r → ℤ)) : k × (Fin r → ℤ)) s = 1 := by
  simp [monomialTermValuation, unitMonomial_zero]

theorem monomialTermValuation_le_one {q : k × (Fin r → ℤ)} (hq : q ∈ polytopeMonoid vk t) (s : Fin m) : monomialTermValuation vk t q s ≤ 1 := hq s

theorem monomialTermValuation_pos {q : k × (Fin r → ℤ)} (hq : q.1 ≠ 0) (s : Fin m) : 0 < monomialTermValuation vk t q s :=
  pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vk).2 (mul_ne_zero hq (Units.ne_zero _)))

theorem mem_polytopeMonoid_iff_monomialTermValuation_le_one {q : k × (Fin r → ℤ)} : q ∈ polytopeMonoid vk t ↔ ∀ s, monomialTermValuation vk t q s ≤ 1 := Iff.rfl

theorem monomialTermValuation_prod (J : Finset (Fin m)) (g : Fin m → k × (Fin r → ℤ)) (s : Fin m) :
    monomialTermValuation vk t ((∏ j ∈ J, (g j).1, ∑ j ∈ J, (g j).2) : k × (Fin r → ℤ)) s = ∏ j ∈ J, monomialTermValuation vk t (g j) s := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using monomialTermValuation_one (vk := vk) (t := t) s
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    exact monomialTermValuation_mul (g a) ((∏ j ∈ J, (g j).1, ∑ j ∈ J, (g j).2)) s
end

theorem exists_pow_le_of_lt_one {ι : Type*} (J : Finset ι) (x y : ι → NNReal) (hx : ∀ i ∈ J, x i < 1) (hy : ∀ i ∈ J, 0 < y i) :
    ∃ N : ℕ, ∀ i ∈ J, x i ^ N ≤ y i := by
  classical
  choose! n hn using fun i hi => exists_pow_lt_of_lt_one (hy i hi) (hx i hi)
  refine ⟨J.sup n, fun i hi => ?_⟩
  exact (pow_le_pow_of_le_one zero_le (hx i hi).le (Finset.le_sup hi)).trans (hn i hi).le

theorem faceCutOutByVertices : FaceCutOutByVertices.{u} := by
  intro k _ vk _ r m t F hm hF
  classical
  obtain ⟨hFsub, hF1, hFmul, hFc⟩ := hF
  have hFF : ∀ f ∈ F, ∀ f' ∈ F, ((f.1 * f'.1, f.2 + f'.2) : k × (Fin r → ℤ)) ∈ F := fun f hf f' hf' =>
    (hFmul f (hFsub hf).1 f' (hFsub hf').1 (hFsub hf).2 (hFsub hf').2).2 ⟨hf, hf'⟩
  set I : Finset (Fin m) := Finset.univ.filter (fun s => ∀ f ∈ F, monomialTermValuation vk t f s = 1) with hIdef
  have hchoose : ∀ s, s ∉ I → ∃ f ∈ F, monomialTermValuation vk t f s < 1 := by
    intro s hs
    simp only [hIdef, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, exists_prop] at hs
    obtain ⟨f, hf, hne⟩ := hs
    exact ⟨f, hf, lt_of_le_of_ne (monomialTermValuation_le_one (hFsub hf).1 s) hne⟩
  choose! fs hfsF hfsW using hchoose
  set J : Finset (Fin m) := Finset.univ.filter (fun s => s ∉ I) with hJdef
  have prodF : ∀ (J' : Finset (Fin m)), (∀ s ∈ J', fs s ∈ F) →
      ((∏ j ∈ J', (fs j).1, ∑ j ∈ J', (fs j).2) : k × (Fin r → ℤ)) ∈ F := by
    intro J'
    induction J' using Finset.induction_on with
    | empty => intro _; simpa using hF1
    | insert a J' ha ih =>
      intro h
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact hFF _ (h a (Finset.mem_insert_self _ _)) _ (ih fun s hs => h s (Finset.mem_insert_of_mem hs))
  set fstar : k × (Fin r → ℤ) := (∏ j ∈ J, (fs j).1, ∑ j ∈ J, (fs j).2) with hfstar
  have hfstarF : fstar ∈ F := prodF J fun s hs => hfsF s (Finset.mem_filter.1 hs).2
  have hWI : ∀ s ∈ I, monomialTermValuation vk t fstar s = 1 := by
    intro s hs
    rw [hfstar, monomialTermValuation_prod]
    exact Finset.prod_eq_one fun j hj => (Finset.mem_filter.1 hs).2 _ (hfsF j (Finset.mem_filter.1 hj).2)
  have hWJ : ∀ s ∉ I, monomialTermValuation vk t fstar s < 1 := by
    intro s hs
    have hsJ : s ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩
    rw [hfstar, monomialTermValuation_prod, ← Finset.mul_prod_erase J _ hsJ]
    calc monomialTermValuation vk t (fs s) s * ∏ j ∈ J.erase s, monomialTermValuation vk t (fs j) s ≤ monomialTermValuation vk t (fs s) s * 1 :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_one' fun j hj =>
            monomialTermValuation_le_one (hFsub (hfsF j (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2)).1 s) zero_le
      _ < 1 := by rw [mul_one]; exact hfsW s hs
  have powF : ∀ N : ℕ, ((fstar.1 ^ N, N • fstar.2) : k × (Fin r → ℤ)) ∈ F := by
    intro N
    induction N with
    | zero => simpa using hF1
    | succ N ih => rw [pow_succ, succ_nsmul]; exact hFF _ ih _ hfstarF
  have hdiv : ∀ q : k × (Fin r → ℤ), q ∈ polytopeMonoid vk t → q.1 ≠ 0 → ∀ N : ℕ,
      (∀ s, monomialTermValuation vk t fstar s ^ N ≤ monomialTermValuation vk t q s) → q ∈ F := by
    intro q hq hq0 N hN
    have hf0 : fstar.1 ≠ 0 := (hFsub hfstarF).2
    set g : k × (Fin r → ℤ) := (fstar.1 ^ N / q.1, N • fstar.2 - q.2)
    have hqg : ((q.1 * g.1, q.2 + g.2) : k × (Fin r → ℤ)) = (fstar.1 ^ N, N • fstar.2) := by
      simp only [g]; rw [mul_div_cancel₀ _ hq0, add_sub_cancel]
    have hg : g ∈ polytopeMonoid vk t := by
      intro s
      have h1 := monomialTermValuation_mul (vk := vk) (t := t) q g s
      rw [hqg, monomialTermValuation_pow] at h1
      have hpos := monomialTermValuation_pos (vk := vk) (t := t) hq0 s
      have : monomialTermValuation vk t q s * monomialTermValuation vk t g s ≤ monomialTermValuation vk t q s * 1 := by rw [← h1, mul_one]; exact hN s
      exact le_of_mul_le_mul_left this hpos
    have hg0 : g.1 ≠ 0 := div_ne_zero (pow_ne_zero _ hf0) hq0
    have hin := powF N
    rw [← hqg] at hin
    exact ((hFmul q hq g hg hq0 hg0).1 hin).1
  have hNex : ∀ q : k × (Fin r → ℤ), q.1 ≠ 0 → ∃ N : ℕ, ∀ s ∉ I, monomialTermValuation vk t fstar s ^ N ≤ monomialTermValuation vk t q s := by
    intro q hq0
    obtain ⟨N, hN⟩ := exists_pow_le_of_lt_one J (fun s => monomialTermValuation vk t fstar s) (fun s => monomialTermValuation vk t q s)
      (fun s hs => hWJ s (Finset.mem_filter.1 hs).2) (fun s _ => monomialTermValuation_pos hq0 s)
    exact ⟨N, fun s hs => hN s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)⟩
  refine ⟨I, ?_, ?_, ?_⟩
  · by_contra hI
    rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hϖ := DiscretelyValuedBaseSubfield.ne (vk := vk)
    have hq : ((DiscretelyValuedBaseSubfield.ϖ₀ vk, (0 : Fin r → ℤ)) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t := PolytopeMonoid.const_mem_polytopeMonoid (DiscretelyValuedBaseSubfield.lt (vk := vk)).le
    obtain ⟨N, hN⟩ := hNex (DiscretelyValuedBaseSubfield.ϖ₀ vk, 0) hϖ
    have hF' := hdiv _ hq hϖ N fun s => hN s (by rw [hI]; exact Finset.notMem_empty s)
    have := hFc _ hF'
    exact absurd this (DiscretelyValuedBaseSubfield.lt (vk := vk)).ne
  · intro q hq hq0
    constructor
    · intro hqF s hs
      exact (Finset.mem_filter.1 hs).2 q hqF
    · intro h
      obtain ⟨N, hN⟩ := hNex q hq0
      refine hdiv q hq hq0 N fun s => ?_
      by_cases hs : s ∈ I
      · rw [hWI s hs, one_pow]; exact (h s hs).symm.le
      · exact hN s hs
  · intro q
    constructor
    · intro h
      by_cases hq0 : q.1 = 0
      · exact ⟨(1, 0), hF1, by simpa [hq0] using PolytopeMonoid.zero_mem_polytopeMonoid (vk := vk) (t := t) q.2⟩
      obtain ⟨N, hN⟩ := exists_pow_le_of_lt_one J (fun s => monomialTermValuation vk t fstar s) (fun s => (monomialTermValuation vk t q s)⁻¹)
        (fun s hs => hWJ s (Finset.mem_filter.1 hs).2) (fun s _ => inv_pos.2 (monomialTermValuation_pos hq0 s))
      refine ⟨(fstar.1 ^ N, N • fstar.2), powF N, fun s => ?_⟩
      show monomialTermValuation vk t ((q.1 * (fstar.1 ^ N, N • fstar.2).1, q.2 + (fstar.1 ^ N, N • fstar.2).2) : k × (Fin r → ℤ)) s ≤ 1
      rw [monomialTermValuation_mul, monomialTermValuation_pow]
      by_cases hs : s ∈ I
      · rw [hWI s hs, one_pow, mul_one]; exact h s hs
      · have h1 := hN s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
        have hpos := monomialTermValuation_pos (vk := vk) (t := t) hq0 s
        calc monomialTermValuation vk t q s * monomialTermValuation vk t fstar s ^ N ≤ monomialTermValuation vk t q s * (monomialTermValuation vk t q s)⁻¹ := mul_le_mul_of_nonneg_left h1 zero_le
          _ = 1 := mul_inv_cancel₀ hpos.ne'
    · rintro ⟨f, hf, hqf⟩ s hs
      have h1 : monomialTermValuation vk t ((q.1 * f.1, q.2 + f.2) : k × (Fin r → ℤ)) s ≤ 1 := hqf s
      rw [monomialTermValuation_mul, (Finset.mem_filter.1 hs).2 f hf, mul_one] at h1
      exact h1

end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
