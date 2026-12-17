import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.HomogeneousDirectSum
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ} (G : TorusGrading k K j)

theorem mem_normalization_iff {A : Subalgebra k K} {x : K} : x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap k A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

open Classical in
theorem pow_apply_nsmul_of_forall_toLex_le (r : HomogeneousDirectSum G) (L : Fin j → ℤ) (hL : ∀ a ∈ r.support, toLex a ≤ toLex L) :
    ∀ n : ℕ, (∀ a ∈ (r ^ n).support, toLex a ≤ toLex (n • L)) ∧
      (((r ^ n) (n • L) : G.pc (n • L)) : K) = ((r L : G.pc L) : K) ^ n := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [pow_zero, DirectSum.one_def] at ha
      have := DFinsupp.support_single_subset ha
      rw [Finset.mem_singleton] at this
      rw [this, zero_nsmul]
    · rw [pow_zero, pow_zero, DirectSum.one_def, zero_nsmul, DirectSum.of_eq_same]
      rfl
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hmul : ∀ c, (((r ^ (n + 1)) c : G.pc c) : K) = (r ^ n).sum fun i ri => r.sum fun j rj =>
        if i + j = c then ((ri : K) * (rj : K)) else 0 := by
      intro c
      rw [pow_succ]
      exact DirectSum.coe_mul_apply_eq_dfinsuppSum (A := G.pc) (r ^ n) r c
    constructor
    · intro a ha
      have hne : (((r ^ (n + 1)) a : G.pc a) : K) ≠ 0 := by
        intro h0
        exact (DFinsupp.mem_support_iff.1 ha) (Subtype.ext h0)
      rw [hmul] at hne
      obtain ⟨i, hi, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨j', hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi0
      have hij : i + j' = a := by
        by_contra hc
        exact hj0 (if_neg hc)
      rw [← hij, succ_nsmul, toLex_add, toLex_add]
      exact add_le_add (ih1 i hi) (hL j' hj)
    · rw [hmul, succ_nsmul, pow_succ]
      unfold DFinsupp.sum
      rw [Finset.sum_eq_single (n • L)]
      · dsimp only
        rw [Finset.sum_eq_single L]
        · rw [if_pos rfl, ih2]
        · intro b hb hbL
          rw [if_neg]
          intro e
          have hb' : toLex b < toLex L := lt_of_le_of_ne (hL b hb) fun e' => hbL (toLex.injective e')
          have := add_lt_add_of_le_of_lt (le_refl (toLex (n • L))) hb'
          rw [← toLex_add, ← toLex_add, e] at this
          exact lt_irrefl _ this
        · intro hL'
          rw [DFinsupp.notMem_support_iff.1 hL']
          simp
      · intro i hi hin
        refine Finset.sum_eq_zero fun b hb => ?_
        dsimp only
        rw [if_neg]
        intro e
        have hi' : toLex i < toLex (n • L) := lt_of_le_of_ne (ih1 i hi) fun e' => hin (toLex.injective e')
        have := add_lt_add_of_lt_of_le hi' (hL b hb)
        rw [← toLex_add, ← toLex_add, e] at this
        exact lt_irrefl _ this
      · intro hn
        rw [DFinsupp.notMem_support_iff.1 hn]
        simp

theorem pow_mul_apply_nsmul_add {m : Fin j → ℤ} (H : G.pc m) (z : HomogeneousDirectSum G) (b : Fin j → ℤ) :
    ∀ n : ℕ, ((((of (fun l => G.pc l) m H) ^ n * z) (n • m + b) : G.pc (n • m + b)) : K) =
      (H : K) ^ n * ((z b : G.pc b) : K) := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero, one_mul, pow_zero, one_mul, zero_nsmul, zero_add]
  | succ n ih =>
    have e : (n + 1) • m + b = m + (n • m + b) := by rw [succ_nsmul', add_assoc]
    rw [pow_succ', mul_assoc]
    rw [show ((((of (fun l => G.pc l) m H) * ((of (fun l => G.pc l) m H) ^ n * z)) ((n + 1) • m + b) :
        G.pc ((n + 1) • m + b)) : K) = (((of (fun l => G.pc l) m H) * ((of (fun l => G.pc l) m H) ^ n * z))
        (m + (n • m + b)) : G.pc (m + (n • m + b))) by rw [e]]
    rw [DirectSum.coe_of_mul_apply_add, ih, pow_succ', mul_assoc]

theorem component_mem_of_isHomogeneous {A : Subalgebra k K} (hA : G.IsHomogeneous A) (r : HomogeneousDirectSum G) (hr : coeRingHom G r ∈ A) (a : Fin j → ℤ) :
    ((r a : G.pc a) : K) ∈ A := by
  classical
  have h1 := hA (show coeRingHom G r ∈ Subalgebra.toSubmodule A from hr)
  obtain ⟨f, hf, hfr⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h1
  set r' : HomogeneousDirectSum G := ∑ l ∈ f.support, of (fun l => G.pc l) l ⟨f l, (Submodule.mem_inf.1 (hf l)).1⟩ with hr'
  have e : r' = r := by
    apply coeRingHom_injective G
    rw [← hfr, hr', map_sum]
    exact Finset.sum_congr rfl fun l _ => coeRingHom_of G l _
  rw [← e, hr', DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Subalgebra.sum_mem _ fun l _ => ?_
  by_cases hl : l = a
  · subst hl
    rw [DirectSum.of_eq_same]
    exact (Submodule.mem_inf.1 (hf l)).2
  · rw [DirectSum.of_eq_of_ne l a _ (Ne.symm hl)]
    exact A.zero_mem

theorem coeRingHom_apply_eq_sum (r : HomogeneousDirectSum G) [∀ (i : Fin j → ℤ) (x : G.pc i), Decidable (x ≠ 0)] :
    coeRingHom G r = ∑ a ∈ r.support, ((r a : G.pc a) : K) := by
  conv_lhs => rw [← DirectSum.sum_support_of r]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => coeRingHom_of G a _

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant
