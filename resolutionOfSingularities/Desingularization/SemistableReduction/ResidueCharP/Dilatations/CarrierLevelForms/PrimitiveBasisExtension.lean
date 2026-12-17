import Mathlib

open scoped BigOperators
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

theorem exists_basis_extending_primitive {V : Type*} [AddCommGroup V]
    (htf : ∀ (n : ℤ) (x : V), n ≠ 0 → n • x = 0 → x = 0)
    (M : AddSubgroup V) (hM : (AddSubgroup.toIntSubmodule M).FG) (p : V) (hp : p ∈ M)
    (hprim : ∀ (k : ℤ) (y : V), k • y = p → k = 1 ∨ k = -1) :
    ∃ (r : ℕ) (x : Fin r → V), (∀ i, x i ∈ M) ∧
      (∀ q : ℤ × (Fin r → ℤ), q.1 • p + ∑ i, q.2 i • x i = 0 → q = 0) ∧
      ∀ y ∈ M, ∃ q : ℤ × (Fin r → ℤ), q.1 • p + ∑ i, q.2 i • x i = y := by
  classical
  let N : Submodule ℤ V := AddSubgroup.toIntSubmodule M
  have hpN : p ∈ N := hp
  have : Module.Finite ℤ N := Module.Finite.iff_fg.2 hM
  let p' : N := ⟨p, hpN⟩
  let P0 : Submodule ℤ N := Submodule.span ℤ {p'}
  have hp0 : p ≠ 0 := fun h => by
    rcases hprim 2 0 (by rw [smul_zero, h]) with h2 | h2 <;> norm_num at h2
  have htfP : ∀ (n : ℤ) (y : N), n ≠ 0 → n • y ∈ P0 → y ∈ P0 := by
    intro n y hn hy
    obtain ⟨j, hj⟩ := Submodule.mem_span_singleton.1 hy
    have hj' : n • (y : V) = j • p := by
      have := congrArg Subtype.val hj
      simpa using this.symm
    have hg : 0 < Int.gcd n j := Int.gcd_pos_of_ne_zero_left j hn
    obtain ⟨α, β, hαβ⟩ := Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd hg)
    set n' := n / (Int.gcd n j : ℤ)
    set j' := j / (Int.gcd n j : ℤ)
    have hn' : n = (Int.gcd n j : ℤ) * n' := (Int.mul_ediv_cancel' (Int.gcd_dvd_left n j)).symm
    have hjj : j = (Int.gcd n j : ℤ) * j' := (Int.mul_ediv_cancel' (Int.gcd_dvd_right n j)).symm
    have hred : n' • (y : V) = j' • p := by
      have h1 : ((Int.gcd n j : ℤ)) • (n' • (y : V) - j' • p) = 0 := by
        rw [smul_sub, smul_smul, smul_smul, ← hn', ← hjj, hj', sub_self]
      exact sub_eq_zero.1 (htf _ _ (by exact_mod_cast hg.ne') h1)
    have hz : n' • (β • (y : V) + α • p) = p := by
      rw [smul_add, smul_comm n' β, hred, smul_smul, smul_smul, ← add_smul]
      rw [show β * j' + n' * α = 1 by linear_combination hαβ, one_smul]
    rcases hprim n' _ hz with h1 | h1
    · rw [h1, one_smul] at hred
      exact Submodule.mem_span_singleton.2 ⟨j', Subtype.ext (by simpa using hred.symm)⟩
    · rw [h1, neg_one_smul] at hred
      exact Submodule.mem_span_singleton.2 ⟨-j', Subtype.ext (by simp only [neg_smul, Submodule.coe_neg, Submodule.coe_smul, p']; rw [← hred, neg_neg])⟩
  let Pq := N ⧸ P0
  have : NoZeroSMulDivisors ℤ Pq := ⟨fun {n y} h => by
    obtain ⟨y', rfl⟩ := P0.mkQ_surjective y
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact htfP n y' hn h⟩
  have : Module.Free ℤ Pq := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex ℤ Pq
  let b0 := Module.Free.chooseBasis ℤ Pq
  let r := Fintype.card ι
  let b : Module.Basis (Fin r) ℤ Pq := b0.reindex (Fintype.equivFin ι)
  choose xN hxN using fun i => P0.mkQ_surjective (b i)
  refine ⟨r, fun i => (xN i : V), fun i => (xN i).2, fun q hq => ?_, fun y hy => ?_⟩
  · have hqN : q.1 • p' + ∑ i, q.2 i • xN i = 0 := Subtype.ext (by simpa using hq)
    have hq2 : ∑ i, q.2 i • b i = 0 := by
      have := congrArg P0.mkQ hqN
      simp only [map_add, map_smul, map_sum, map_zero, hxN] at this
      rwa [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P0).2 (Submodule.mem_span_singleton_self p'), smul_zero, zero_add] at this
    have h2 : q.2 = 0 := funext fun i => Fintype.linearIndependent_iff.1 b.linearIndependent q.2 hq2 i
    have h1 : q.1 = 0 := by
      by_contra h
      rw [h2] at hq
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hq
      exact hp0 (htf _ _ h hq)
    exact Prod.ext h1 h2
  · let yN : N := ⟨y, hy⟩
    let c := b.repr (P0.mkQ yN)
    have hmem : yN - ∑ i, c i • xN i ∈ P0 := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      simp only [map_sub, map_sum, map_smul, hxN]
      rw [sub_eq_zero]
      exact (b.sum_repr _).symm
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 hmem
    refine ⟨(n, c), ?_⟩
    have := congrArg Subtype.val hn
    simp only [Submodule.coe_smul, Submodule.coe_sub, Submodule.coe_sum] at this
    simp only
    rw [this]
    simp [yN]

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
