import Foliation.Curves.Local.Derivations.AdjoinLocalization

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem mem_adjoin_primitive_of_unique_common_root [CharZero k] (hac : IsAlgClosed Ω) (S : Subalgebra k Ω) {η1 η2 : Ω}
    {G1 : Polynomial S} (hG1 : G1.Monic) (hG1r : aeval η1 G1 = 0)
    (B : Polynomial (Polynomial S)) (hB : B.Monic)
    (hroot : (B.map (aeval η1).toRingHom).IsRoot η2) (c : k) (hc0 : c ≠ 0)
    (hc : ∀ r s : Ω, aeval r G1 = 0 → (B.map (aeval r).toRingHom).IsRoot s →
      r + algebraMap k Ω c * s = η1 + algebraMap k Ω c * η2 → r = η1) :
    η1 ∈ IntermediateField.adjoin (fractionField S) {η1 + algebraMap k Ω c * η2} := by
  classical
  set K0 := fractionField S
  set cΩ := algebraMap k Ω c with hcΩ
  set η := η1 + cΩ * η2 with hη
  set M := IntermediateField.adjoin K0 {η} with hM
  have hCZ : CharZero Ω := (RingHom.charZero_iff (algebraMap k Ω).injective).1 inferInstance
  have hcΩ0 : cΩ ≠ 0 := by
    rw [hcΩ]; exact (_root_.map_ne_zero_iff _ (algebraMap k Ω).injective).2 hc0
  have hSM : ∀ s ∈ S, s ∈ M := fun s hs => by
    have h0 : s ∈ K0 := IntermediateField.subset_adjoin k _ hs
    exact M.algebraMap_mem (⟨s, h0⟩ : K0)
  have hcM : cΩ ∈ M := by
    have := M.algebraMap_mem (algebraMap k K0 c)
    rwa [← IsScalarTower.algebraMap_apply] at this
  have hηM : η ∈ M := IntermediateField.mem_adjoin_simple_self K0 η
  let φ : S →+* M :=
    { toFun := fun s => ⟨s, hSM s s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : (algebraMap M Ω).comp φ = algebraMap S Ω := RingHom.ext fun _ => rfl
  have haev : ∀ (p : Polynomial S) (x : Ω), aeval x (p.map φ) = aeval x p := by
    intro p x
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, hφ, ← eval₂_eq_eval_map, ← aeval_def]
  set d := B.natDegree with hd
  let ηM : M := ⟨η, hηM⟩
  let cM : M := ⟨cΩ, hcM⟩
  let qH : Polynomial M :=
    ∑ i ∈ Finset.range (d + 1), (B.coeff i).map φ * (C ηM - X) ^ i * C cM ^ (d - i)
  have hqH : ∀ r : Ω, aeval r qH =
      ∑ i ∈ Finset.range (d + 1), aeval r (B.coeff i) * (η - r) ^ i * cΩ ^ (d - i) := by
    intro r
    simp only [qH, _root_.map_sum, _root_.map_mul, _root_.map_pow, _root_.map_sub, aeval_C, aeval_X, haev]
    rfl
  have hG2 : ∀ r s : Ω, cΩ ^ d * eval s (B.map (aeval r).toRingHom) =
      ∑ i ∈ Finset.range (d + 1), aeval r (B.coeff i) * (cΩ * s) ^ i * cΩ ^ (d - i) := by
    intro r s
    rw [eval_eq_sum_range, hB.natDegree_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hp : cΩ ^ d = cΩ ^ i * cΩ ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
    rw [coeff_map, hp]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  have hform : ∀ r : Ω, aeval r qH = cΩ ^ d * eval ((η - r) / cΩ) (B.map (aeval r).toRingHom) := by
    intro r
    rw [hqH, hG2, mul_div_cancel₀ _ hcΩ0]
  have hqH0 : aeval η1 qH = 0 := by
    rw [hform]
    have : (η - η1) / cΩ = η2 := by rw [hη]; field_simp; ring
    rw [this, hroot.eq_zero, mul_zero]
  have hint : IsIntegral M η1 := ⟨G1.map φ, hG1.map φ, by rw [← aeval_def, haev, hG1r]⟩
  have hroots : ∀ r : Ω, aeval r (minpoly M η1) = 0 → r = η1 := by
    intro r hr
    obtain ⟨t1, ht1⟩ := minpoly.dvd M η1 (show aeval η1 (G1.map φ) = 0 by rw [haev, hG1r])
    obtain ⟨t2, ht2⟩ := minpoly.dvd M η1 hqH0
    have e1 : aeval r G1 = 0 := by rw [← haev, ht1, _root_.map_mul, hr, zero_mul]
    have e2 : aeval r qH = 0 := by rw [ht2, _root_.map_mul, hr, zero_mul]
    rw [hform] at e2
    refine hc r ((η - r) / cΩ) e1 ?_ ?_
    · exact (mul_eq_zero.1 e2).resolve_left (pow_ne_zero _ hcΩ0)
    · rw [mul_div_cancel₀ _ hcΩ0]; ring
  have hCZM : CharZero M := (RingHom.charZero_iff (algebraMap M Ω).injective).2 hCZ
  have hsep : (minpoly M η1).Separable := (minpoly.irreducible hint).separable
  set p := (minpoly M η1).map (algebraMap M Ω) with hpdef
  have hp0 : p ≠ 0 := ((minpoly.monic hint).map _).ne_zero
  have hnd : p.roots.Nodup := nodup_roots (hsep.map)
  have hcard : p.natDegree = Multiset.card p.roots := (IsAlgClosed.splits p).natDegree_eq_card_roots
  have hsub : p.roots.toFinset ⊆ {η1} := by
    intro r hr
    rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, hpdef, eval_map, ← aeval_def] at hr
    rw [Finset.mem_singleton]; exact hroots r hr
  have hle : Multiset.card p.roots ≤ 1 := by
    rw [← Multiset.toFinset_card_of_nodup hnd]
    simpa using Finset.card_le_card hsub
  have hdeg1 : (minpoly M η1).natDegree = 1 := by
    have h1 := minpoly.natDegree_pos hint
    have h2 : p.natDegree = (minpoly M η1).natDegree := natDegree_map _
    omega
  have hdeg : (minpoly M η1).degree = 1 := by
    rw [degree_eq_natDegree (minpoly.ne_zero hint), hdeg1]; rfl
  obtain ⟨m, hm⟩ := minpoly.mem_range_of_degree_eq_one M η1 hdeg
  rw [← hm]; exact m.2

end Foliation.Curves.Local.Derivations
