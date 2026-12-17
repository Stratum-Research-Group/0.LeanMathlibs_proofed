import Foliation.Curves.Local.Derivations.AdjoinLocalization

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

section U
variable [IsUltrametricDist Ω]

theorem norm_eval_le_one_of_norm_coeff_le_one (p : Polynomial Ω) (hp : ∀ i, ‖p.coeff i‖ ≤ 1) {x : Ω} (hx : ‖x‖ ≤ 1) :
    ‖p.eval x‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hp i) (by positivity) (pow_le_one₀ (norm_nonneg _) hx)

theorem norm_sub_lt_one_of_lt_one {a b : Ω} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha (by rwa [norm_neg]))

theorem norm_le_one_of_isRoot_monic {P : Polynomial Ω} (hm : P.Monic) (hc : ∀ i, ‖P.coeff i‖ ≤ 1) {r : Ω}
    (hr : P.IsRoot r) : ‖r‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hn : P.natDegree ≠ 0 := by
    intro h0
    have : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm h0
    rw [this] at hr; simp at hr
  have hsum : ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * r ^ i‖ ≤ ‖r‖ ^ (P.natDegree - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    have hi' : i ≤ P.natDegree - 1 := by have := Finset.mem_range.1 hi; omega
    calc ‖P.coeff i‖ * ‖r‖ ^ i ≤ 1 * ‖r‖ ^ (P.natDegree - 1) :=
          mul_le_mul (hc i) (pow_le_pow_right₀ hlt.le hi') (by positivity) zero_le_one
      _ = ‖r‖ ^ (P.natDegree - 1) := one_mul _
  have hlt2 : ‖r‖ ^ (P.natDegree - 1) < ‖r ^ P.natDegree‖ := by
    rw [norm_pow]; exact pow_lt_pow_right₀ hlt (by omega)
  have hev : P.eval r = r ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, P.coeff i * r ^ i := by
    conv_lhs => rw [hm.as_sum]
    simp [eval_finsetSum]
  have hne : ‖r ^ P.natDegree‖ ≠ ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * r ^ i‖ :=
    (lt_of_le_of_lt hsum hlt2).ne'
  have h2 : ‖P.eval r‖ = ‖r ^ P.natDegree‖ := by
    rw [hev, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne]
    exact max_eq_left (lt_of_le_of_lt hsum hlt2).le
  rw [hr.eq_zero, norm_zero, norm_pow] at h2
  have : (0 : ℝ) < ‖r‖ ^ P.natDegree := by positivity
  linarith

theorem norm_aeval_le_one_of_bounded {S : Subalgebra k Ω} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) (P : Polynomial S) {x : Ω}
    (hx : ‖x‖ ≤ 1) : ‖aeval x P‖ ≤ 1 := by
  rw [← eval_map_algebraMap]
  exact norm_eval_le_one_of_norm_coeff_le_one _ (fun i => by rw [coeff_map]; exact hS _ (P.coeff i).2) hx

theorem isRoot_map_algebraMap_iff {S : Subalgebra k Ω} (P : Polynomial S) (x : Ω) :
    (P.map (algebraMap S Ω)).IsRoot x ↔ aeval x P = 0 := by
  rw [IsRoot, eval_map_algebraMap]

theorem exists_scalar_norm_add_smul_root_eq_one [CharZero k] (htriv1 : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    {S : Subalgebra k Ω} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) {η1 : Ω} {G1 : Polynomial S} (hG1 : G1.Monic)
    (hG1r : aeval η1 G1 = 0) (hG1c : ‖((G1.coeff 1 : S) : Ω)‖ = 1) (hη1 : ‖η1‖ < 1)
    (B : Polynomial (Polynomial S)) (hB : B.Monic) :
    ∃ c : k, c ≠ 0 ∧ ∀ r s : Ω, aeval r G1 = 0 → (B.map (aeval r).toRingHom).IsRoot s → r ≠ η1 →
      ‖r + algebraMap k Ω c * s‖ = 1 := by
  classical
  have hG1'm : (G1.map (algebraMap S Ω)).Monic := hG1.map _
  have hG1'c : ∀ i, ‖(G1.map (algebraMap S Ω)).coeff i‖ ≤ 1 := fun i => by
    rw [coeff_map]; exact hS _ (G1.coeff i).2
  have hr1 : ∀ r, aeval r G1 = 0 → r ≠ η1 → ‖r‖ = 1 := by
    intro r hr hne
    have hr' := (isRoot_map_algebraMap_iff G1 r).2 hr
    have hη1' := (isRoot_map_algebraMap_iff G1 η1).2 hG1r
    refine le_antisymm (norm_le_one_of_isRoot_monic hG1'm hG1'c hr') (not_lt.1 fun hlt => hne ?_)
    exact eq_of_isRoot_of_norm_lt_one _ hG1'c (by rw [coeff_map]; exact hG1c) hr' hη1' hlt hη1
  have hs1 : ∀ r s : Ω, ‖r‖ ≤ 1 → (B.map (aeval r).toRingHom).IsRoot s → ‖s‖ ≤ 1 := by
    intro r s hr hs
    exact norm_le_one_of_isRoot_monic (hB.map _) (fun i => by
      rw [coeff_map]; exact norm_aeval_le_one_of_bounded hS _ hr) hs
  have hsub : ∀ r s : Ω, ‖r‖ = 1 → ‖s‖ ≤ 1 →
      {c : k | ‖r + algebraMap k Ω c * s‖ < 1}.Subsingleton := by
    intro r s hr hs c hc c' hc'
    by_contra hne
    have hs' : ‖s‖ = 1 := by
      refine le_antisymm hs (not_lt.1 fun hlt => ?_)
      have hcs : ‖algebraMap k Ω c * s‖ < 1 := by
        rw [norm_mul]
        calc ‖algebraMap k Ω c‖ * ‖s‖ ≤ 1 * ‖s‖ :=
              mul_le_mul_of_nonneg_right (by
                by_cases h0 : c = 0
                · simp [h0]
                · exact (htriv1 c h0).le) (norm_nonneg _)
          _ < 1 := by rw [one_mul]; exact hlt
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := r) (y := algebraMap k Ω c * s) (by rw [hr]; exact hcs.ne')
      rw [hr, max_eq_left hcs.le] at this
      exact absurd hc (by rw [Set.mem_ofPred_eq, this]; exact lt_irrefl 1)
    have hd : ‖(algebraMap k Ω c - algebraMap k Ω c') * s‖ < 1 := by
      have e : (algebraMap k Ω c - algebraMap k Ω c') * s =
          (r + algebraMap k Ω c * s) - (r + algebraMap k Ω c' * s) := by ring
      rw [e]; exact norm_sub_lt_one_of_lt_one hc hc'
    rw [norm_mul, hs', mul_one, ← _root_.map_sub, htriv1 _ (sub_ne_zero.2 hne)] at hd
    exact lt_irrefl _ hd
  set Bad : Set k := {c | ∃ r ∈ (G1.map (algebraMap S Ω)).roots,
    ∃ s ∈ (B.map (aeval r).toRingHom).roots, ‖r‖ = 1 ∧ ‖r + algebraMap k Ω c * s‖ < 1}
  have hfin : Bad.Finite := by
    have hsub' : Bad ⊆ ⋃ r ∈ ((G1.map (algebraMap S Ω)).roots.toFinset : Set Ω),
        ⋃ s ∈ ((B.map (aeval r).toRingHom).roots.toFinset : Set Ω),
          {c : k | ‖r‖ = 1 ∧ ‖s‖ ≤ 1 ∧ ‖r + algebraMap k Ω c * s‖ < 1} := by
      rintro c ⟨r, hr, s, hs, hr1', hlt⟩
      refine Set.mem_iUnion₂.2 ⟨r, by simpa using hr, Set.mem_iUnion₂.2 ⟨s, by simpa using hs,
        hr1', hs1 r s hr1'.le ((mem_roots (hB.map _).ne_zero).1 hs), hlt⟩⟩
    refine Set.Finite.subset ?_ hsub'
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun r _ =>
      Set.Finite.biUnion (Finset.finite_toSet _) fun s _ => ?_
    by_cases h : ‖r‖ = 1 ∧ ‖s‖ ≤ 1
    · exact (hsub r s h.1 h.2).finite.subset (fun c hc => hc.2.2)
    · exact Set.finite_empty.subset (fun c hc => h ⟨hc.1, hc.2.1⟩)
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨c, hc⟩ := (hfin.union (Set.finite_singleton (0 : k))).infinite_compl.nonempty
  have hc0 : c ≠ 0 := fun h0 => hc (Or.inr h0)
  refine ⟨c, hc0, fun r s hr hs hne => ?_⟩
  have hrn := hr1 r hr hne
  have hsn := hs1 r s hrn.le hs
  refine le_antisymm ?_ (not_lt.1 fun hlt => hc (Or.inl ⟨r, ?_, s, ?_, hrn, hlt⟩))
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hrn.le (by
      rw [norm_mul, htriv1 c hc0, one_mul]; exact hsn))
  · exact (mem_roots hG1'm.ne_zero).2 ((isRoot_map_algebraMap_iff G1 r).2 hr)
  · exact (mem_roots (hB.map _).ne_zero).2 hs

end U

section C
variable [IsUltrametricDist Ω]

def toFractionField (S : Subalgebra k Ω) : S →+* fractionField S where
  toFun s := ⟨s, IntermediateField.subset_adjoin k _ s.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem aeval_map_toFractionField (S : Subalgebra k Ω) (P : Polynomial S) (x : Ω) :
    aeval x (P.map (toFractionField S)) = aeval x P := by
  rw [aeval_def, aeval_def, eval₂_map]
  congr 1

theorem exists_aeval_eq_of_mem_adjoin_simple {F : Type u} [Field F] [Algebra F Ω] {η z : Ω}
    (hint : IsIntegral F η) (hz : z ∈ IntermediateField.adjoin F {η}) :
    ∃ R : Polynomial F, aeval η R = z := by
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨R, rfl⟩ := hz
  exact ⟨R, rfl⟩

theorem aeval_eq_zero_of_root_minpoly {F : Type u} [Field F] [Algebra F Ω] {η η' : Ω}
    (h' : aeval η' (minpoly F η) = 0) {Φ : Polynomial F} (hΦ : aeval η Φ = 0) : aeval η' Φ = 0 := by
  obtain ⟨q, rfl⟩ := minpoly.dvd F η hΦ
  simp [h']

theorem norm_conjugate_eq_one_of_add_smul (htriv1 : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    {S : Subalgebra k Ω} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) {η1 η2 : Ω} {G1 : Polynomial S}
    (hG1r : aeval η1 G1 = 0)
    (B : Polynomial (Polynomial S)) (hB : B.Monic) (hB1 : ‖aeval η1 (B.coeff 1)‖ = 1)
    (hroot : (B.map (aeval η1).toRingHom).IsRoot η2) (hη1 : ‖η1‖ < 1) (hη2 : ‖η2‖ < 1)
    (c : k) (hc0 : c ≠ 0)
    (hc : ∀ r s : Ω, aeval r G1 = 0 → (B.map (aeval r).toRingHom).IsRoot s → r ≠ η1 →
      ‖r + algebraMap k Ω c * s‖ = 1)
    (hint : IsIntegral (fractionField S) (η1 + algebraMap k Ω c * η2))
    (hm1 : η1 ∈ IntermediateField.adjoin (fractionField S) {η1 + algebraMap k Ω c * η2})
    (hm2 : η2 ∈ IntermediateField.adjoin (fractionField S) {η1 + algebraMap k Ω c * η2}) :
    ∀ η' : Ω, aeval η' (minpoly (fractionField S) (η1 + algebraMap k Ω c * η2)) = 0 →
      η' ≠ η1 + algebraMap k Ω c * η2 → ‖η'‖ = 1 := by
  intro η' h' hne
  obtain ⟨R1, hR1⟩ := exists_aeval_eq_of_mem_adjoin_simple hint hm1
  obtain ⟨R2, hR2⟩ := exists_aeval_eq_of_mem_adjoin_simple hint hm2
  have hcK : algebraMap (fractionField S) Ω (algebraMap k (fractionField S) c) = algebraMap k Ω c :=
    (IsScalarTower.algebraMap_apply k (fractionField S) Ω c).symm

  have hr : aeval (aeval η' R1) G1 = 0 := by
    have := aeval_eq_zero_of_root_minpoly h' (Φ := (G1.map (toFractionField S)).comp R1)
      (by rw [aeval_comp, hR1, aeval_map_toFractionField, hG1r])
    rwa [aeval_comp, aeval_map_toFractionField] at this

  have hrs : η' = aeval η' R1 + algebraMap k Ω c * aeval η' R2 := by
    have := aeval_eq_zero_of_root_minpoly h' (Φ := X - R1 - C (algebraMap k (fractionField S) c) * R2)
      (by simp only [_root_.map_sub, _root_.map_mul, aeval_X, aeval_C, hR1, hR2, hcK]; ring)
    simp only [_root_.map_sub, _root_.map_mul, aeval_X, aeval_C, hcK] at this
    linear_combination this

  set ψ : Polynomial S →+* Polynomial (fractionField S) :=
    (Polynomial.compRingHom R1).comp (mapRingHom (toFractionField S)) with hψdef
  have hψ0 : ∀ (x : Ω) (P : Polynomial S), aeval x (ψ P) = aeval (aeval x R1) P := by
    intro x P
    simp only [hψdef, RingHom.comp_apply, coe_mapRingHom, Polynomial.coe_compRingHom_apply]
    rw [aeval_comp, aeval_map_toFractionField]
  have hψ : ∀ x : Ω, (aeval x).toRingHom.comp ψ = (aeval (aeval x R1)).toRingHom :=
    fun x => RingHom.ext (hψ0 x)
  have key3 : ∀ x : Ω, aeval x (B.eval₂ ψ R2) =
      eval (aeval x R2) (B.map (aeval (aeval x R1)).toRingHom) := by
    intro x
    have := Polynomial.hom_eval₂ B ψ (aeval x).toRingHom R2
    rw [hψ x] at this
    rw [eval_map]; exact this
  have hsr : (B.map (aeval (aeval η' R1)).toRingHom).IsRoot (aeval η' R2) := by
    have h0 : aeval (η1 + algebraMap k Ω c * η2) (B.eval₂ ψ R2) = 0 := by
      rw [key3, hR1, hR2]; exact hroot
    have := aeval_eq_zero_of_root_minpoly h' h0
    rwa [key3] at this
  by_cases hr1 : aeval η' R1 = η1
  · have hs : (B.map (aeval η1).toRingHom).IsRoot (aeval η' R2) := by rw [← hr1]; exact hsr
    have hsne : aeval η' R2 ≠ η2 := by intro h; apply hne; rw [hrs, hr1, h]
    have hG2c : ∀ i, ‖(B.map (aeval η1).toRingHom).coeff i‖ ≤ 1 := fun i => by
      rw [coeff_map]; exact norm_aeval_le_one_of_bounded hS _ hη1.le
    have hs1 : ‖aeval η' R2‖ ≤ 1 := norm_le_one_of_isRoot_monic (hB.map _) hG2c hs
    have hs2 : ‖aeval η' R2‖ = 1 := le_antisymm hs1 (not_lt.1 fun hlt =>
      hsne (eq_of_isRoot_of_norm_lt_one _ hG2c (by rw [coeff_map]; exact hB1) hs hroot hlt hη2))
    have hcs : ‖algebraMap k Ω c * aeval η' R2‖ = 1 := by rw [norm_mul, htriv1 c hc0, hs2, one_mul]
    rw [hrs, hr1, add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hcs]; exact hη1.ne'),
      hcs]
    exact max_eq_left hη1.le
  · rw [hrs]; exact hc _ _ hr hsr hr1

end C

end Foliation.Curves.Local.Derivations
