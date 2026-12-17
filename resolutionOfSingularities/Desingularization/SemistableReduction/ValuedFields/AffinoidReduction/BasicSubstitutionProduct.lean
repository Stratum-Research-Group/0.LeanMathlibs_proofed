import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.DivisionWithRemainder
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion

variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P]

theorem remainder_eq_zero (hP : LargeAction k P) {f : series j P} (hf : IsBounded f) (a : Fin j) {b : P} (hb : ‖b‖ < 1)
    (h : ∀ x, IsInDomain x → evalAt (Function.update x a b) f = 0) : boundedRing a b f = 0 :=
  eq_zero_of_forall_evalAt_eq_zero_of_large hP (bdd_remainder hf a hb.le) (fun x hx => by rw [eval_remainder hf a hb hx]; exact h x hx)

theorem quotient_prod (hP : LargeAction k P) (a : Fin j) (s : Finset P) (hs : ∀ b ∈ s, ‖b‖ < 1) :
    ∀ f : series j P, IsBounded f → (∀ b ∈ s, ∀ x, IsInDomain x → evalAt (Function.update x a b) f = 0) →
    ∃ q, IsBounded q ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm q ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f ∧ f = (∏ b ∈ s, (X a - C b)) * q := by
  classical
  induction s using Finset.induction_on with
  | empty => intro f hf _; exact ⟨f, hf, le_rfl, by simp⟩
  | insert b0 s hb0 ih =>
    intro f hf hv
    have hb0' : ‖b0‖ < 1 := hs b0 (Finset.mem_insert_self _ _)
    have hR := remainder_eq_zero hP hf a hb0' (hv b0 (Finset.mem_insert_self _ _))
    have hfe := quotient_mul_add_remainder hf a hb0'
    rw [hR, zero_add] at hfe
    have hD := bdd_quotient hf a hb0'.le
    obtain ⟨q, hq, hqs, hDe⟩ := ih (fun b hb => hs b (Finset.mem_insert_of_mem hb)) (divisorBound a b0 f) hD
      (fun b hb x hx => by
        have hbne : b ≠ b0 := fun h => hb0 (h ▸ hb)
        have hb' : ‖b‖ < 1 := hs b (Finset.mem_insert_of_mem hb)
        have hy := mem_domain_update hx a hb'
        have e := hv b (Finset.mem_insert_of_mem hb) x hx
        rw [hfe, eval_mul hy (hasBoundedCoeffs_sub (hasBoundedCoeffs_X a) (hasBoundedCoeffs_C b0)) hD,
          eval_sub hy (hasBoundedCoeffs_X a) (hasBoundedCoeffs_C b0), eval_X, eval_C, Function.update_self] at e
        exact (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hbne))
    refine ⟨q, hq, hqs.trans (supNorm_quotient_le hf a hb0'.le), ?_⟩
    rw [Finset.prod_insert hb0, mul_assoc, ← hDe]; exact hfe

theorem prod_basicSubst_polynomial (p : ℕ) [hp : Fact p.Prime] [CharP P p] (π : P) (hπ : π ≠ 0) :
    (∏ c : ZMod p, (Polynomial.X - Polynomial.C (ZMod.castHom (dvd_refl p) P c * π))) =
      Polynomial.X ^ p - Polynomial.C (π ^ (p - 1)) * Polynomial.X := by
  classical
  set ψ := ZMod.castHom (dvd_refl p) P
  set F : Polynomial P := Polynomial.X ^ p - Polynomial.C (π ^ (p - 1)) * Polynomial.X with hFdef
  have hp1 : 1 < p := hp.out.one_lt
  have hlt : (Polynomial.C (π ^ (p - 1)) * Polynomial.X).natDegree < (Polynomial.X ^ p : Polynomial P).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) hp1
  have hmon : F.Monic := by
    apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow p)
    exact Polynomial.degree_lt_degree hlt
  have hdeg : F.natDegree = p := by
    rw [hFdef, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hinj : Function.Injective fun c : ZMod p => ψ c * π := by
    intro c c' h
    exact ψ.injective (mul_right_cancel₀ hπ h)
  set S : Multiset P := Finset.univ.val.map fun c : ZMod p => ψ c * π
  have hSn : S.Nodup := Finset.univ.nodup.map hinj
  have hF0 : F ≠ 0 := hmon.ne_zero
  have hroot : ∀ c : ZMod p, F.IsRoot (ψ c * π) := by
    intro c
    have hc : ψ c ^ p = ψ c := by rw [← map_pow, ZMod.pow_card]
    simp only [hFdef, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    rw [mul_pow, hc, mul_comm (ψ c) π, ← mul_assoc, pow_sub_one_mul hp.out.ne_zero]
    ring
  have hle : S ≤ F.roots := by
    rw [Multiset.le_iff_subset hSn]
    intro x hx
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx
    exact (Polynomial.mem_roots hF0).2 (hroot c)
  have hcard : Multiset.card S = p := by simp [S, ZMod.card]
  have hSr : S = F.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [hcard, ← hdeg]; exact Polynomial.card_roots' F)
  have hrc : Multiset.card F.roots = F.natDegree := by rw [← hSr, hcard, hdeg]
  have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hrc
  rw [← hSr, Multiset.map_map] at this
  rw [Finset.prod_eq_multiset_prod]
  exact this

theorem prod_basicSubst (p : ℕ) [Fact p.Prime] [CharP P p] (a : Fin j) (π : P) (hπ : π ≠ 0) :
    (∏ c : ZMod p, ((X a : series j P) - C (ZMod.castHom (dvd_refl p) P c * π))) =
      (X a : series j P) ^ p - C (π ^ (p - 1)) * X a := by
  have h := congrArg (Polynomial.aeval (R := P) (X a : series j P)) (prod_basicSubst_polynomial p π hπ)
  simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_mul, map_pow,
    algebraMap_powerSeries] at h
  simpa only [map_mul, map_pow] using h

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion
