import Foliation.Curves.LocalToGlobal.MonomialUnits

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem isUnitMulMonomial_prod {St : Subalgebra k E} {r : ℕ} {xp : Fin r → E} {ι : Type*} (s : Finset ι) (f : ι → E)
    (hf : ∀ i ∈ s, IsUnitMulMonomial St xp (f i)) : IsUnitMulMonomial St xp (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsUnitMulMonomial St xp) (fun _ _ ha hb => isUnitMulMonomial_mul ha hb)
    ⟨1, 0, St.one_mem, one_ne_zero, by rw [inv_one]; exact St.one_mem, by simp⟩ hf

theorem isIntegral_algEquiv_apply (K : IntermediateField k E) (A : Subalgebra k E) (hAK : ∀ a ∈ A, a ∈ K) (σ : E ≃ₐ[K] E) {x : E}
    (hx : IsIntegral A x) : IsIntegral A (σ x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p, hp, ?_⟩
  have e : (σ.toRingHom).comp (algebraMap A E) = algebraMap A E :=
    RingHom.ext fun a => σ.commutes ⟨(a : E), hAK _ a.2⟩
  have := Polynomial.hom_eval₂ p (algebraMap A E) σ.toRingHom x
  rw [e, hpx, map_zero] at this
  exact this.symm

section

variable {S : StrictHenselianSetting k Ω E}

theorem up_mem_awaySubalgebra_of_mem_adjoin (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (B : Subalgebra k E) (j : ℕ)
    (hB : ∀ p : S.CoordIndex, S.residueCoordLift p ∈ B) {z : Ω}
    (hz : z ∈ Algebra.adjoin k (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪
      {v | ∃ q : S.extendedTower.Index, q.1.val < j ∧ S.extendedTower.elemAt q = v})) : z ∈ algClosureInCompletion S.residueField ∧ S.residueEvalInv z ∈ B := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨q, -, rfl⟩
    · exact ⟨Foliation.Curves.LocalToGlobal.mem_algClosureInCompletion_of_mem_residueField (Foliation.Curves.LocalToGlobal.residueCoord_mem_residueField hS h1 (.inl i)), by
        rw [show S.frame.valueCoord i = S.residueCoord (.inl i) from rfl, Foliation.Curves.LocalToGlobal.residueEvalInv_residueCoord hS h1]; exact hB _⟩
    · exact ⟨Foliation.Curves.LocalToGlobal.mem_algClosureInCompletion_of_mem_residueField (Foliation.Curves.LocalToGlobal.residueCoord_mem_residueField hS h1 (.inr (.inl i))), by
        rw [show S.frame.residueCoord i = S.residueCoord (.inr (.inl i)) from rfl, Foliation.Curves.LocalToGlobal.residueEvalInv_residueCoord hS h1]; exact hB _⟩
    · exact ⟨Foliation.Curves.LocalToGlobal.mem_algClosureInCompletion_of_mem_residueField (Foliation.Curves.LocalToGlobal.residueCoord_mem_residueField hS h1 (.inr (.inr q))), by
        rw [show S.extendedTower.elemAt q = S.residueCoord (.inr (.inr q)) from rfl, Foliation.Curves.LocalToGlobal.residueEvalInv_residueCoord hS h1]; exact hB _⟩
  | algebraMap r => exact ⟨(algClosureInCompletion S.residueField).algebraMap_mem r, by rw [up_algebraMap' h1 hS]; exact B.algebraMap_mem r⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, by rw [LiftAlgebra.up_add h1 hS hx.1 hy.1]; exact B.add_mem hx.2 hy.2⟩
  | mul x y _ _ hx hy => exact ⟨mul_mem hx.1 hy.1, by rw [LiftAlgebra.up_mul h1 hS hx.1 hy.1]; exact B.mul_mem hx.2 hy.2⟩

theorem isIntegral_up_of_isIntegral_adjoin (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (B : Subalgebra k E) (j : ℕ)
    (hB : ∀ p : S.CoordIndex, S.residueCoordLift p ∈ B) {y : Ω} (hy : y ∈ algClosureInCompletion S.residueField)
    (hint : IsIntegral (Algebra.adjoin k (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪
      {v | ∃ q : S.extendedTower.Index, q.1.val < j ∧ S.extendedTower.elemAt q = v})) y) :
    ∃ p : Polynomial E, p.Monic ∧ (∀ i, p.coeff i ∈ B) ∧ p.eval (S.residueEvalInv y) = 0 := by
  set G := Algebra.adjoin k (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪
      {v | ∃ q : S.extendedTower.Index, q.1.val < j ∧ S.extendedTower.elemAt q = v})
  have hG := fun (z : G) => up_mem_awaySubalgebra_of_mem_adjoin hS h1 B j hB z.2
  let upG : G →+* E :=
    { toFun := fun z => S.residueEvalInv z
      map_one' := LiftAlgebra.up_one h1 hS
      map_mul' := fun a b => LiftAlgebra.up_mul h1 hS (hG a).1 (hG b).1
      map_zero' := LiftAlgebra.up_zero h1 hS
      map_add' := fun a b => LiftAlgebra.up_add h1 hS (hG a).1 (hG b).1 }
  obtain ⟨f, hf, hfy⟩ := hint
  refine ⟨f.map upG, hf.map _, fun i => by rw [Polynomial.coeff_map]; exact (hG _).2, ?_⟩
  have hsum : S.residueEvalInv (Polynomial.aeval y f) = (f.map upG).eval (S.residueEvalInv y) := by
    have hn : (f.map upG).natDegree < f.natDegree + 1 := Nat.lt_succ_of_le Polynomial.natDegree_map_le
    rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range' hn, Foliation.Curves.LocalToGlobal.residueEvalInv_sum hS h1 _ _ (fun i _ => ?_)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_map, Algebra.smul_def]
      show S.residueEvalInv ((f.coeff i : Ω) * y ^ i) = _
      rw [LiftAlgebra.up_mul h1 hS (hG (f.coeff i)).1 (pow_mem hy i), LiftAlgebra.up_pow h1 hS hy]
      rfl
    · rw [Algebra.smul_def]; exact mul_mem (hG (f.coeff i)).1 (pow_mem hy i)
  rw [← hsum]
  have : Polynomial.aeval y f = 0 := hfy
  rw [this, LiftAlgebra.up_zero h1 hS]

end

end Foliation.Curves.LocalToGlobal
