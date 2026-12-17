import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentLift
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {l : ℕ}

noncomputable def laurentEval (B : Subalgebra k K) (v : Fin l → K') (hv : ∀ i, v i ≠ 0) : LaurentRing B l →+* K' :=
  laurentLift ((algebraMap K K').comp (algebraMap B K)) (fun i => Units.mk0 (v i) (hv i))

theorem laurentEval_single (B : Subalgebra k K) {v : Fin l → K'} (hv : ∀ i, v i ≠ 0) (d : Fin l →₀ ℤ) (β : B) :
    laurentEval B v hv (AddMonoidAlgebra.single d β) = algebraMap K K' (β : K) * laurentMonomial v d := by
  rw [laurentEval, laurentLift_single]
  simp [laurentMonomial]

theorem mul_laurentEval_single_mem_piece (G : TorusGrading k K' l) (B : Subalgebra k K) {v : Fin l → K'} (hv : ∀ i, v i ≠ 0)
    (hdeg : ∀ i, v i ∈ G.pc (Pi.single i 1)) (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (F : K)
    (d : Fin l →₀ ℤ) (β : B) : algebraMap K K' F * laurentEval B v hv (AddMonoidAlgebra.single d β) ∈ G.pc (⇑d) := by
  rw [laurentEval_single, ← mul_assoc]
  have := G.mul 0 _ _ _ (G.mul 0 0 _ _ (hK F) (hK β)) (laurentMonomial_mem_piece G hv hdeg d)
  simpa using this

theorem laurentEval_injective (G : TorusGrading k K' l) (B : Subalgebra k K) {v : Fin l → K'} (hv : ∀ i, v i ≠ 0)
    (hdeg : ∀ i, v i ∈ G.pc (Pi.single i 1)) (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0) :
    Function.Injective (laurentEval B v hv) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  rw [map_eq_sum_single_coeff] at hf
  have h := eq_zero_of_sum_eq_zero_of_injOn_degree G f.coeff.support (fun d => ⇑d) (DFunLike.coe_injective.injOn) _
    (fun d _ => by simpa using mul_laurentEval_single_mem_piece G B hv hdeg hK 1 d (f.coeff d)) hf
  have hc : ∀ d ∈ f.coeff.support, f.coeff d = 0 := by
    intro d hd
    have e := h d hd
    rw [laurentEval_single, mul_eq_zero, or_iff_left (laurentMonomial_ne_zero hv d), map_eq_zero_iff _ (algebraMap K K').injective] at e
    exact Subtype.ext e
  rw [eq_sum_single_coeff f]
  exact Finset.sum_eq_zero fun d hd => by rw [hc d hd, AddMonoidAlgebra.single_zero]

theorem mul_laurentEval_single_coeff_of_mul_laurentEval_eq (G : TorusGrading k K' l) (B : Subalgebra k K) {v : Fin l → K'} (hv : ∀ i, v i ≠ 0)
    (hdeg : ∀ i, v i ∈ G.pc (Pi.single i 1)) (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (F : K)
    (f g : LaurentRing B l) (h : algebraMap K K' F * laurentEval B v hv f = laurentEval B v hv g) (d : Fin l →₀ ℤ) :
    algebraMap K K' F * laurentEval B v hv (AddMonoidAlgebra.single d (f.coeff d)) =
      laurentEval B v hv (AddMonoidAlgebra.single d (g.coeff d)) := by
  classical
  set T := f.coeff.support ∪ g.coeff.support
  have hexp : ∀ q : LaurentRing B l, q.coeff.support ⊆ T →
      laurentEval B v hv q = ∑ e ∈ T, laurentEval B v hv (AddMonoidAlgebra.single e (q.coeff e)) := by
    intro q hq
    rw [map_eq_sum_single_coeff]
    refine Finset.sum_subset hq fun e _ he => ?_
    rw [Finsupp.notMem_support_iff.1 he, AddMonoidAlgebra.single_zero, map_zero]
  rw [hexp f Finset.subset_union_left, hexp g Finset.subset_union_right, Finset.mul_sum,
    ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  by_cases hd : d ∈ T
  · have := eq_zero_of_sum_eq_zero_of_injOn_degree G T (fun d => ⇑d) (DFunLike.coe_injective.injOn) _
      (fun e _ => Submodule.sub_mem _ (mul_laurentEval_single_mem_piece G B hv hdeg hK F e _)
        (by simpa using mul_laurentEval_single_mem_piece G B hv hdeg hK 1 e (g.coeff e))) h d hd
    exact sub_eq_zero.1 this
  · have hf : f.coeff d = 0 := Finsupp.notMem_support_iff.1 fun h' => hd (Finset.mem_union_left _ h')
    have hg : g.coeff d = 0 := Finsupp.notMem_support_iff.1 fun h' => hd (Finset.mem_union_right _ h')
    rw [hf, hg, AddMonoidAlgebra.single_zero, map_zero, mul_zero]

theorem laurentMonomial_mem_of_mem_of_inv_mem {R : Subalgebra k K'} {v : Fin l → K'} (hvR : ∀ i, v i ∈ R) (hviR : ∀ i, (v i)⁻¹ ∈ R)
    (d : Fin l →₀ ℤ) : laurentMonomial v d ∈ R :=
  Subalgebra.prod_mem _ fun i _ => Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.zpow_mem_of_mem_of_inv_mem (hvR i) (hviR i) (d i)

theorem mem_comapBase {R : Subalgebra k K'} {β : K} : β ∈ comapBase (K := K) R ↔ algebraMap K K' β ∈ R := by
  unfold comapBase
  rw [Subalgebra.mem_comap, IsScalarTower.coe_toAlgHom']

theorem exists_laurentEval_eq_with_single_mem_of_isHomogeneous (G : TorusGrading k K' l) {v : Fin l → K'} (hv : ∀ i, v i ≠ 0)
    (hdeg : ∀ i, v i ∈ G.pc (Pi.single i 1)) (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0)
    (hgen : IntermediateField.adjoin K (Set.range v) = ⊤) {R A : Subalgebra k K'} (hvR : ∀ i, v i ∈ R)
    (hviR : ∀ i, (v i)⁻¹ ∈ R) (hAR : A ≤ R) (hinv : G.IsHomogeneous A) :
    ∀ a ∈ A, ∃ f : LaurentRing (comapBase (K := K) R) l, laurentEval (comapBase (K := K) R) v hv f = a ∧
      ∀ d, laurentEval (comapBase (K := K) R) v hv (AddMonoidAlgebra.single d (f.coeff d)) ∈ A := by
  intro a ha
  have ha' := hinv (show a ∈ Subalgebra.toSubmodule A from ha)
  refine Submodule.iSup_induction (fun d => G.pc d ⊓ Subalgebra.toSubmodule A)
    (motive := fun x => ∃ f : LaurentRing (comapBase (K := K) R) l, laurentEval (comapBase (K := K) R) v hv f = x ∧
      ∀ d, laurentEval (comapBase (K := K) R) v hv (AddMonoidAlgebra.single d (f.coeff d)) ∈ A) ha' ?_ ?_ ?_
  · intro d' x hx
    obtain ⟨hxp, hxA⟩ := Submodule.mem_inf.1 hx
    set d : Fin l →₀ ℤ := Finsupp.equivFunOnFinite.symm d' with hd
    have hdd : ⇑d = d' := by rw [hd]; simp
    obtain ⟨β, hβ⟩ := exists_eq_algebraMap_mul_laurentMonomial_of_mem_piece G v hv hdeg hK hgen d (hdd ▸ hxp)
    have hβR : algebraMap K K' β ∈ R := by
      have e : algebraMap K K' β = x * laurentMonomial v (-d) := by
        rw [laurentMonomial_neg hv, hβ, mul_inv_cancel_right₀ (laurentMonomial_ne_zero hv d)]
      rw [e]
      exact R.mul_mem (hAR hxA) (laurentMonomial_mem_of_mem_of_inv_mem hvR hviR _)
    refine ⟨AddMonoidAlgebra.single d ⟨β, mem_comapBase.2 hβR⟩, ?_, fun e => ?_⟩
    · rw [laurentEval_single, hβ]
    · classical
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        rw [laurentEval_single, ← hβ]; exact hxA
      · rw [AddMonoidAlgebra.single_zero, map_zero]; exact A.zero_mem
  · exact ⟨0, map_zero _, fun d => by
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.single_zero, map_zero]
      exact A.zero_mem⟩
  · rintro x y ⟨f, hf, hfA⟩ ⟨g, hg, hgA⟩
    refine ⟨f + g, by rw [map_add, hf, hg], fun d => ?_⟩
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.single_add, map_add]
    exact A.add_mem (hfA d) (hgA d)
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
