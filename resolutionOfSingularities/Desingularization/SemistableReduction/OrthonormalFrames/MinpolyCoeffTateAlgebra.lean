import Desingularization.SemistableReduction.OrthonormalFrames.TateIntegers
open scoped NNReal Topology
open Filter Polynomial

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TateClosure
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

theorem minpoly_coeff_memTateAlgebra (hP3 : UniversalPolydiscs.MemClosurePolynomialsOfLeadingForms.{u}) {s : ℕ} (hP : IsClosed (P : Set H))
    (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r) (hG : IsGaussVariables P w)
    {Pc : Subfield H} (hPc : (Pc : Set H) = closure (adjoinSubfield P w : Set H)) {A : Subring H}
    {b : Fin s → H} (hb : ∀ i, b i ∈ A ∧ ‖b i‖ ≤ 1) (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A)
    (hctl : ∀ y ∈ A, ∃ c : Fin s → H, (∀ i, MemTateAlgebra P w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)
    {y : H} (hyA : y ∈ A) (hy1 : ‖y‖ ≤ 1) (i : ℕ) :
    MemTateAlgebra P w 1 (((minpoly Pc y).coeff i : Pc) : H) := by
  letI := algebraTateIntegers P w Pc
  haveI := isScalarTower_tateIntegers P w Pc
  let Ao : Subalgebra (tateIntegers P w Pc) H :=
    { carrier := {x | x ∈ A ∧ ‖x‖ ≤ 1}
      mul_mem' := fun ha hb => ⟨A.mul_mem ha.1 hb.1, by
        rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
      add_mem' := fun ha hb => ⟨A.add_mem ha.1 hb.1,
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
      algebraMap_mem' := fun r => ⟨mem_subring_of_mem_tateClosure hP hG hTA r.2.1, r.2.2⟩ }
  have hspan : Subalgebra.toSubmodule Ao = Submodule.span (tateIntegers P w Pc) (Set.range b) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨c, hc, hcx⟩ := hctl x hx.1
      have hcT : ∀ j, c j ∈ tateClosure P w := fun j => mem_tateClosure_of_memTateAlgebra hG.1 (hc j)
      have hc1 : ∀ j, ‖c j‖ ≤ 1 := fun j => (norm_le_of_memTateAlgebra hG.1 (hc j)).trans hx.2
      let r : Fin s → tateIntegers P w Pc := fun j => ⟨⟨c j, tateClosure_subset_closure_adjoinSubfield hPc (hcT j)⟩, hcT j, hc1 j⟩
      have e : x = ∑ j, r j • b j := by
        rw [hcx]; exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩; exact hb j
  have hFG : (Subalgebra.toSubmodule Ao).FG := by
    rw [hspan]; exact Submodule.fg_span (Set.finite_range b)
  have hintRO : IsIntegral (tateIntegers P w Pc) y := IsIntegral.of_mem_of_fg Ao hFG y ⟨hyA, hy1⟩
  have hint : IsIntegral Pc y := hintRO.tower_top
  obtain ⟨p, hp, hpy⟩ := hintRO
  have hdvd : minpoly Pc y ∣ p.map (algebraMap (tateIntegers P w Pc) Pc) := by
    apply minpoly.dvd Pc y
    rw [aeval_map_algebraMap, aeval_def]; exact hpy
  have hcI : IsIntegral (tateIntegers P w Pc) ((minpoly Pc y).coeff i) :=
    Polynomial.isIntegral_coeff_of_dvd p _ hp (minpoly.monic hint) hdvd i
  have hcH : IsIntegral (tateIntegers P w Pc) (((minpoly Pc y).coeff i : Pc) : H) :=
    hcI.map (IsScalarTower.toAlgHom (tateIntegers P w Pc) Pc H)
  obtain ⟨q, hq, hqa⟩ := hcH
  have hqa' : aeval (((minpoly Pc y).coeff i : Pc) : H) q = 0 := by rw [aeval_def]; exact hqa
  have hF := minpoly_coeff_mem_fractionFieldTate hP hG hnorm hPc hb hTA hctl hyA hy1 hint i
  obtain ⟨c, hc, hc0, hcN⟩ := exists_mul_pow_mem_tateClosure_of_aeval_monic_eq_zero hF q hq hqa'
  have haT := mem_tateClosure_of_mul_pow_mem hP3 hG hnorm hPc ((minpoly Pc y).coeff i).2 hc hc0 hcN
  exact memTateAlgebra_mono (memTateAlgebra_norm_of_mem_tateClosure hP hG haT) (norm_le_one_of_aeval_monic_eq_zero q hq hqa')

end Desingularization.SemistableReduction.AffinoidFrames.TateClosure
