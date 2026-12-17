import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.IntegralElementsBounded
open scoped NNReal Topology
open Filter Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

theorem coeff_mem_tateAlgebra (hP3 : HullDynamics.cubicPolynomial.{u}) {s : ℕ} (hP : IsClosed (P : Set H))
    (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r) (hG : GaussLemma P w)
    {Pc : Subfield H} (hPc : (Pc : Set H) = closure (Rationality P w : Set H)) {A : Subring H}
    {b : Fin s → H} (hb : ∀ i, b i ∈ A ∧ ‖b i‖ ≤ 1) (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A)
    (hctl : ∀ y ∈ A, ∃ c : Fin s → H, (∀ i, MemTateAlgebra P w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)
    {y : H} (hyA : y ∈ A) (hy1 : ‖y‖ ≤ 1) (i : ℕ) :
    MemTateAlgebra P w 1 (((minpoly Pc y).coeff i : Pc) : H) := by
  letI := algebraIntegerRing P w Pc
  haveI := isScalarTower_integers P w Pc
  let Ao : Subalgebra (integerRing P w Pc) H :=
    { carrier := {x | x ∈ A ∧ ‖x‖ ≤ 1}
      mul_mem' := fun ha hb => ⟨A.mul_mem ha.1 hb.1, by
        rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
      add_mem' := fun ha hb => ⟨A.add_mem ha.1 hb.1,
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
      algebraMap_mem' := fun r => ⟨tateAlgebra_subset hP hG hTA r.2.1, r.2.2⟩ }
  have hspan : Subalgebra.toSubmodule Ao = Submodule.span (integerRing P w Pc) (Set.range b) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨c, hc, hcx⟩ := hctl x hx.1
      have hcT : ∀ j, c j ∈ tateAlgebra P w := fun j => mem_tateAlgebra_of_inTateAlgebra hG.1 (hc j)
      have hc1 : ∀ j, ‖c j‖ ≤ 1 := fun j => (inTateAlgebra_norm_le hG.1 (hc j)).trans hx.2
      let r : Fin s → integerRing P w Pc := fun j => ⟨⟨c j, tateAlgebra_sub_const hPc (hcT j)⟩, hcT j, hc1 j⟩
      have e : x = ∑ j, r j • b j := by
        rw [hcx]; exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩; exact hb j
  have hFG : (Subalgebra.toSubmodule Ao).FG := by
    rw [hspan]; exact Submodule.fg_span (Set.finite_range b)
  have hintRO : IsIntegral (integerRing P w Pc) y := IsIntegral.of_mem_of_fg Ao hFG y ⟨hyA, hy1⟩
  have hint : IsIntegral Pc y := hintRO.tower_top
  obtain ⟨p, hp, hpy⟩ := hintRO
  have hdvd : minpoly Pc y ∣ p.map (algebraMap (integerRing P w Pc) Pc) := by
    apply minpoly.dvd Pc y
    rw [aeval_map_algebraMap, aeval_def]; exact hpy
  have hcI : IsIntegral (integerRing P w Pc) ((minpoly Pc y).coeff i) :=
    Polynomial.isIntegral_coeff_of_dvd p _ hp (minpoly.monic hint) hdvd i
  have hcH : IsIntegral (integerRing P w Pc) (((minpoly Pc y).coeff i : Pc) : H) :=
    hcI.map (IsScalarTower.toAlgHom (integerRing P w Pc) Pc H)
  obtain ⟨q, hq, hqa⟩ := hcH
  have hqa' : aeval (((minpoly Pc y).coeff i : Pc) : H) q = 0 := by rw [aeval_def]; exact hqa
  have hF := minpoly_coeff_mem_subfield hP hG hnorm hPc hb hTA hctl hyA hy1 hint i
  obtain ⟨c, hc, hc0, hcN⟩ := bounded_of_isIntegral hF q hq hqa'
  have haT := mem_tateAlgebra_of_bounded hP3 hG hnorm hPc ((minpoly Pc y).coeff i).2 hc hc0 hcN
  exact inTateAlgebra_mono (inTateAlgebra_of_mem hP hG haT) (norm_le_one_of_isRoot q hq hqa')

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra
