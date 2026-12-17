import Desingularization.LogResolution.PurelyInseparableApproximation.TateFractionField
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateFractionField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

noncomputable abbrev nontriviallyNormedFieldOfClosure (Pc : Subfield H) (x : H) (hx : x ∈ Pc) (h2 : 1 < ‖x‖) :
    NontriviallyNormedField Pc :=
  { SubfieldClass.toNormedField Pc with non_trivial := ⟨⟨x, hx⟩, h2⟩ }

noncomputable def tateFractionFieldInClosure (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) : Subfield Pc :=
  (tateFractionField P w).comap Pc.subtype

def fractionRelations {ι : Type} [Fintype ι] (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) (z : ι → H) :
    Set (ι → Pc) :=
  {v | (∀ j, ((v j : Pc) : H) ∈ tateFractionField P w) ∧ ∑ j, ((v j : Pc) : H) * z j = 0}

theorem mem_span_fractionRelations_of_sum_mul_eq_zero {s : ℕ} {κ : Type} [Fintype κ] (hP : IsClosed (P : Set H)) (hG : IsGaussVariables P w)
    (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r)
    {Pc : Subfield H} (hPc : (Pc : Set H) = closure (adjoinVariables P w : Set H)) {A : Subring H}
    {b : Fin s → H} (hb : ∀ i, b i ∈ A ∧ ‖b i‖ ≤ 1) (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A)
    (hctl : ∀ y ∈ A, ∃ c : Fin s → H, (∀ i, MemTateAlgebra P w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)
    (t : κ → H) (ht : ∀ k, t k ∈ A ∧ ‖t k‖ ≤ 1) (γ : Fin s ⊕ κ → Pc)
    (hγ : ∑ j, ((γ j : Pc) : H) * Sum.elim b t j = 0) :
    γ ∈ Submodule.span Pc (fractionRelations P w Pc (Sum.elim b t)) := by
  obtain ⟨x, hxP, hx2⟩ := hnorm 2 (by norm_num)
  have hcl0 : IsClosed (Pc : Set H) := by rw [hPc]; exact isClosed_closure
  have h2 : 1 < ‖x‖ := by rw [hx2]; norm_num
  letI := nontriviallyNormedFieldOfClosure Pc x (subfield_subset_closure_adjoinVariables hPc hxP) h2
  haveI : CompleteSpace Pc := by exact hcl0.completeSpace_coe
  have hcl := Submodule.closed_of_finiteDimensional (Submodule.span Pc (fractionRelations P w Pc (Sum.elim b t)))
  refine hcl.closure_subset ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr, hrz, hrγ⟩ := exists_approx_relation_in_tateFractionField hP hG hPc hb hTA hctl t ht (fun j => (γ j : H))
    (fun j => (γ j).2) hγ hε
  refine ⟨fun j => ⟨r j, (hr j).2⟩, Submodule.subset_span ⟨fun j => (hr j).1, hrz⟩, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro j
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
  exact hrγ j

theorem sum_retraction_mul_eq_zero_of_mem_span_fractionRelations {ι : Type} [Fintype ι] {Pc : Subfield H} (z : ι → H)
    (l : Pc →ₗ[tateFractionFieldInClosure P w Pc] tateFractionFieldInClosure P w Pc) (γ : ι → Pc)
    (hγ : γ ∈ Submodule.span Pc (fractionRelations P w Pc z)) :
    ∑ j, (((l (γ j) : Pc) : H)) * z j = 0 := by
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hγ
  have hg : ∀ k j, (((g k : ι → Pc) j : Pc) : H) ∈ tateFractionField P w := fun k j => (g k).2.1 j
  have hg2 : ∀ k, ∑ j, ((((g k : ι → Pc) j : Pc) : H)) * z j = 0 := fun k => (g k).2.2
  have hγj : ∀ j, γ j = ∑ k, (⟨(g k : ι → Pc) j, hg k j⟩ : tateFractionFieldInClosure P w Pc) • f k := by
    intro j
    rw [← hfg, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Subfield.smul_def, smul_eq_mul, mul_comm]
  have hl : ∀ j, (((l (γ j) : Pc) : H)) =
      ∑ k, (((g k : ι → Pc) j : Pc) : H) * (((l (f k) : Pc) : H)) := by
    intro j
    rw [hγj j, map_sum]
    simp only [map_smul, smul_eq_mul]
    push_cast
    rfl
  simp only [hl, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have e : ∑ j, (((g k : ι → Pc) j : Pc) : H) * (((l (f k) : Pc) : H)) * z j
      = (((l (f k) : Pc) : H)) * ∑ j, (((g k : ι → Pc) j : Pc) : H) * z j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, hg2 k, mul_zero]

end Desingularization.LogResolution.DeckTransformations.TateFractionField
