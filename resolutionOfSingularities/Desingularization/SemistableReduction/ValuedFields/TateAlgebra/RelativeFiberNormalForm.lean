import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.RelativeClosureDense
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

noncomputable abbrev nonTrivialNormalForm (Pc : Subfield H) (x : H) (hx : x ∈ Pc) (h2 : 1 < ‖x‖) :
    NontriviallyNormedField Pc :=
  { SubfieldClass.toNormedField Pc with non_trivial := ⟨⟨x, hx⟩, h2⟩ }

noncomputable def specialFiber (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) : Subfield Pc :=
  (fiberTotal P w).comap Pc.subtype

def relativeFiber {ι : Type} [Fintype ι] (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) (z : ι → H) :
    Set (ι → Pc) :=
  {v | (∀ j, ((v j : Pc) : H) ∈ fiberTotal P w) ∧ ∑ j, ((v j : Pc) : H) * z j = 0}

theorem relative_span {s : ℕ} {κ : Type} [Fintype κ] (hP : IsClosed (P : Set H)) (hG : GaussLemma P w)
    (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r)
    {Pc : Subfield H} (hPc : (Pc : Set H) = closure (Rationality P w : Set H)) {A : Subring H}
    {b : Fin s → H} (hb : ∀ i, b i ∈ A ∧ ‖b i‖ ≤ 1) (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A)
    (hctl : ∀ y ∈ A, ∃ c : Fin s → H, (∀ i, MemTateAlgebra P w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)
    (t : κ → H) (ht : ∀ k, t k ∈ A ∧ ‖t k‖ ≤ 1) (γ : Fin s ⊕ κ → Pc)
    (hγ : ∑ j, ((γ j : Pc) : H) * Sum.elim b t j = 0) :
    γ ∈ Submodule.span Pc (relativeFiber P w Pc (Sum.elim b t)) := by
  obtain ⟨x, hxP, hx2⟩ := hnorm 2 (by norm_num)
  have hcl0 : IsClosed (Pc : Set H) := by rw [hPc]; exact isClosed_closure
  have h2 : 1 < ‖x‖ := by rw [hx2]; norm_num
  letI := nonTrivialNormalForm Pc x (polynomial_sub_const hPc hxP) h2
  haveI : CompleteSpace Pc := by exact hcl0.completeSpace_coe
  have hcl := Submodule.closed_of_finiteDimensional (Submodule.span Pc (relativeFiber P w Pc (Sum.elim b t)))
  refine hcl.closure_subset ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr, hrz, hrγ⟩ := relativeClosure_dense hP hG hPc hb hTA hctl t ht (fun j => (γ j : H))
    (fun j => (γ j).2) hγ hε
  refine ⟨fun j => ⟨r j, (hr j).2⟩, Submodule.subset_span ⟨fun j => (hr j).1, hrz⟩, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro j
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
  exact hrγ j

theorem relativeCoeff_mem {ι : Type} [Fintype ι] {Pc : Subfield H} (z : ι → H)
    (l : Pc →ₗ[specialFiber P w Pc] specialFiber P w Pc) (γ : ι → Pc)
    (hγ : γ ∈ Submodule.span Pc (relativeFiber P w Pc z)) :
    ∑ j, (((l (γ j) : Pc) : H)) * z j = 0 := by
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hγ
  have hg : ∀ k j, (((g k : ι → Pc) j : Pc) : H) ∈ fiberTotal P w := fun k j => (g k).2.1 j
  have hg2 : ∀ k, ∑ j, ((((g k : ι → Pc) j : Pc) : H)) * z j = 0 := fun k => (g k).2.2
  have hγj : ∀ j, γ j = ∑ k, (⟨(g k : ι → Pc) j, hg k j⟩ : specialFiber P w Pc) • f k := by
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

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra
