import Foliation.AllRanks.Global.Stages.GoodnessTransport

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Idl

variable (K : IntermediateField k E)

theorem locE_comap_inclusion_le {C C' : Subalgebra k E} (h : C ≤ C') (Q' : Ideal C') (hQ' : Q'.IsPrime) :
    locE C (Q'.comap (Subalgebra.inclusion h)) ≤ locE C' Q' := by
  intro x hx
  have hQ : (Q'.comap (Subalgebra.inclusion h)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hQ).1 hx
  exact (InvariantIdeals.mem_localizationAt_iff_div hQ').2 ⟨Subalgebra.inclusion h a, Subalgebra.inclusion h b, hb, rfl⟩

theorem spanIn_subset_spanIn {A A' : Subalgebra k E} (hA : A ≤ A') {S S' : Set E} (hS : S ⊆ S') :
    spanIn A S ⊆ spanIn A' S' := by
  intro x hx
  have hx' : x ∈ Submodule.span A S := hx
  clear hx
  show x ∈ Submodule.span A' S'
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hS hy)
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have e : a • y = (⟨(a : E), hA a.2⟩ : A') • y := by rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem inter_eq_idealSet_comap_inclusion {C C' : Subalgebra k E} (h : C ≤ C') (Q' : Ideal C') :
    idealSet Q' ∩ (C : Set E) = idealSet (Q'.comap (Subalgebra.inclusion h)) := by
  ext y
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hyC⟩
    exact ⟨⟨q, hyC⟩, show Subalgebra.inclusion h ⟨q, hyC⟩ ∈ Q' from hq, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨Subalgebra.inclusion h c, hc, rfl⟩, c.2⟩

theorem liesOver_of_comap_inclusion {C C' : Subalgebra k E} (h : C ≤ C') (Q' : Ideal C') (hQ' : Q'.IsPrime) {R : Subalgebra k K}
    (hl : LiesOverPoint K C (Q'.comap (Subalgebra.inclusion h)) R) : LiesOverPoint K C' Q' R :=
  CentreLocus.liesOver_of_le_of_trace K h hQ' (inter_eq_idealSet_comap_inclusion h Q') hl

theorem idealOnChart_subset_of_le (W : Model k K) (J : IdealSheaf k K) {C C' : Subalgebra k E} (h : C ≤ C') :
    idealOnChart K W J C ⊆ idealOnChart K W J C' := by
  rintro b ⟨hbC, hbQ⟩
  refine ⟨h hbC, fun Q' hQ' => ?_⟩
  have hQ : (Q'.comap (Subalgebra.inclusion h)).IsPrime := Ideal.comap_isPrime _ _
  refine spanIn_subset_spanIn (locE_comap_inclusion_le h Q' hQ') ?_ (hbQ _ hQ)
  rintro _ ⟨f, ⟨R, hR, hl, hf⟩, rfl⟩
  exact ⟨f, ⟨R, hR, liesOver_of_comap_inclusion K h Q' hQ' hl, hf⟩, rfl⟩

theorem spanIn_idealOnChart_eq_of_le [IsAlgClosed k] [CharZero k] (X : Model k K) (π : IdealSheaf k K)
    (hXv : IsNormalVariety X) (hπ : IsCoherentIdeal X π) {C C' : Subalgebra k E} (h : C ≤ C')
    (hCX : ∀ Q : Ideal C, Q.IsPrime → ∃ R ∈ X, LiesOverPoint K C Q R) :
    spanIn C' (idealOnChart K X π C) = spanIn C' (idealOnChart K X π C') := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  apply Set.Subset.antisymm
  · exact spanIn_subset_spanIn le_rfl (idealOnChart_subset_of_le K X π h)
  · show ((Submodule.span C' (idealOnChart K X π C') : Submodule C' E) : Set E) ⊆ _
    refine Submodule.span_le.2 (fun b hb => ?_)
    obtain ⟨hbB, hbQ⟩ := hb
    have hT : idealOnChart K X π C ⊆ (C' : Set E) := fun y hy => h hy.1
    refine FieldCriterion.mem_spanIn_of_mem_ideal_span (FieldCriterion.mem_ideal_span_of_forall_maximal_mem_span_locAt hT hbB (fun Q2 hQ2m => ?_))
    have hQ2 := hQ2m.isPrime
    have hQ1 : (Q2.comap (Subalgebra.inclusion h)).IsPrime := Ideal.comap_isPrime _ _
    have h1 := hbQ Q2 hQ2
    show b ∈ spanIn (locE C' Q2) (idealOnChart K X π C)
    have hqc := idealStalkE_subset_spanIn_locE_idealOnChart K X X hXv subset_rfl (exists_chart_spec_subset_of_isVariety K hXv) π hπ C hCX _ hQ1
    refine (Submodule.span_le.2 ?_) h1
    rintro _ ⟨f, ⟨R, hR, hlo, hf⟩, rfl⟩
    obtain ⟨R1, hR1, hlo1⟩ := hCX _ hQ1
    have hRR : R = R1 := liesOver_unique_of_isVariety K hXv subset_rfl hQ2 hR hR1 hlo (liesOver_of_comap_inclusion K h Q2 hQ2 hlo1)
    subst hRR
    exact spanIn_subset_spanIn (locE_comap_inclusion_le h Q2 hQ2) subset_rfl (hqc R hR hlo1 ⟨f, hf, rfl⟩)

end Idl

end Foliation.AllRanks.Global.Stages
