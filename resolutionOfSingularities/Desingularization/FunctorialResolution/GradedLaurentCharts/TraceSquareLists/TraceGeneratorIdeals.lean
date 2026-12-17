import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormMembership
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.TraceGeneratorIdeals
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (L : List (K × (Fin r → ℤ))) : Ideal R :=
  Ideal.span {y : R | ∃ p ∈ L, (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single p.2 p.1}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squaresIdeal (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (L : List (K × (Fin r → ℤ))) : Ideal R :=
  Ideal.span {y : R | ∃ p ∈ L, (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single p.2 p.1 ^ 2}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal_mono (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (L L' : List (K × (Fin r → ℤ))) (h : ∀ p ∈ L, p ∈ L') :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal R L ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal R L' :=
  Ideal.span_mono fun _ hy => hy.elim fun p hp => ⟨p, h p hp.1, hp.2⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squaresIdeal_mono (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (L L' : List (K × (Fin r → ℤ))) (h : ∀ p ∈ L, p ∈ L') :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squaresIdeal R L ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.squaresIdeal R L' :=
  Ideal.span_mono fun _ hy => hy.elim fun p hp => ⟨p, h p hp.1, hp.2⟩

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.traceMonomials (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Set (K × (Fin r → ℤ)) :=
  {p | p.1 ≠ 0 ∧ ∃ h : (single p.2 p.1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R, (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.traceIdeal_le_monomialsIdeal {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (D : Fin r) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (L : List (K × (Fin r → ℤ)))
    (hL : ∀ p ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.traceMonomials D R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal R [p] ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal R L) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal R L := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal
  rw [Ideal.span_le]
  intro x hx
  refine hx.elim fun f hf => ?_
  refine hf.2.elim fun h hh => ?_
  have hfo : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := hf.1
  refine hfo.elim fun n hn => ?_
  have hcol : ∀ v, ∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component h v * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
    intro v g hg
    have hgo : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := hg
    refine hgo.elim fun m hm => ?_
    have hc := hR _ (hh.1 g hg) (v + m)
    have he := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous h (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m hm.1 (v + m)
    rw [add_sub_cancel_right] at he
    rw [← he]
    exact hc
  have hfeq : (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single n ((f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous _ n hn.1
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.mem_of_coe_eq_sum _ h.coeff.support (fun v => (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component h v) (fun v _ => ?_) x ?_
  · have hmem : (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component h v ∈ R := by rw [mul_comm]; exact hcol v f hf.1
    refine ⟨hmem, ?_⟩
    have hJ : (⟨_, hmem⟩ : R) ∈ Ideal.span {x : R | ∃ f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, ∃ h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r,
        (∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, h * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) ∧ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * h} :=
      Ideal.subset_span ⟨f, hf.1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component h v, fun g hg => hcol v g hg, rfl⟩
    have hsingle : (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component h v = single (n + v) ((f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n * h.coeff v) := by
      calc (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component h v = single n ((f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n) * single v (h.coeff v) := by
            rw [← hfeq]; rfl
        _ = _ := single_mul_single ..
    by_cases hc : (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n * h.coeff v = 0
    · have h0 : (⟨_, hmem⟩ : R) = 0 := Subtype.ext (by
        change (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component h v = 0
        rw [hsingle, hc, single_zero])
      rw [h0]
      exact Ideal.zero_mem _
    · have hm2 : (single (n + v) ((f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n * h.coeff v) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := hsingle ▸ hmem
      have heq : (⟨_, hmem⟩ : R) = ⟨_, hm2⟩ := Subtype.ext hsingle
      have hp : ((f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n * h.coeff v, n + v) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.traceMonomials D R := ⟨hc, hm2, heq ▸ hJ⟩
      rw [heq]
      exact hL _ hp (Ideal.subset_span ⟨_, List.mem_singleton_self _, rfl⟩)
  · rw [hh.2, ← Finset.mul_sum, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_sum_components]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.exists_sum_of_mem_monomialsIdeal (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (F : List (K × (Fin r → ℤ))) (x : R) (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal R F) :
    ∃ a : Fin F.length → R, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∑ i, (a i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single (F.get i).2 (F.get i).1 := by
  classical
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.monomialsIdeal at hx
  rw [Submodule.mem_span_set'] at hx
  refine hx.elim fun n hn => hn.elim fun f hf => hf.elim fun g hg => ?_
  have hidx : ∀ j, ∃ i : Fin F.length, (((g j : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = single (F.get i).2 (F.get i).1 := by
    intro j
    refine (g j).2.elim fun p hp => (List.mem_iff_get.mp hp.1).elim fun i hi => ⟨i, ?_⟩
    rw [hi]
    exact hp.2
  choose idx hidx using hidx
  refine ⟨fun i => ∑ j, if idx j = i then f j else 0, ?_⟩
  calc (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∑ j, (f j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single (F.get (idx j)).2 (F.get (idx j)).1 := by
        rw [← hg, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hidx j]
        rfl
    _ = ∑ i, ∑ j, if idx j = i then (f j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single (F.get i).2 (F.get i).1 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_ite_eq]
        simp
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.TraceGeneratorIdeals
