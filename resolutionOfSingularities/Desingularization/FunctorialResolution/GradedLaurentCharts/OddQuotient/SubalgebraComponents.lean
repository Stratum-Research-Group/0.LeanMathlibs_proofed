import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R →ₐ[k] R :=
  Subalgebra.inclusion inf_le_left

@[simp] theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coe_zeroPartInclusion (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = a := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) := Subalgebra.inclusion_injective _

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection (D : Fin r) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (x : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R :=
  ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 x, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R _).2 ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mem hR D 0 x.2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_mem_weightZero D 0 _ rfl⟩⟩

@[simp] theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coe_zeroPartProjection (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (x : R) : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 x := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_zeroPartInclusion (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a) = a :=
  Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_of_weightZero D ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R _).1 a.2).2)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_add (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (x y : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR (x + y) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR x + _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR y :=
  Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_add D 0 _ _)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_mul (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (x : R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a * x) = a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR x :=
  Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_mul_weightZero D ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R _).1 a.2).2 _)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.comap_map_zeroPartInclusion (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (I : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)) :
    (I.map (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R)).comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = I := by
  refine le_antisymm (fun a ha => ?_) Ideal.le_comap_map
  rw [Ideal.mem_comap, Ideal.map] at ha
  have key : ∀ y ∈ Ideal.span ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) '' I), ∀ b : R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR (b * y) ∈ I := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a', ha', rfl⟩ := hy
      intro b; rw [mul_comm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_mul]; exact I.mul_mem_right _ ha'
    | zero => intro b; rw [mul_zero, show (0 : R) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R 0 from (map_zero _).symm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_zeroPartInclusion]; exact I.zero_mem
    | add x y _ _ hx hy => intro b; rw [mul_add, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_add]; exact I.add_mem (hx b) (hy b)
    | smul c y _ hy => intro b; rw [smul_eq_mul, ← mul_assoc]; exact hy _
  have := key _ ha 1
  rwa [one_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_zeroPartInclusion] at this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPart_isNoetherianRing (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hN : IsNoetherianRing R) : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) := by
  rw [IsNoetherianRing, isNoetherian_iff'] at *
  have h : ∀ I J : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R), I.map (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) ≤ J.map (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) ↔ I ≤ J := by
    intro I J
    refine ⟨fun h => ?_, fun h => Ideal.map_mono h⟩
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.comap_map_zeroPartInclusion hR I, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.comap_map_zeroPartInclusion hR J]; exact Ideal.comap_mono h
  exact (OrderEmbedding.ofMapLEIff (fun I : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) => I.map (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R)) h).wellFoundedGT

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (n : Fin r → ℤ) (x : R) : R := ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x, hR x x.2 n⟩

@[simp] theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coe_subalgebraComponent (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (n : Fin r → ℤ) (x : R) : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR n x : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_subalgebraComponent (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (x : R) : ∑ n ∈ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR n x = x :=
  Subtype.ext (by simp only [AddSubmonoidClass.coe_finsetSum, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coe_subalgebraComponent]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component _)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_iff_subalgebraComponent_mem (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {P : Ideal R} (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P) (x : R) :
    x ∈ P ↔ ∀ n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR n x ∈ P := by
  refine ⟨fun hx n => hP x hx n _, fun h => ?_⟩
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_subalgebraComponent hR x]; exact Ideal.sum_mem _ fun n _ => h n

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_oddIdeal_of_homogeneous (x : R) {m : Fin r → ℤ} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m) (hm : Odd (m D)) :
    x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R := Ideal.subset_span ⟨m, hx, hm⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_odd_mem_oddIdeal (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (x : R) {c : ℤ} (hc : Odd c) :
    (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c x, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mem hR D c x.2⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R := by
  set y : R := ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c x, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mem hR D c x.2⟩
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_subalgebraComponent hR y]
  refine Ideal.sum_mem _ fun n hn => ?_
  apply _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_oddIdeal_of_homogeneous _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component n _)
  rw [Finsupp.mem_support_iff] at hn
  have : (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c x).coeff n := rfl
  rw [this, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection] at hn
  split_ifs at hn with h
  · rwa [h]
  · exact absurd rfl hn

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
