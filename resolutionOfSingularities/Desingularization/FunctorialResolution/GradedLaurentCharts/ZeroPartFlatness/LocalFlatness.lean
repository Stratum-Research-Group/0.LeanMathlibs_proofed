import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.DegreeProjections
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.TrivialRelations
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.LocalFlatness
universe u

section

open AddMonoidAlgebra Module

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.projection_mul_of_weightZero (D : Fin r) (c : ℤ) {a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (ha : a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (a * b) = a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c b := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff] at ha
  rw [mul_comm a, mul_comm a, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component a, Finset.mul_sum, Finset.mul_sum, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mul_homogeneous D c b (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component n a), ha n hn, sub_zero]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.degreeProjection_zeroPart_mul (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (c : ℤ) (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (x : R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a * x) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c x :=
  Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.projection_mul_of_weightZero D c ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R _).1 a.2).2 _)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.degreeProjection_sum (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (c : ℤ) {ι : Type*} (s : Finset ι) (f : ι → R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c (∑ i ∈ s, f i) = ∑ i ∈ s, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c (f i) := by
  apply Subtype.ext
  show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c ((∑ i ∈ s, f i : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ((∑ i ∈ s, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c (f i) : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
  rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_sum]; rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.sum_projection (D : Fin r) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (W : Finset ℤ) (hW : ∀ n ∈ x.coeff.support, n D ∈ W) :
    ∑ c ∈ W, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c x = x := by
  classical
  calc ∑ c ∈ W, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c x = ∑ c ∈ W, ∑ n ∈ x.coeff.support, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_sum, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component]
    _ = ∑ n ∈ x.coeff.support, ∑ c ∈ W, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x) := Finset.sum_comm
    _ = ∑ n ∈ x.coeff.support, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n x := by
        refine Finset.sum_congr rfl fun n hn => ?_
        simp_rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_homogeneous D _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component n x)]
        rw [Finset.sum_ite_eq, if_pos (hW n hn)]
    _ = x := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component x

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.sum_degreeProjection (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (x : R) (W : Finset ℤ) (hW : ∀ n ∈ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, n D ∈ W) :
    ∑ c ∈ W, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c x = x := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.sum_projection D (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) W hW

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.degreeProjection_eq_zero (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (x : R) {c : ℤ} (hc : ∀ n ∈ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, n D ≠ c) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c x = 0 := by
  apply Subtype.ext
  show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 0
  ext n
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection]
  split_ifs with h
  · by_contra h'
    exact hc n (Finsupp.mem_support_iff.2 (by simpa using h')) h
  · rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.zeroPart_inclusion_flat_of_local (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (h : ∀ 𝔭 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R), 𝔭.IsMaximal → ∃ y : ℤ → R, ∀ (x : R) (c : ℤ), ∃ a b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R,
      a ∉ 𝔭 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c x = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R b * y c) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R).toRingHom.Flat := by
  let _ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R).toRingHom.toAlgebra
  have hsm : ∀ (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (z : R), a • z = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a * z := fun _ _ => rfl
  show Module.Flat (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) R
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {f} {x} hfx => ?_
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.isTrivialRelation_of_local f x fun 𝔪 h𝔪 => ?_
  classical
  obtain ⟨y, hy⟩ := h 𝔪 h𝔪
  choose a b ha hab using hy
  let W : Finset ℤ := Finset.univ.biUnion fun i => ((x i : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support.image (· D)
  have hW : ∀ i, ∀ n ∈ ((x i : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, n D ∈ W := fun i n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hn⟩
  let s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R := ∏ i, ∏ c ∈ W, a (x i) c
  have hs : s ∉ 𝔪 := by
    intro hmem
    have h1 := (Ideal.IsPrime.prod_mem_iff (hp := h𝔪.isPrime)).1 hmem
    refine h1.elim fun i hi => ?_
    have h2 := (Ideal.IsPrime.prod_mem_iff (hp := h𝔪.isPrime)).1 hi.2
    refine h2.elim fun c hc => ?_
    exact ha _ _ hc.2
  have hb' : ∀ i c, ∃ b' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R s * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c (x i) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R b' * y c := by
    intro i c
    by_cases hc : c ∈ W
    · have hd : a (x i) c ∣ s :=
        (Finset.dvd_prod_of_mem _ hc).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      refine hd.elim fun d hd => ?_
      refine ⟨d * b (x i) c, ?_⟩
      rw [hd, map_mul, map_mul, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (a _ _)), mul_assoc, hab, ← mul_assoc]
    · refine ⟨0, ?_⟩
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.degreeProjection_eq_zero hR (x i) (fun n hn h' => hc (by rw [← h']; exact hW i n hn)), map_zero, zero_mul, mul_zero]
  choose b' hb' using hb'
  let e := Fintype.equivFin W
  refine ⟨s, hs, Fintype.card W, fun i j => if y (e.symm j) = 0 then 0 else b' i (e.symm j),
    fun j => y (e.symm j), fun i => ?_, fun j => ?_⟩
  · show s • x i = ∑ j, (if y (e.symm j) = 0 then 0 else b' i (e.symm j)) • y (e.symm j)
    have hg : ∀ c, (if y c = 0 then 0 else b' i c) • y c = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (b' i c) * y c := by
      intro c
      by_cases h0 : y c = 0
      · rw [h0, mul_zero, smul_zero]
      · rw [if_neg h0]; rfl
    have hx := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.sum_degreeProjection (D := D) hR (x i) W (hW i)
    calc s • x i = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R s * x i := rfl
      _ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R s * ∑ c ∈ W, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c (x i) := by rw [hx]
      _ = ∑ c ∈ W, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (b' i c) * y c := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => hb' i c
      _ = ∑ c : W, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (b' i c) * y c := (Finset.sum_coe_sort W (fun c => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (b' i c) * y c)).symm
      _ = ∑ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (b' i (e.symm j)) * y (e.symm j) :=
          (Equiv.sum_comp e.symm (fun c : W => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (b' i c) * y c)).symm
      _ = _ := Finset.sum_congr rfl fun j _ => (hg _).symm
  · show ∑ i, f i * (if y (e.symm j) = 0 then 0 else b' i (e.symm j)) = 0
    by_cases hy0 : y (e.symm j) = 0
    · simp only [hy0, if_true, mul_zero, Finset.sum_const_zero]
    · simp only [hy0, if_false]
      have key : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (∑ i, f i * b' i (e.symm j)) * y (e.symm j) = 0 := by
        have h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR (e.symm j) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R s * ∑ i, f i • x i) = 0 := by
          rw [hfx, mul_zero]; exact Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero D _)
        rw [← h0, Finset.mul_sum, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.degreeProjection_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsm, mul_left_comm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.degreeProjection_zeroPart_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.degreeProjection_zeroPart_mul, hb', map_mul, mul_assoc]
      rcases mul_eq_zero.1 key with h1 | h1
      · exact (map_eq_zero_iff _ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion_injective).1 h1
      · exact absurd h1 hy0

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.LocalFlatness
