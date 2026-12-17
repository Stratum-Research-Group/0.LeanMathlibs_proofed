import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreInParameterSpan
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.HomogeneousComponents
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.DivisorBranchCount
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.UnitMultipleParameters
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.ParameterReordering
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_parameters_mem_gradedCentre (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R] (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (h : π ∈ R)
    (s : ℕ) (P : Ideal R) [P.IsPrime] {d : ℕ} (y : Fin d → R) (S : Finset (Fin d))
    (hyh : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hy : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y)
    (hπ : Ideal.span {algebraMap R (Localization.AtPrime P) ⟨π, h⟩} =
      Ideal.span {algebraMap R (Localization.AtPrime P) (∏ j ∈ S, y j)}) (hS : S.card = s) :
    ∃ y' : Fin d → R, (∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y' j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y' ∧
      Ideal.span {algebraMap R (Localization.AtPrime P) ⟨π, h⟩} =
        Ideal.span {algebraMap R (Localization.AtPrime P) (∏ j ∈ S, y' j)} ∧
      (∀ j ∈ S, y' j ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) ∧ ∀ j, j ∉ S → y' j = y j := by
  classical
  have hT := fun j (hj : j ∈ S) => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_homogeneous_mul_mem_gradedCentre R hR π h s P y S hy hπ hS j hj (hyh j)
  choose t ht using hT
  let u : Fin d → R := fun j => if hj : j ∈ S then t j hj else 1
  have hu : ∀ j, u j ∉ P := by
    intro j
    by_cases hj : j ∈ S
    · simp only [u, dif_pos hj]; exact (ht j hj).2.1
    · simp only [u, dif_neg hj]; exact (Ideal.ne_top_iff_one P).1 (Ideal.IsPrime.ne_top ‹_›)
  have huU : ∀ j, IsUnit (algebraMap R (Localization.AtPrime P) (u j)) := fun j =>
    (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).2 (hu j)
  refine ⟨fun j => u j * y j, fun j => ?_, ⟨?_, hy.2⟩, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · by_cases hj : j ∈ S
    · simp only [u, dif_pos hj]
      exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_mul (ht j hj).1 (hyh j)
    · simp only [u, dif_neg hj, one_mul]
      exact hyh j
  · have : (fun j => algebraMap R (Localization.AtPrime P) (u j * y j)) =
        fun j => algebraMap R (Localization.AtPrime P) (u j) * algebraMap R _ (y j) := by
      funext j; rw [map_mul]
    rw [this, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.span_range_unit_mul _ _ huU, hy.1]
  · have hU : IsUnit (algebraMap R (Localization.AtPrime P) (∏ j ∈ S, u j)) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).2 (fun hm => by
        obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.1 hm
        exact hu j hj)
    rw [hπ, Finset.prod_mul_distrib, map_mul, Ideal.span_singleton_mul_left_unit hU]
  · simp only [u, dif_pos hj]; exact (ht j hj).2.2
  · simp only [u, dif_neg hj, one_mul]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_parameter_quotient_notMem (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) {c : K} (n : Fin r → ℤ) (hc : c ≠ 0)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [Q.IsPrime] {d : ℕ}
    (y' : Fin d → R) (S : Finset (Fin d)) (hyZ : ∀ j ∈ S, y' j ∈ Z)
    (hgS : algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))) ⟨_, hg⟩ ∈
      Ideal.span ((fun j => algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))) (y' j)) ''
        (S : Set (Fin d)))) :
    ∃ j0 ∈ S, ∀ h : y' j0 ∈ Z, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n h ∉ Q := by
  classical
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)))) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)))
  have himg : ((fun j => algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))) (y' j)) ''
      (S : Set (Fin d))) = algebraMap R _ '' (y' '' (S : Set (Fin d))) := by
    rw [Set.image_image]
  rw [himg, ← Ideal.map_span, IsLocalization.mem_map_algebraMap_iff (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)).primeCompl] at hgS
  obtain ⟨⟨⟨b, hb⟩, ⟨a, ha⟩⟩, hab⟩ := hgS
  have hab' : (⟨_, hg⟩ : R) * a = b := hinj (by rw [map_mul]; exact hab)
  have hgne : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ ≠ 0 := by
    intro h0
    have := congrArg Subtype.val h0
    exact hc (AddMonoidAlgebra.single_eq_zero.1 (show (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 0 from this))
  have key : ∀ x ∈ Ideal.span (y' '' (S : Set (Fin d))), ∃ q ∈ Q, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n x = q * _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      obtain ⟨h, hq⟩ := hcon j hj
      refine ⟨_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n h, hq, Subtype.ext ?_⟩
      show (y' j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (y' j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n * AddMonoidAlgebra.single n c
      rw [mul_assoc, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n), _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.single_mul_monomialInverse hc, mul_one]
    | zero => exact ⟨0, Q.zero_mem, by rw [map_zero, zero_mul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨q1, hq1, e1⟩ := hx
      obtain ⟨q2, hq2, e2⟩ := hy
      exact ⟨q1 + q2, Q.add_mem hq1 hq2, by rw [map_add, e1, e2, add_mul]⟩
    | smul a x _ hx =>
      obtain ⟨q, hq, e⟩ := hx
      exact ⟨_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n a * q, Q.mul_mem_left _ hq, by rw [smul_eq_mul, map_mul, e, mul_assoc]⟩
  obtain ⟨q, hq, hqe⟩ := key b hb
  have h1 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ * _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n a = q * _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ := by
    rw [← map_mul, hab', hqe]
  have h2 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n a = q := by
    rw [mul_comm] at h1
    exact mul_right_cancel₀ hgne h1
  exact ha (show a ∈ Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n) from by rw [Ideal.mem_comap, h2]; exact hq)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_equiv_mem_iff_lt_card {d : ℕ} (S : Finset (Fin d)) : ∃ ε : Fin d ≃ Fin d, ∀ j, ε j ∈ S ↔ j.val < S.card := by
  classical
  have hm : S.card ≤ d := by simpa using Finset.card_le_univ S
  have c1 : Fintype.card {j : Fin d // j.val < S.card} = Fintype.card {j : Fin d // j ∈ S} := by
    rw [Fintype.card_coe]
    rw [Fintype.card_congr (show {j : Fin d // j.val < S.card} ≃ Fin S.card from
      { toFun := fun j => ⟨j.1.val, j.2⟩
        invFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.2 hm⟩, i.2⟩
        left_inv := fun j => rfl
        right_inv := fun i => rfl })]
    simp
  have c2 : Fintype.card {j : Fin d // ¬ j.val < S.card} = Fintype.card {j : Fin d // ¬ j ∈ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, c1]
  let e1 := Fintype.equivOfCardEq c1
  let e2 := Fintype.equivOfCardEq c2
  refine ⟨Equiv.subtypeCongr e1 e2, fun j => ?_⟩
  by_cases h : j.val < S.card
  · have he : Equiv.subtypeCongr e1 e2 j = e1 ⟨j, h⟩ := by simp [Equiv.subtypeCongr, h]
    rw [he]
    exact ⟨fun _ => h, fun _ => (e1 ⟨j, h⟩).2⟩
  · have he : Equiv.subtypeCongr e1 e2 j = e2 ⟨j, h⟩ := by simp [Equiv.subtypeCongr, h]
    rw [he]
    exact ⟨fun h' => absurd h' (e2 ⟨j, h⟩).2, fun h' => absurd h' h⟩

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.ParameterReordering
