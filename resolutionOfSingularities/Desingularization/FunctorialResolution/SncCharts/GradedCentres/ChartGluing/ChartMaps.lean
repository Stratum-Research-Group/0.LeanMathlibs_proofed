import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.FractionFieldEmbedding
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
import Desingularization.FunctorialResolution.SubringLocalization.SubringLocalization
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.ChartMaps
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Z : Ideal R} {c : K} {n : Fin r → ℤ}
  (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [Q.IsPrime]
  (A : Type u) [CommRing A] [Algebra R A] [IsLocalization.AtPrime A (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))]

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField : A →+* _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r :=
  IsLocalization.lift (M := (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)).primeCompl) (S := A) (g := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R)
    (fun y => isUnit_iff_ne_zero.2 (_root_.Desingularization.FunctorialResolution.SubringLocalization.map_ne_zero_of_notMem (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R) _ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective R) y.2))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_algebraMap (x : R) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField Q A (algebraMap R A x) = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R x := IsLocalization.lift_eq _ _

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField Q A) := by
  refine (IsLocalization.lift_injective_iff _).2 (fun x y => ⟨fun h => ?_, fun h => ?_⟩)
  · have h1 := congrArg (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField Q A) h
    rwa [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_algebraMap] at h1
  · rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective R h]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_mem (a : A) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField Q A a ∈ _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective _) := by
  refine (IsLocalization.mk'_surjective (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)).primeCompl a).elim fun ⟨x, t⟩ hxt => ?_
  rw [← hxt]
  have ht : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R t ≠ 0 := _root_.Desingularization.FunctorialResolution.SubringLocalization.map_ne_zero_of_notMem (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R) _ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective R) t.2
  have h1 := congrArg (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField Q A) (IsLocalization.mk'_spec A x t)
  rw [map_mul, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_algebraMap] at h1
  refine ⟨_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n x, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n t, t.2, ?_⟩
  rw [eq_mul_inv_iff_mul_eq₀ (by exact ht)]
  exact h1

variable (w0 : R) (hw : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R w0 ≠ 0)

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField : Localization.Away (algebraMap R A w0) →+* _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r :=
  IsLocalization.lift (M := Submonoid.powers (algebraMap R A w0)) (g := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField Q A)
    (fun y => y.2.elim fun m hm => isUnit_iff_ne_zero.2 (by rw [← hm, map_pow, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_algebraMap]; exact pow_ne_zero _ hw))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField_algebraMap (a : A) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw (algebraMap A _ a) = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField Q A a := IsLocalization.lift_eq _ _

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField_invSelf : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw (IsLocalization.Away.invSelf (algebraMap R A w0)) = (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R w0)⁻¹ := by
  have h := congrArg (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away (algebraMap R A w0)) (algebraMap R A w0))
  rw [map_mul, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_algebraMap, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw) := by
  refine (IsLocalization.lift_injective_iff _).2 (fun x y => ⟨fun h => ?_, fun h => ?_⟩)
  · have h1 := congrArg (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw) h
    rwa [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField_algebraMap] at h1
  · rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_injective Q A h]

variable (J : Ideal A)

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0) →+* _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r :=
  (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw).comp ((_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)).val : _ →+* Localization.Away (algebraMap R A w0))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_apply (b : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J b = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw (b : Localization.Away (algebraMap R A w0)) := rfl

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J) := (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField_injective Q A w0 hw).comp Subtype.val_injective

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_mem (hc : c ≠ 0) (hw0 : w0 ∈ Z) (hw0Q : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n hw0 ∉ Q) (hJ : J = Z.map (algebraMap R A))
    (b : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J b ∈ _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective _) := by
  set RC := _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective _) with hRC
  have hg0 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.algebraMap_monomialInverse_ne_zero hc n
  have hJgen : ∀ i ∈ J, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField Q A i * (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R w0)⁻¹ ∈ RC := by
    intro i hi
    rw [hJ, Ideal.map] at hi
    induction hi using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, hxZ, rfl⟩ := hx
      refine ⟨_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n hxZ, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n hw0, hw0Q, ?_⟩
      rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_algebraMap]
      show algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (w0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))⁻¹ =
        algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) *
          (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) ((w0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n))⁻¹
      rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ hg0, mul_one]
    | zero => rw [map_zero, zero_mul]; exact RC.zero_mem
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact RC.add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul, map_mul, mul_assoc]; exact RC.mul_mem (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_mem Q A a) hx
  let T : Subalgebra A (Localization.Away (algebraMap R A w0)) :=
    { carrier := {y | _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw y ∈ RC}
      mul_mem' := fun {a b} ha hb => by
        show _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw (a * b) ∈ RC
        rw [map_mul]; exact RC.mul_mem ha hb
      one_mem' := by show _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw 1 ∈ RC; rw [map_one]; exact RC.one_mem
      add_mem' := fun {a b} ha hb => by
        show _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw (a + b) ∈ RC
        rw [map_add]; exact RC.add_mem ha hb
      zero_mem' := by show _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw 0 ∈ RC; rw [map_zero]; exact RC.zero_mem
      algebraMap_mem' := fun a => by
        show _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw (algebraMap A _ a) ∈ RC
        rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField_algebraMap]; exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_mem Q A a }
  have hle : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0) ≤ T := Algebra.adjoin_le (by
    rintro _ ⟨i, hi, rfl⟩
    show _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw _ ∈ RC
    rw [map_mul, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField_invSelf]; exact hJgen i hi)
  exact hle b.2

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.ChartMaps
