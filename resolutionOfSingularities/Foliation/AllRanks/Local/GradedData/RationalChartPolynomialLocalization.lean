import Foliation.AllRanks.Local.GradedData.LocalizationInField
import Foliation.Algebra.UnramifiedOverNormalEtale

universe u

namespace Foliation.AllRanks.Local.GradedData

open IsLocalRing Foliation.Curves.LocalToGlobal Foliation.AllRanks.Local.GradedData Foliation.Algebra
open scoped TensorProduct

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

abbrev rationalChartBaseField {d : ℕ} (t : Fin d → E) : IntermediateField k E := IntermediateField.adjoin k (Set.range t)

abbrev rationalChartPolynomialAlgebra (κ' : IntermediateField k E) {N : ℕ} (z : Fin N → E) : Subalgebra k E :=
  (Algebra.adjoin κ' (Set.range z)).restrictScalars k

theorem restrictScalars_adjoin_mono {F F' : IntermediateField k E} (h : F ≤ F') (s : Set E) :
    (Algebra.adjoin F s).restrictScalars k ≤ (Algebra.adjoin F' s).restrictScalars k := by
  intro x (hx : x ∈ Algebra.adjoin F s)
  show x ∈ Algebra.adjoin F' s
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact Algebra.subset_adjoin hy
  | algebraMap r => exact Subalgebra.algebraMap_mem (Algebra.adjoin F' s) (⟨(r : E), h r.2⟩ : F')
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

theorem mem_restrictScalars_adjoin_of_mem (F : IntermediateField k E) (s : Set E) {x : E} (hx : x ∈ F) :
    x ∈ (Algebra.adjoin F s).restrictScalars k :=
  Subalgebra.algebraMap_mem (Algebra.adjoin F s) (⟨x, hx⟩ : F)

theorem apply_mem_restrictScalars_adjoin_range (F : IntermediateField k E) {N : ℕ} (z : Fin N → E) (j : Fin N) :
    z j ∈ (Algebra.adjoin F (Set.range z)).restrictScalars k := by
  show z j ∈ Algebra.adjoin F (Set.range z)
  exact Algebra.subset_adjoin (Set.mem_range_self j)

noncomputable def mvPolynomialEquivRestrictScalarsAdjoin {F : IntermediateField k E} {N : ℕ} {z : Fin N → E} (hz : AlgebraicIndependent F z) :
    MvPolynomial (Fin N) F ≃+* (Algebra.adjoin F (Set.range z)).restrictScalars k :=
  hz.aevalEquiv.toRingEquiv.trans
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

set_option synthInstance.maxHeartbeats 400000 in
theorem isIntegrallyClosed_restrictScalars_adjoin {F : IntermediateField k E} {N : ℕ} {z : Fin N → E}
    (hz : AlgebraicIndependent F z) : IsIntegrallyClosed ((Algebra.adjoin F (Set.range z)).restrictScalars k) :=
  IsIntegrallyClosed.of_equiv (Foliation.AllRanks.Local.GradedData.mvPolynomialEquivRestrictScalarsAdjoin hz)

set_option synthInstance.maxHeartbeats 400000 in
theorem isNoetherianRing_restrictScalars_adjoin {F : IntermediateField k E} {N : ℕ} {z : Fin N → E}
    (hz : AlgebraicIndependent F z) : IsNoetherianRing ((Algebra.adjoin F (Set.range z)).restrictScalars k) :=
  isNoetherianRing_of_ringEquiv _ (Foliation.AllRanks.Local.GradedData.mvPolynomialEquivRestrictScalarsAdjoin hz)

set_option synthInstance.maxHeartbeats 400000 in
theorem isRegularRing_restrictScalars_adjoin {F : IntermediateField k E} {N : ℕ} {z : Fin N → E}
    (hz : AlgebraicIndependent F z) : IsRegularRing ((Algebra.adjoin F (Set.range z)).restrictScalars k) :=
  IsRegularRing.of_ringEquiv (Foliation.AllRanks.Local.GradedData.mvPolynomialEquivRestrictScalarsAdjoin hz)

theorem algebraicIndependent_rationalChartBaseField {d N : ℕ} {t : Fin d → E} {κ' : IntermediateField k E} {z : Fin N → E}
    (hF0 : Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t ≤ κ') (hz : AlgebraicIndependent κ' z) : AlgebraicIndependent (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) z := by
  letI : Algebra (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) κ' := (IntermediateField.inclusion hF0).toRingHom.toAlgebra
  haveI : IsScalarTower (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) κ' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hz.restrictScalars (IntermediateField.inclusion hF0).injective

section Chart

variable {K : IntermediateField k E} {d N : ℕ} {t : Fin d → E} {κ' : IntermediateField k E} {z : Fin N → E}
  {Pm : Set E} {R : Subalgebra k E} {Kt : IntermediateField k E}

theorem rationalChart_baseAdjoin_le_polynomialAlgebra (h : IsRationalTypeChart K t κ' z Pm R Kt) :
    (Algebra.adjoin (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) (Set.range z)).restrictScalars k ≤ Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z :=
  Foliation.AllRanks.Local.GradedData.restrictScalars_adjoin_mono h.2.1 _

theorem rationalChart_polynomialAlgebra_le_ring (h : IsRationalTypeChart K t κ' z Pm R Kt) : Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z ≤ R := h.2.2.2.2.2.2.1.1

theorem rationalChart_isHenselianLocalAt (h : IsRationalTypeChart K t κ' z Pm R Kt) : IsHenselianLocalAt R Pm := h.2.2.2.2.2.2.1.2.1

theorem rationalChart_parameter_mem_Pm (h : IsRationalTypeChart K t κ' z Pm R Kt) (j : Fin N) : z j ∈ Pm := by
  classical
  refine (h.2.2.2.2.2.1 (z j) (Foliation.AllRanks.Local.GradedData.apply_mem_restrictScalars_adjoin_range κ' z j)).2 ⟨Pi.single j 1, fun i => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; simp only [Pi.single_eq_same]; exact Subalgebra.one_mem _
    · rw [Pi.single_eq_of_ne hij]; exact Subalgebra.zero_mem _
  · simp [Pi.single_apply]

variable [IsLocalRing R] (hPm : ∀ r : R, r ∈ maximalIdeal R ↔ (r : E) ∈ Pm)
include hPm

theorem rationalChart_polynomialLocalization_le_localizationAt (h : IsRationalTypeChart K t κ' z Pm R Kt) :
    polynomialLocalization (k := k) t z Pm ≤ localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm :=
  localizationAt_monotone (Foliation.AllRanks.Local.GradedData.rationalChart_baseAdjoin_le_polynomialAlgebra h)

theorem rationalChart_localizationAt_le_ring (h : IsRationalTypeChart K t κ' z Pm R Kt) : localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm ≤ R :=
  localizationAt_le_of_le hPm (Foliation.AllRanks.Local.GradedData.rationalChart_polynomialAlgebra_le_ring h)

theorem rationalChart_polynomialLocalization_le_ring (h : IsRationalTypeChart K t κ' z Pm R Kt) : polynomialLocalization (k := k) t z Pm ≤ R :=
  (Foliation.AllRanks.Local.GradedData.rationalChart_polynomialLocalization_le_localizationAt hPm h).trans (Foliation.AllRanks.Local.GradedData.rationalChart_localizationAt_le_ring hPm h)

theorem rationalChart_baseAdjoin_le_ring (h : IsRationalTypeChart K t κ' z Pm R Kt) :
    (Algebra.adjoin (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) (Set.range z)).restrictScalars k ≤ R :=
  (Foliation.AllRanks.Local.GradedData.rationalChart_baseAdjoin_le_polynomialAlgebra h).trans (Foliation.AllRanks.Local.GradedData.rationalChart_polynomialAlgebra_le_ring h)

theorem rationalChart_mem_span_parameters_of_mem_Pm (h : IsRationalTypeChart K t κ' z Pm R Kt) (x : polynomialLocalization (k := k) t z Pm)
    (hx : (x : E) ∈ Pm) :
    x ∈ Ideal.span {y : polynomialLocalization (k := k) t z Pm | ∃ j, (y : E) = z j} := by
  have hFR : ∀ c ∈ Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t, c ∈ R := fun c hc => Foliation.AllRanks.Local.GradedData.rationalChart_baseAdjoin_le_ring hPm h (Foliation.AllRanks.Local.GradedData.mem_restrictScalars_adjoin_of_mem _ _ hc)
  exact mem_span_of_decomposition hPm (Foliation.AllRanks.Local.GradedData.rationalChart_baseAdjoin_le_ring hPm h) (Foliation.AllRanks.Local.GradedData.apply_mem_restrictScalars_adjoin_range _ z) (fun a ha haP =>
    eq_sum_of_mem_Pm hPm hFR (fun y hy => Foliation.AllRanks.Local.GradedData.rationalChart_baseAdjoin_le_ring hPm h hy) (Foliation.AllRanks.Local.GradedData.rationalChart_parameter_mem_Pm h) ha haP) x hx

end Chart

end Foliation.AllRanks.Local.GradedData
