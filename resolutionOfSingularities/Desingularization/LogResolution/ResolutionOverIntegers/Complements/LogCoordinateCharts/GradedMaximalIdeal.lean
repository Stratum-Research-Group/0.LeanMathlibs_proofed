import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LexGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PrimeSpanOfParameters
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

@[instance_reducible]
noncomputable def gradedRingOfIsHomogeneous (hG : GradingProperties k) {j : ℕ} (G : TorusGrading k K j) {A : Subalgebra k K} (hA : G.IsHomogeneous A) :
    (letI : DecidableEq (Lex (Fin j → ℤ)) := fun a b => LinearOrder.toDecidableEq a b
    GradedRing (LexGrading.lexGrading G A)) :=
  letI : DecidableEq (Lex (Fin j → ℤ)) := fun a b => LinearOrder.toDecidableEq a b
  { toGradedMonoid := LexGrading.instGradedMonoidLexGrading G A,
    toDecomposition := (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (LexGrading.iSupIndep_lexGrading G A)
      (LexGrading.iSup_eq_top_of_isHomogeneous hG hA)).chooseDecomposition }

theorem mem_closure_of_mem_maxHomogeneousSubideal (hG : GradingProperties k) {j : ℕ} (G : TorusGrading k K j) {A : Subalgebra k K} (hA : G.IsHomogeneous A)
    (P : Ideal A) (Q : K → Prop) (hQ : ∀ y : A, y ∈ P → Q (y : K)) (z : A)
    (hz : z ∈ (letI : DecidableEq (Lex (Fin j → ℤ)) := fun a b => LinearOrder.toDecidableEq a b
      letI : GradedRing (LexGrading.lexGrading G A) := gradedRingOfIsHomogeneous hG G hA; (P.homogeneousCore (LexGrading.lexGrading G A)).toIdeal)) :
    (z : K) ∈ AddSubmonoid.closure {x | x ∈ A ∧ Q x ∧ ∃ l, x ∈ G.pc l} := by
  classical
  letI : DecidableEq (Lex (Fin j → ℤ)) := fun a b => LinearOrder.toDecidableEq a b
  letI : GradedRing (LexGrading.lexGrading G A) := gradedRingOfIsHomogeneous hG G hA
  have hhom := (P.homogeneousCore (LexGrading.lexGrading G A)).isHomogeneous
  have e := DirectSum.sum_support_decompose (LexGrading.lexGrading G A) z
  have e' : (z : K) = ∑ i ∈ (DirectSum.decompose (LexGrading.lexGrading G A) z).support,
      (((DirectSum.decompose (LexGrading.lexGrading G A) z i : A) : K)) := by
    conv_lhs => rw [← e]
    push_cast; rfl
  rw [e']
  refine AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.subset_closure ?_
  refine ⟨(DirectSum.decompose (LexGrading.lexGrading G A) z i : A).2, hQ _ ?_, ofLex i, (DirectSum.decompose (LexGrading.lexGrading G A) z i).2⟩
  exact Ideal.toIdeal_homogeneousCore_le _ _ (hhom i hz)

end

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem maximalIdeal_eq_span_singleton {R : Subalgebra k K} [IsLocalRing R] {f : K} (hf : f ∈ R) (hmax : nonUnitsIn R = spanIn R {f}) :
    maximalIdeal R = Ideal.span {(⟨f, hf⟩ : R)} := by
  ext y
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← NormalAffineChart.isUnitIn_iff_isUnit, mem_span_singleton_iff hf]
  have h1 : (y : K) ∈ nonUnitsIn R ↔ ¬ IsUnitIn R y := ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩
  rw [← h1, hmax]
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, a.2, by rw [← ha, Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨c, hc, e⟩; exact ⟨⟨c, hc⟩, by rw [Subalgebra.smul_def, smul_eq_mul]; exact e.symm⟩

theorem comapMaximalIdeal_le_of_ne_zero_mem {A R : Subalgebra k K} (hRpt : IsChartPoint R) (hloc : IsLocalSubalgebra R) (hAR : IsLocalizationOf A R) {f : K}
    (hfN : f ∈ nonUnitsIn R) (hmax : nonUnitsIn R = spanIn R {f}) {P' : Ideal A} (hP' : P'.IsPrime)
    (hle : P' ≤ NormalAffineChart.comapMaximalIdeal hAR.1 hloc) {g : A} (hg : g ∈ P') (hg0 : (g : K) ≠ 0) : NormalAffineChart.comapMaximalIdeal hAR.1 hloc ≤ P' := by
  intro z hz
  by_cases hz0 : (z : K) = 0
  · have : z = 0 := Subtype.ext hz0
    rw [this]; exact zero_mem _
  have := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hRpt
  have := MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hRpt
  have hprinc : (maximalIdeal R).IsPrincipal := ⟨⟨_, maximalIdeal_eq_span_singleton hfN.1 hmax⟩⟩
  have hpow := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 5 7).mp hprinc
  set zR : R := ⟨z, hAR.1 z.2⟩ with hzR
  set gR : R := ⟨g, hAR.1 g.2⟩ with hgR
  have hzR0 : Ideal.span {zR} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; intro h; exact hz0 (congrArg Subtype.val h)
  have hgR0 : Ideal.span {gR} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; intro h; exact hg0 (congrArg Subtype.val h)
  obtain ⟨a, ha⟩ := hpow _ hzR0
  obtain ⟨b, hb⟩ := hpow _ hgR0
  have hgP : ¬ IsUnitIn R (g : K) := (NormalAffineChart.mem_comapMaximalIdeal_iff hAR.1 hloc g).1 (hle hg)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.one_eq_top, Ideal.span_singleton_eq_top] at hb
    exact hgP ((NormalAffineChart.isUnitIn_iff_isUnit gR).2 hb)
  have hspan : Ideal.span {zR ^ b} = Ideal.span {gR ^ a} := by
    rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, ha, hb, ← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 hspan
  set w : R := ((u⁻¹ : Rˣ) : R)
  have hzw : zR ^ b = gR ^ a * w := by
    rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨c, hc, s, hs, hsu, hw⟩ := hAR.2 (w : K) w.2
  have hs0 := hsu.2.1
  have key : s * (z : K) ^ b = c * (g : K) ^ a := by
    have := congrArg Subtype.val hzw
    simp only [SubmonoidClass.coe_pow, Subalgebra.coe_mul] at this
    rw [this, hw]; field_simp; ring
  have hmem : (⟨s, hs⟩ : A) * z ^ b ∈ P' := by
    have e : (⟨s, hs⟩ : A) * z ^ b = ⟨c, hc⟩ * g ^ a := Subtype.ext (by push_cast; exact key)
    rw [e]
    by_cases ha0 : a = 0
    · exfalso
      rw [ha0, pow_zero, Ideal.one_eq_top, Ideal.span_singleton_eq_top] at ha
      exact (NormalAffineChart.mem_comapMaximalIdeal_iff hAR.1 hloc z).1 hz ((NormalAffineChart.isUnitIn_iff_isUnit zR).2 ha)
    · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hg a (Nat.pos_of_ne_zero ha0))
  rcases hP'.mem_or_mem hmem with h1 | h2
  · exact absurd hsu ((NormalAffineChart.mem_comapMaximalIdeal_iff hAR.1 hloc _).1 (hle h1))
  · exact hP'.mem_of_pow_mem b h2

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals
