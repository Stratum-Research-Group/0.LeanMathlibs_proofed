import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DominationUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LargerMonoidToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NatAddUnitVector
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionBlowup
open scoped BigOperators
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def ExistsDvrLocalizationWithNonUnit : Prop := ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  (B R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart B → R' ∈ spec B → ∀ x ∈ nonUnitsIn R', x ≠ 0 →
    ∃ O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O ∧ R' ≤ O ∧ x ∈ nonUnitsIn O ∧
      ∀ y ∈ O, ∃ a ∈ R', ∃ s ∈ R', IsUnitIn O s ∧ y = a / s

def SncComponentOtherMonomialsUnits : Prop := ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {m : ℕ} (D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)
  {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  IsAdmissibleFrame p true F → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D → LiesOver (spec A) F.X → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β →
  Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart (pullback F.X F.π) D A e α β → (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R) →
  Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasLogCoordinatesOnUnitLocus (pullback F.X F.π) D A Q e α →
  ∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → ∀ (C : LogCoordinates R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R)) (t : Fin C.r → Fin r → ℤ),
    (∀ i, t i ∈ Q) → (∀ i, IsUnitIn R ((C.e i : K) / unitMonomial e (t i))) → (∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) →
    ∀ j, ∀ O ∈ D j, R ≤ O → ∀ i, unitMonomial e (t i) ∈ nonUnitsIn O → ∀ l, l ≠ i → IsUnitIn O (unitMonomial e (t l))

theorem unitPointsOfLargerMonoidChartMemSpec_of_dvr_of_snc (hW : ExistsDvrLocalizationWithNonUnit.{u} p) (hS : SncComponentOtherMonomialsUnits.{u} p) : UnitPointsOfLargerMonoidChartMemSpec.{u} p := by
  classical
  intro K _ _ _ F m D A r Q Q' e α β hFOK hDD hOver hA hQT hβ T hB hU hPts hQ'T hQQ' hA'c hrad R' hR' hu
  have hAA' : A ≤ Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hmem' : ∀ q ∈ Q', unitMonomial e q ∈ Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}) :=
    fun q hq => Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
  have hA'R' := le_of_mem_spec hR'
  obtain ⟨R, hR, hd⟩ := exists_mem_spec_dominates_of_le hAA' hR'
  have hAR := le_of_mem_spec hR
  have hQA : ∀ q ∈ Q, unitMonomial e q ∈ A := fun q hq => T.emem q hq
  have hRu : IsUnitIn R (unitMonomial e α) := isUnitIn_of_dominates hd (hAR (hQA α T.αmem)) hu
  obtain ⟨C, hCQ, t, φ, ht, hφF, hφu, hφt, hdec, hCe, hc1, hc2⟩ := hPts R hR hRu
  have hrep := exists_eq_sub_add_sum_of_isUnitIn (R := R) hQT.2.2 hφu hφt hdec
  have hloc' : IsLocalSubalgebra R' := by obtain ⟨P, hP, rfl⟩ := hR'; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hP
  have hπR' : pullback F.X F.π R' = spanIn R' {unitMonomial e α} := pullback_eq_spanIn_of_dominates F hOver hR hloc' hd (hB R hR).1
  have h1π : (1 : K) ∈ pullback F.X F.π R' := by
    rw [hπR']
    show (1 : K) ∈ Submodule.span R' {unitMonomial e α}
    rw [Submodule.mem_span_singleton]
    exact ⟨⟨_, hu.2.2⟩, inv_mul_cancel₀ hu.2.1⟩
  have key : ∀ i, ∀ q ∈ Q', 0 ≤ φ i q := by
    intro i q hq
    by_contra hneg
    push_neg at hneg
    obtain ⟨j₀, O₀, hO₀, hRO₀, hti₀, -⟩ := hc1 i
    have hxR : unitMonomial e (t i) ∈ nonUnitsIn R := ⟨hAR (hQA _ (ht i)), fun h => hti₀.2 (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionBlowup.isUnitIn_of_le hRO₀ h)⟩
    have hxR' : unitMonomial e (t i) ∈ nonUnitsIn R' := hd.2 hxR
    obtain ⟨O', hO'd, hR'O', hxO', hloc⟩ := hW K _ R' hA'c hR' _ hxR' (unitMonomial_ne_zero _ _)
    have inO' : ∀ q ∈ Q, unitMonomial e q ∈ O' := fun q hq => hR'O' (hA'R' (hAA' (hQA q hq)))
    obtain ⟨N, hN⟩ := hβ.2 (t i) (ht i)
    have hhN : unitMonomial e (N • β) ∈ nonUnitsIn O' := by
      have e1 : unitMonomial e (N • β) = unitMonomial e (t i) * unitMonomial e (N • β - t i) := by
        rw [← unitMonomial_add]
        congr 1
        abel
      rw [e1]
      exact mul_mem_nonUnitsIn hxO' (inO' _ hN)
    have hhO' : unitMonomial e β ∈ O' := inO' _ hβ.1
    have hhnu : ¬ IsUnitIn O' (unitMonomial e β) := fun h => hhN.2 (by rw [unitMonomial_nsmul]; exact isUnitIn_pow h N)
    have hcomp : ∃ j, O' ∈ D j := by
      by_contra hno
      push_neg at hno
      have hsep : ∀ O ∈ ⋃ j, D j, R' ≤ O → ∃ f, f ∈ nonUnitsIn O ∧ f ∈ R' ∧ IsUnitIn O' f := by
        intro O hO hRO
        obtain ⟨j, hOj⟩ := Set.mem_iUnion.1 hO
        by_contra hall
        push_neg at hall
        have hle : O' ≤ O := by
          intro y hy
          obtain ⟨a, ha, s, hs, hsu, rfl⟩ := hloc y hy
          have hsO : IsUnitIn O s := by
            refine ⟨hRO hs, hsu.2.1, ?_⟩
            by_contra hns
            exact hall s ⟨hRO hs, fun h => hns h.2.2⟩ hs hsu
          rw [div_eq_mul_inv]
          exact O.mul_mem (hRO ha) hsO.2.2
        obtain ⟨l, hl⟩ := hc2 j O hOj (hd.1.trans hRO)
        have hOO' : O ≤ O' :=
          Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ProductOrthantFacets.le_of_isDVRSubalgebra_of_not_isUnitIn hO'd hle (inO' _ (ht l)) (unitMonomial_ne_zero _ _) hl.2
        apply hno j
        rw [le_antisymm hle hOO']
        exact hOj
      have hfin : {O | O ∈ ⋃ j, D j ∧ R' ≤ O}.Finite :=
        (Set.finite_iUnion (fun j => (hDD.1 j).1)).subset (fun O hO => hO.1)
      let g : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K → K := fun O =>
        if h : O ∈ ⋃ j, D j ∧ R' ≤ O then Classical.choose (hsep O h.1 h.2) else 1
      have hg : ∀ O (h : O ∈ ⋃ j, D j ∧ R' ≤ O), g O ∈ nonUnitsIn O ∧ g O ∈ R' ∧ IsUnitIn O' (g O) := by
        intro O h
        have : g O = Classical.choose (hsep O h.1 h.2) := dif_pos h
        rw [this]
        exact Classical.choose_spec (hsep O h.1 h.2)
      have hfR' : (∏ O ∈ hfin.toFinset, g O) ∈ R' :=
        prod_mem (fun O hO => (hg O (hfin.mem_toFinset.1 hO)).2.1)
      have hfU : IsUnitIn O' (∏ O ∈ hfin.toFinset, g O) :=
        isUnitIn_prod _ _ (fun O hO => (hg O (hfin.mem_toFinset.1 hO)).2.2)
      have hfI : (∏ O ∈ hfin.toFinset, g O) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R' := by
        refine ⟨hfR', fun O hO hRO => ?_⟩
        have hmem : O ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨hO, hRO⟩
        rw [← Finset.mul_prod_erase _ _ hmem]
        exact mul_mem_nonUnitsIn (hg O ⟨hO, hRO⟩).1
          (prod_mem (fun O₁ hO₁ => hRO (hg O₁ (hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hO₁))).2.1))
      have hfB : (∏ O ∈ hfin.toFinset, g O) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R' := by
        first
          | (unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul spanIn
             exact Submodule.subset_span ⟨1, h1π, _, hfI, (one_mul _).symm⟩)
          | (unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors
             exact Submodule.subset_span ⟨1, h1π, _, hfI, (one_mul _).symm⟩)
      have hfrad : (∏ O ∈ hfin.toFinset, g O) ∈ radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R') :=
        ⟨hfR', 1, by rw [pow_one]; exact Submodule.subset_span hfB⟩
      rw [hrad R' hR'] at hfrad
      obtain ⟨-, n, hn⟩ := hfrad
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show _ ∈ Submodule.span R' {unitMonomial e β} from hn)
      have hcN : (c : K) * unitMonomial e β ∈ nonUnitsIn O' := by
        rw [mul_comm]
        exact mul_mem_nonUnitsIn ⟨hhO', hhnu⟩ (hR'O' c.2)
      have hcc : (c : K) * unitMonomial e β = (∏ O ∈ hfin.toFinset, g O) ^ n := hc
      rw [hcc] at hcN
      exact hcN.2 (isUnitIn_pow hfU n)
    obtain ⟨j, hO'j⟩ := hcomp
    have hRO' : R ≤ O' := hd.1.trans hR'O'
    have hoth := hS K F D A Q e α β hFOK hDD hOver hA T hB hU hPts R hR hRu C t ht hCe hCQ j O' hO'j hRO' i hxO'
    have := (apply_nonneg_and_eq_zero_of_mem_nonUnitsIn (Q := Q) hRO' i hxO' hoth (hrep q)).1 (hR'O' (hA'R' (hmem' q hq)))
    omega
  have hA'R : Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}) ≤ R := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨q, hq, rfl⟩)
    · exact hAR hx
    · obtain ⟨f₁, -, f₂, -, u1, u2, hx⟩ := hrep q
      rw [hx, unitMonomial_add, unitMonomial_sub]
      exact R.mul_mem (R.mul_mem u1.1 u2.2.2)
        (unitMonomial_sum_smul_mem e t _ (fun l => key l q hq) (fun l => hAR (hQA _ (ht l))))
  rw [eq_of_dominates_of_le hR' hd hA'R]
  exact hR

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
