import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution

universe u

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {π : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {nD : ℕ} {D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)}
  {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem isUnitIn_unitMonomial_of_isUnitIn_of_le (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) (hb : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β) {u ρ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hu : u ∈ spec A) (hπu : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D u ⊆ u) (huρ : u ≤ ρ) (Cu : LogCoordinates u (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D u))
    (hnon : ∀ a ∈ Cu.Q, a ≠ 0 → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial Cu.e a ∈ nonUnitsIn ρ) {q : Fin r → ℤ} (hq : q ∈ Q)
    (h : IsUnitIn ρ (unitMonomial e q)) : IsUnitIn u (unitMonomial e q) := by
  obtain ⟨a, ha, hau⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.exists_isUnitIn_div_monomial Cu (DualMonomials.unitMonomial_mem_boundaryMonoid_of_isBoundaryCompatibleChart T hb hu hq hπu)
  by_cases ha0 : a = 0
  · subst ha0
    have h1 : (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial Cu.e 0 : K) = 1 := unitMonomial_zero Cu.e
    rw [h1, div_one] at hau
    exact hau
  · exfalso
    have hm := hnon a ha ha0
    apply hm.2
    have hne : (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial Cu.e a : K) ≠ 0 := unitMonomial_ne_zero Cu.e a
    have hq0 : unitMonomial e q ≠ 0 := unitMonomial_ne_zero e q
    have : (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial Cu.e a : K) = unitMonomial e q / (unitMonomial e q / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial Cu.e a) := by
      field_simp
    rw [this]
    exact isUnitIn_div h (isUnitIn_of_le huρ hau)

theorem single_eq_sum_toNat_smul_of_isUnitIn {u ρ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (huρ : u ≤ ρ) {πu πρ : Set K} (Cu : LogCoordinates u πu)
    (Cρ : LogCoordinates ρ πρ) (hCuQ : ∀ a, a ∈ Cu.Q ↔ ∀ i, 0 ≤ a i) (hCρQ : ∀ a, a ∈ Cρ.Q ↔ ∀ i, 0 ≤ a i)
    (b : Fin Cu.r → Fin Cρ.r → ℤ) (hbQ : ∀ l, b l ∈ Cρ.Q)
    (hbu : ∀ l, IsUnitIn ρ (unitMonomial Cu.e (Pi.single l 1) / unitMonomial Cρ.e (b l))) (i : Fin Cρ.r) {t : Fin r → ℤ}
    (hCt : IsUnitIn ρ ((Cρ.e i : K) / unitMonomial e t)) {a : Fin Cu.r → ℤ} (ha : a ∈ Cu.Q)
    (hau : IsUnitIn u (unitMonomial e t / unitMonomial Cu.e a)) : (Pi.single i 1 : Fin Cρ.r → ℤ) = ∑ l, (a l).toNat • b l := by
  classical
  have hsQ : (Pi.single i 1 : Fin Cρ.r → ℤ) ∈ Cρ.Q := by
    rw [hCρQ]; intro j; by_cases hj : j = i
    · subst hj; simp
    · rw [Pi.single_eq_of_ne hj]
  have hSQ : (∑ l, (a l).toNat • b l) ∈ Cρ.Q :=
    AddSubmonoid.sum_mem _ fun l _ => AddSubmonoid.nsmul_mem _ (hbQ l) _
  refine eq_of_isUnitIn_unitMonomial_div Cρ hsQ hSQ ?_
  rw [unitMonomial_single]
  refine isUnitIn_div_trans hCt ?_ (unitMonomial_ne_zero e t)
  refine isUnitIn_div_trans (isUnitIn_div_of_le huρ hau) ?_ (unitMonomial_ne_zero Cu.e a)
  have hdec := eq_sum_toNat_smul_single a ((hCuQ a).1 ha)
  have hx : unitMonomial Cu.e a = ∏ l, unitMonomial Cu.e (Pi.single l 1) ^ (a l).toNat := by
    conv_lhs => rw [hdec]
    rw [unitMonomial_sum]
    exact Finset.prod_congr rfl fun l _ => unitMonomial_nsmul _ _ _
  rw [hx, unitMonomial_sum]
  refine isUnitIn_prod_div_prod _ _ _ fun l _ => ?_
  rw [unitMonomial_nsmul]
  exact isUnitIn_pow_div_pow (hbu l) _

theorem exists_exponent_ne_zero_of_isBoundaryCompatibleChart (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) (hb : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β) {u : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hu : u ∈ spec A) (hπu : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D u ⊆ u) (Cu : LogCoordinates u (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D u)) (hCuQ : ∀ a, a ∈ Cu.Q ↔ ∀ i, 0 ≤ a i)
    {n : ℕ} (t : Fin n → Fin r → ℤ) (a : Fin n → Fin Cu.r → ℤ) (ha : ∀ i, a i ∈ Cu.Q)
    (hau : ∀ i, IsUnitIn u (unitMonomial e (t i) / unitMonomial Cu.e (a i))) (c : Fin n → ℕ) (f₁ f₂ : Fin r → ℤ)
    (hf₁ : IsUnitIn u (unitMonomial e f₁)) (hf₂ : IsUnitIn u (unitMonomial e f₂)) (hdec : β + f₂ = f₁ + ∑ i, c i • t i) :
    ∀ l, ∃ i, (a i l).toNat ≠ 0 := by
  classical
  intro l
  have hβQ := T.βint.1
  obtain ⟨aβ, haβ, haβu⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.exists_isUnitIn_div_monomial Cu (DualMonomials.unitMonomial_mem_boundaryMonoid_of_isBoundaryCompatibleChart T hb hu hβQ hπu)
  have haβu' : IsUnitIn u (unitMonomial e β / unitMonomial Cu.e aβ) := haβu
  have hSQ : (∑ i, c i • a i) ∈ Cu.Q :=
    AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _ (ha i) _
  have hprod0 : (∏ i, unitMonomial e (t i) ^ c i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (unitMonomial_ne_zero e _)
  have heq : unitMonomial e β * unitMonomial e f₂ = unitMonomial e f₁ * ∏ i, unitMonomial e (t i) ^ c i := by
    rw [← unitMonomial_add, hdec, unitMonomial_add, unitMonomial_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => unitMonomial_nsmul _ _ _
  have hβP : IsUnitIn u (unitMonomial e β / ∏ i, unitMonomial e (t i) ^ c i) := by
    have : unitMonomial e β / ∏ i, unitMonomial e (t i) ^ c i = unitMonomial e f₁ / unitMonomial e f₂ := by
      rw [div_eq_div_iff hprod0 (unitMonomial_ne_zero e f₂), heq]
    rw [this]; exact isUnitIn_div hf₁ hf₂
  have hPx : IsUnitIn u ((∏ i, unitMonomial e (t i) ^ c i) / unitMonomial Cu.e (∑ i, c i • a i)) := by
    rw [unitMonomial_sum]
    refine isUnitIn_prod_div_prod _ _ _ fun i _ => ?_
    rw [unitMonomial_nsmul]; exact isUnitIn_pow_div_pow (hau i) _
  have hA : aβ = ∑ i, c i • a i :=
    eq_of_isUnitIn_unitMonomial_div Cu haβ hSQ (isUnitIn_div_trans (isUnitIn_div_symm haβu') (isUnitIn_div_trans hβP hPx hprod0) (unitMonomial_ne_zero e β))
  obtain ⟨a₀, ha₀, hint, hrad⟩ := Cu.bdry
  have hβmem : unitMonomial e β ∈ u := MonomialValuationExistence.unitMonomial_mem_of_mem_spec T hu hβQ
  have hβrad : unitMonomial e β ∈ radicalIn u {unitMonomial Cu.e a₀} := by
    have h1 : unitMonomial e β ∈ radicalIn u (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D u) := by
      rw [(hb u hu).2]
      exact ⟨hβmem, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    rw [hrad] at h1
    exact h1
  obtain ⟨-, N, hN⟩ := hβrad
  obtain ⟨s, hs, hsN⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.mem_spanIn_singleton.1 hN
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [zero_mul] at hsN; exact pow_ne_zero N (unitMonomial_ne_zero e β) hsN
  have hsM : s ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) u := by
    refine ⟨hs, hs0, fun f hf => ?_⟩
    have hf' : f ∈ radicalIn u (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D u) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.subset_radicalIn hπu hf
    rw [(hb u hu).2] at hf'
    refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction.mem_radicalIn_singleton_trans hf' ⟨hβmem, N, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.mem_spanIn_singleton.2
      ⟨unitMonomial Cu.e a₀, Cu.mem a₀ ha₀, by rw [hsN]; ring⟩⟩
  obtain ⟨γ, hγ, hγu⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.exists_isUnitIn_div_monomial Cu hsM
  have hγu' : IsUnitIn u (s / unitMonomial Cu.e γ) := hγu
  have hNeq : N • aβ = γ + a₀ := by
    refine eq_of_isUnitIn_unitMonomial_div Cu (AddSubmonoid.nsmul_mem _ haβ _) (Cu.Q.add_mem hγ ha₀) ?_
    rw [unitMonomial_nsmul, unitMonomial_add]
    have h1 : IsUnitIn u (unitMonomial Cu.e aβ ^ N / unitMonomial e β ^ N) := isUnitIn_pow_div_pow (isUnitIn_div_symm haβu') N
    refine isUnitIn_div_trans h1 ?_ (pow_ne_zero _ (unitMonomial_ne_zero e β))
    rw [hsN]
    have h2 : IsUnitIn u (unitMonomial Cu.e a₀ / unitMonomial Cu.e a₀) := by
      rw [div_self (unitMonomial_ne_zero Cu.e a₀)]; exact isUnitIn_one
    exact isUnitIn_mul_div_mul hγu' h2
  have ha₀l : 1 ≤ a₀ l := by
    have hsl : (Pi.single l 1 : Fin Cu.r → ℤ) ∈ Cu.Q := by
      rw [hCuQ]; intro j; by_cases hj : j = l
      · subst hj; simp
      · rw [Pi.single_eq_of_ne hj]
    obtain ⟨m, hm⟩ := hint _ hsl
    have h1 := (hCuQ _).1 hm l
    have h2 := (hCuQ _).1 ha₀ l
    rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul] at h1
    nlinarith
  have haβl : 1 ≤ aβ l := by
    have h1 := congrFun hNeq l
    simp only [Pi.smul_apply, Pi.add_apply, nsmul_eq_mul] at h1
    have h2 := (hCuQ _).1 hγ l
    have h3 := (hCuQ _).1 haβ l
    by_contra hlt
    have : aβ l = 0 := by omega
    rw [this, mul_zero] at h1
    omega
  by_contra hall
  push Not at hall
  have hzero : ∀ i, a i l = 0 := fun i => by
    have := hall i
    have h0 := (hCuQ _).1 (ha i) l
    omega
  have := congrFun hA l
  rw [Finset.sum_apply] at this
  simp only [Pi.smul_apply, hzero, smul_zero, Finset.sum_const_zero] at this
  omega

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartLogCoordinates
