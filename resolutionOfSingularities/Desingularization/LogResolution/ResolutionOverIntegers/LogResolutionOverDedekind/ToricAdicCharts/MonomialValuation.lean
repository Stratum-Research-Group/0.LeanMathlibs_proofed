import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.FaceCharacter
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.UnitFaceContraction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
universe u

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {p : ℕ} [Fact p.Prime]
  {κd : Type u} [Field κd] [CharP κd p] {redd : k →+* κd} {eed md : ℕ} {sbd : Fin eed → k} {td : Fin md → k} {phd : k →+* k} {A : Subalgebra k K}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem unitMonomial_mem (T : ToricAdicChart p A Q e α β) {q : Fin r → ℤ} (hq : q ∈ Q) : unitMonomial e q ∈ A := T.emem q hq

theorem unitMonomial_mem_of_mem_spec (T : ToricAdicChart p A Q e α β) {R : Subalgebra k K} (hR : R ∈ spec A) {q : Fin r → ℤ}
    (hq : q ∈ Q) : unitMonomial e q ∈ R := by
  obtain ⟨P, -, rfl⟩ := hR
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P (unitMonomial_mem T hq)

variable (hM : ChartMonomialProperties k) (hB : FrobeniusLiftBase k p κd redd sbd td phd) (hpu : ¬ IsUnit (p : k)) (T : ToricAdicChart p A Q e α β)
include hM hB hpu T

theorem exists_isMonomialValuation {R : Subalgebra k K} (hR : R ∈ spec A) (hαR : unitMonomial e α ∈ nonUnitsIn R) (lam : (Fin r → ℤ) →+ ℤ)
    (h0 : ∀ q ∈ Q, 0 ≤ lam q) (hU : ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → lam q = 0)
    (hN : ∀ q ∈ Q, unitMonomial e q ∈ nonUnitsIn R → 0 < lam q) : ∃ v, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.IsMonomialValuation R e Q lam v := by
  obtain ⟨ha, hb, -⟩ := hM p κd redd eed md sbd td phd hB K A Q e α β hpu T R hR hαR
  obtain ⟨v, hv, htop, hexp⟩ := hb lam h0 hU hN
  obtain ⟨P, hP, rfl⟩ := hR
  have hnn : ∀ f ∈ localizationAt A P, 0 ≤ v f := by
    intro f hf
    by_cases hf0 : f = 0
    · rw [(htop f hf).2 hf0]; exact le_top
    obtain ⟨s, h, hE, rfl⟩ := ha f hf hf0
    rw [hexp s h hE]
    exact Finset.le_inf (fun q hq => WithTop.coe_nonneg.2 (h0 q (hE.1 hq)))
  have hmono : ∀ m ∈ Q, v (unitMonomial e m) = lam m := by
    intro m hm
    have hE : IsReducedMonomialExpansion (localizationAt A P) e Q {m} (fun _ => 1) := by
      refine ⟨by simpa using hm, ?_, ?_⟩
      · intro q hq q' hq' _; simp at hq hq'; rw [hq, hq']
      · intro q _; exact ⟨(localizationAt A P).one_mem, one_notMem_nonunitMonomialIdeal_localizationAt hP e Q⟩
    have := hexp {m} (fun _ => 1) hE
    simpa using this
  exact ⟨v, ⟨fun f hf g hg => (hv f hf g hg).1, fun f hf g hg => (hv f hf g hg).2, htop, hnn, hmono, hexp⟩⟩

theorem nonunitMonomialIdeal_mem_or_mem {R : Subalgebra k K} (hR : R ∈ spec A) (hαR : unitMonomial e α ∈ nonUnitsIn R) {x y : K} (hx : x ∈ R)
    (hy : y ∈ R) (hxy : x * y ∈ nonunitMonomialIdeal R e Q) : x ∈ nonunitMonomialIdeal R e Q ∨ y ∈ nonunitMonomialIdeal R e Q := by
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ R := fun q hq => unitMonomial_mem_of_mem_spec T hR hq
  have hF := isFace_setOf_isUnitIn_unitMonomial R e Q hQR
  obtain ⟨lam, h0, hz, hpos⟩ := exists_supporting_addMonoidHom_of_isFace T.toric hF
  obtain ⟨v, hv⟩ := exists_isMonomialValuation hM hB hpu T hR hαR lam h0 (fun q hq hu => hz q ⟨hq, hu⟩)
    (fun q hq hn => hpos q hq (fun h => hn.2 h.2))
  obtain ⟨ha, -⟩ := hM p κd redd eed md sbd td phd hB K A Q e α β hpu T R hR hαR
  have key : ∀ z ∈ R, z ∈ nonunitMonomialIdeal R e Q ↔ 0 < v z := by
    intro z hz'
    constructor
    · intro hzM
      have := (hv.le_apply_and_mem_of_mem_spanIn (S := {f | ∃ q ∈ Q, f = unitMonomial e q ∧ f ∈ nonUnitsIn R}) (fun f ⟨_, _, _, hn⟩ => hn.1)
        (N := 1) zero_le_one (by
          rintro f ⟨q, hq, rfl, hn⟩
          rw [hv.mono q hq]
          exact WithTop.coe_le_coe.2 (hpos q hq (fun h => hn.2 h.2))) hzM).1
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 zero_lt_one) this
    · intro hv0
      by_cases hz0 : z = 0
      · rw [hz0]; exact zero_mem_spanIn
      obtain ⟨s, h, hE, rfl⟩ := ha z hz' hz0
      rw [hv.exp s h hE] at hv0
      apply sum_mem_spanIn
      intro q hq
      have hlq : 0 < lam q := by
        have := lt_of_lt_of_le hv0 (Finset.inf_le hq)
        exact WithTop.coe_lt_coe.1 this
      have hqQ : q ∈ Q := hE.1 hq
      have hnU : ¬ IsUnitIn R (unitMonomial e q) := fun hu => (ne_of_gt hlq) (hz q ⟨hqQ, hu⟩)
      rw [mul_comm]
      exact mul_mem_spanIn (hE.2.2 q hq).1 (Submodule.subset_span ⟨q, hqQ, rfl, hQR q hqQ, hnU⟩)
  rw [key x hx, key y hy]
  rw [key _ (R.mul_mem hx hy), hv.mul x hx y hy] at hxy
  by_contra hno
  push Not at hno
  have h1 : v x = 0 := le_antisymm hno.1 (hv.nonneg x hx)
  have h2 : v y = 0 := le_antisymm hno.2 (hv.nonneg y hy)
  rw [h1, h2, add_zero] at hxy
  exact lt_irrefl _ hxy

theorem mul_sum_notMem_monomialSpanOfSet {R : Subalgebra k K} (hR : R ∈ spec A) (hαR : unitMonomial e α ∈ nonUnitsIn R) {F₁ : Set (Fin r → ℤ)}
    (hF₁ : IsFace Q F₁)
    (hFR : ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → q ∈ F₁) {s' : Finset (Fin r → ℤ)} {h : (Fin r → ℤ) → K}
    (hE : IsReducedMonomialExpansion R e Q s' h) (hs'F : ∀ q ∈ s', q ∈ F₁) (hne : s'.Nonempty) {t : K} (ht : t ∈ R)
    (htn : t ∉ monomialSpanOfSet R e {q | q ∈ Q ∧ q ∉ F₁}) :
    t * (∑ q ∈ s', unitMonomial e q * h q) ∉ monomialSpanOfSet R e {q | q ∈ Q ∧ q ∉ F₁} := by
  intro hmem
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ R := fun q hq => unitMonomial_mem_of_mem_spec T hR hq
  obtain ⟨ha, -⟩ := hM p κd redd eed md sbd td phd hB K A Q e α β hpu T R hR hαR
  have ht0 : t ≠ 0 := by rintro rfl; exact htn zero_mem_spanIn
  obtain ⟨st, g, hEt, rfl⟩ := ha t ht ht0
  obtain ⟨qt, hqt, hqtF⟩ : ∃ q ∈ st, q ∈ F₁ := by
    by_contra hno
    push Not at hno
    apply htn
    apply sum_mem_spanIn
    intro q hq
    rw [mul_comm]
    exact mul_mem_spanIn (hEt.2.2 q hq).1 (Submodule.subset_span ⟨q, ⟨hEt.1 hq, hno q hq⟩, rfl⟩)
  obtain ⟨qZ, hqZ⟩ := hne
  have hFRf := isFace_setOf_isUnitIn_unitMonomial R e Q hQR
  obtain ⟨l0, l0n, l0z, l0p⟩ := exists_supporting_addMonoidHom_of_isFace T.toric hFRf
  obtain ⟨l1, l1n, l1z, l1p⟩ := exists_supporting_addMonoidHom_of_isFace T.toric hF₁
  set N : ℤ := l0 qt + l0 qZ + 1 with hNdef
  have hN1 : 1 ≤ N := by
    have := l0n qt (hEt.1 hqt); have := l0n qZ (hE.1 hqZ); omega
  let lam : (Fin r → ℤ) →+ ℤ := N • l1 + l0
  have hlam : ∀ q, lam q = N * l1 q + l0 q := fun q => by
    simp [lam, AddMonoidHom.add_apply]
  obtain ⟨v, hv⟩ := exists_isMonomialValuation hM hB hpu T hR hαR lam
    (fun q hq => by rw [hlam]; have := l1n q hq; have := l0n q hq; nlinarith)
    (fun q hq hu => by rw [hlam, l1z q (hFR q hq hu), l0z q ⟨hq, hu⟩]; simp)
    (fun q hq hn => by
      rw [hlam]; have := l1n q hq; have := l0p q hq (fun h => hn.2 h.2); nlinarith)
  have hZR : (∑ q ∈ s', unitMonomial e q * h q) ∈ R :=
    R.sum_mem (fun q hq => R.mul_mem (hQR q (hE.1 hq)) (hE.2.2 q hq).1)
  have htR : (∑ q ∈ st, unitMonomial e q * g q) ∈ R := ht
  have hge := (hv.le_apply_and_mem_of_mem_spanIn (S := {f | ∃ q ∈ {q | q ∈ Q ∧ q ∉ F₁}, f = unitMonomial e q})
    (fun f ⟨q, hq, hf⟩ => hf ▸ hQR q hq.1) (N := (N : WithTop ℤ)) (WithTop.coe_nonneg.2 (by omega))
    (by
      rintro f ⟨q, ⟨hq, hqF⟩, rfl⟩
      rw [hv.mono q hq]
      apply WithTop.coe_le_coe.2
      rw [hlam]
      have := l1p q hq hqF; have := l0n q hq; nlinarith) hmem).1
  rw [hv.mul _ htR _ hZR, hv.exp st g hEt, hv.exp s' h hE] at hge
  have h1 : st.inf (fun q => ((lam q : ℤ) : WithTop ℤ)) ≤ ((l0 qt : ℤ) : WithTop ℤ) := by
    have := Finset.inf_le (f := fun q => ((lam q : ℤ) : WithTop ℤ)) hqt
    simpa [hlam, l1z qt hqtF] using this
  have h2 : s'.inf (fun q => ((lam q : ℤ) : WithTop ℤ)) ≤ ((l0 qZ : ℤ) : WithTop ℤ) := by
    have := Finset.inf_le (f := fun q => ((lam q : ℤ) : WithTop ℤ)) hqZ
    simpa [hlam, l1z qZ (hs'F qZ hqZ)] using this
  have h3 := le_trans hge (add_le_add h1 h2)
  rw [← WithTop.coe_add, WithTop.coe_le_coe] at h3
  omega

end

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {p : ℕ} [Fact p.Prime]
  {κd : Type u} [Field κd] [CharP κd p] {redd : k →+* κd} {eed md : ℕ} {sbd : Fin eed → k} {td : Fin md → k} {phd : k →+* k} {A : Subalgebra k K}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem monomialMaxIdeal_isPrime (hM : ChartMonomialProperties k) (hB : FrobeniusLiftBase k p κd redd sbd td phd) (hpu : ¬ IsUnit (p : k))
    (T : ToricAdicChart p A Q e α β) {P : Ideal A} (hP : P.IsPrime) (hαR : unitMonomial e α ∈ nonUnitsIn (localizationAt A P)) :
    (monomialMaxIdeal (localizationAt A P) e Q).IsPrime where
  ne_top' := by
    intro h
    have : (1 : localizationAt A P) ∈ monomialMaxIdeal (localizationAt A P) e Q := by rw [h]; trivial
    exact one_notMem_nonunitMonomialIdeal_localizationAt hP e Q this
  mem_or_mem' := by
    intro x y hxy
    exact nonunitMonomialIdeal_mem_or_mem hM hB hpu T ⟨P, hP, rfl⟩ hαR x.2 y.2 hxy

theorem sub_mem_span_of_isUnitIn_unitMonomial_sub (hM : ChartMonomialProperties k) (hB : FrobeniusLiftBase k p κd redd sbd td phd) (hpu : ¬ IsUnit (p : k))
    (T : ToricAdicChart p A Q e α β) {R : Subalgebra k K} (hR : R ∈ spec A) (hαR : unitMonomial e α ∈ nonUnitsIn R) {q q₀ : Fin r → ℤ}
    (hq : q ∈ Q) (hq₀ : q₀ ∈ Q) (hu : IsUnitIn R (unitMonomial e (q - q₀))) :
    q - q₀ ∈ Submodule.span ℤ {x | x ∈ Q ∧ IsUnitIn R (unitMonomial e x)} := by
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ R := fun q hq => unitMonomial_mem_of_mem_spec T hR hq
  have hF := isFace_setOf_isUnitIn_unitMonomial R e Q hQR
  obtain ⟨-, -, -, -, hd, -⟩ := hM p κd redd eed md sbd td phd hB K A Q e α β hpu T R hR hαR
  have step : ∀ a b : Fin r → ℤ, a ∈ Q → b ∈ Q → IsUnitIn R (unitMonomial e (a - b)) →
      ∃ c ∈ Q, IsUnitIn R (unitMonomial e c) ∧ ∃ m ∈ Q, a + c = b + m := by
    intro a b ha hb hab
    have hE : IsMonoidIdeal Q {x | ∃ m ∈ Q, x = b + m} :=
      ⟨by rintro _ ⟨m, hm, rfl⟩; exact Q.add_mem hb hm,
       by rintro _ ⟨m, hm, rfl⟩ c hc; exact ⟨m + c, Q.add_mem hm hc, by abel⟩⟩
    have hmem : unitMonomial e a ∈ monomialSpanOfSet R e {x | ∃ m ∈ Q, x = b + m} := by
      have : unitMonomial e a = unitMonomial e (a - b) * unitMonomial e b := by rw [← unitMonomial_add]; congr 1; abel
      rw [this]
      exact mul_mem_spanIn hab.1 (Submodule.subset_span ⟨b, ⟨0, Q.zero_mem, by simp⟩, rfl⟩)
    obtain ⟨c, hc, hcu, m, hm, hm'⟩ := (hd _ hE a ha).1 hmem
    exact ⟨c, hc, hcu, m, hm, hm'⟩
  obtain ⟨c, hc, hcu, m, hm, h1⟩ := step q q₀ hq hq₀ hu
  have hu' : IsUnitIn R (unitMonomial e (q₀ - q)) := by
    rw [show q₀ - q = -(q - q₀) by abel, unitMonomial_neg]
    exact ⟨hu.2.2, inv_ne_zero hu.2.1, by rw [inv_inv]; exact hu.1⟩
  obtain ⟨c', hc', hcu', m', hm', h2⟩ := step q₀ q hq₀ hq hu'
  have hsum : m + m' ∈ {x | x ∈ Q ∧ IsUnitIn R (unitMonomial e x)} := by
    have : m + m' = c + c' := by
      linear_combination -h1 - h2
    rw [this]; exact hF.add_mem ⟨hc, hcu⟩ ⟨hc', hcu'⟩
  have hmF := ((hF.add m hm m' hm').1 hsum).1
  have : q - q₀ = m - c := by
    linear_combination h1
  rw [this]
  exact Submodule.sub_mem _ (Submodule.subset_span hmF) (Submodule.subset_span ⟨hc, hcu⟩)

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
