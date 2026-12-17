import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.MonomialChart
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents (unitMonomial_add unitMonomial_zero unitMonomial_ne_zero unitMonomial_neg unitMonomial_nsmul mem_spanIn_singleton_iff
  radicalIn_singleton_subset_of_pow_eq_mul le_of_mem_spec unitMonomial_sub LogRegularOfDVR logRegularOfDVR exists_isUnitIn_div_zpow isChartPoint_and_exists_eq_div_of_isNormalVariety exists_nonneg_isUnitIn_div_zpow_of_nonunits_mem_span not_isUnitIn_of_mem_spanIn_nonUnitsIn)

universe u
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.BoundaryComponentsFacets

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

theorem isPrime_span_unitMonomial_not_mem_face {A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : IsMonomialChart A Q e α β) {R : Subalgebra k K} (hR : R ∈ spec A) (hαR : unitMonomial e α ∈ nonUnitsIn R)
    (F : AddSubmonoid (Fin r → ℤ)) (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F)
    (hunit : ∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → a ∈ F) :
    (Ideal.span {x : R | ∃ a ∈ Q, a ∉ F ∧ (x : K) = unitMonomial e a}).IsPrime := by
  classical
  obtain ⟨hexp, hval, -, -, hd, -, hf⟩ := T.mono R hR hαR
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ R := fun q hq => unitMonomial_mem_of_mem_spec T hR hq
  have hFiff : ∀ a ∈ Q, ∀ b ∈ Q, (a + b ∈ (F : Set (Fin r → ℤ)) ↔
      a ∈ (F : Set (Fin r → ℤ)) ∧ b ∈ (F : Set (Fin r → ℤ))) := fun a ha b hb =>
    ⟨fun h => ⟨hface a ha b hb h, hface b hb a ha (by rwa [add_comm])⟩, fun h => F.add_mem h.1 h.2⟩
  obtain ⟨lF, hlF⟩ := exists_functional_exposing_face Q T.toric.1 (F : Set (Fin r → ℤ)) F.zero_mem hFiff
  have hUiff : ∀ a ∈ Q, ∀ b ∈ Q, (a + b ∈ {a | IsUnitIn R (unitMonomial e a)} ↔
      a ∈ {a | IsUnitIn R (unitMonomial e a)} ∧ b ∈ {a | IsUnitIn R (unitMonomial e a)}) := fun a ha b hb => by
    simp only [Set.mem_setOf_eq, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents.unitMonomial_add]; exact isUnitIn_mul_iff (hQR a ha) (hQR b hb)
  obtain ⟨mu, hmu⟩ := exists_functional_exposing_face Q T.toric.1 {a | IsUnitIn R (unitMonomial e a)}
    (by simp only [Set.mem_setOf_eq, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents.unitMonomial_zero]; exact isUnitIn_one R) hUiff
  let E : Set (Fin r → ℤ) := {a | a ∈ Q ∧ a ∉ (F : Set (Fin r → ℤ))}
  have hEid : IsMonoidIdeal Q E :=
    ⟨fun a ha => ha.1, fun a ha b hb => ⟨Q.add_mem ha.1 hb, fun h => ha.2 (hface a ha.1 b hb h)⟩⟩
  have hout : ∀ q ∈ Q, unitMonomial e q ∈ monomialSpanOfSet R e E → q ∉ F := by
    intro q hq hqE hqF
    obtain ⟨b, hb, hbu, hqb⟩ := (hd E hEid q hq).1 hqE
    exact hqb.2 (F.add_mem hqF (hunit b hb hbu))
  let I : Ideal R := Ideal.span {x : R | ∃ a ∈ Q, a ∉ F ∧ (x : K) = unitMonomial e a}
  have hne0 : ∀ z : R, z ∉ I → (z : K) ≠ 0 := fun z hz h0 =>
    hz (by rw [show z = 0 from Subtype.ext h0]; exact I.zero_mem)
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h1
    have := mem_monomialSpanOfSet_of_mem_span (R := R) Q e (F : Set (Fin r → ℤ)) h1
    rw [show ((1 : R) : K) = unitMonomial e 0 by simp [Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents.unitMonomial_zero]] at this
    exact hout 0 Q.zero_mem this F.zero_mem
  · intro x y hxy
    by_contra hcon
    push Not at hcon
    obtain ⟨hx, hy⟩ := hcon
    have key : ∀ z : R, z ∉ I → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h ∧
        (z : K) = ∑ q ∈ s, unitMonomial e q * h q ∧ ∃ q ∈ s, q ∈ F := by
      intro z hz
      obtain ⟨s, h, hE, hzs⟩ := hexp z z.2 (hne0 z hz)
      refine ⟨s, h, hE, hzs, ?_⟩
      by_contra hno; push Not at hno
      exact hz (mem_span_of_eq_sum_unitMonomial_not_mem (F := (F : Set (Fin r → ℤ))) hQR s h hE.1 (fun q hq => (hE.2.2 q hq).1) hno hzs)
    obtain ⟨s₁, h₁, hE₁, hx₁, q₁, hq₁s, hq₁F⟩ := key x hx
    obtain ⟨s₂, h₂, hE₂, hy₂, q₂, hq₂s, hq₂F⟩ := key y hy
    have hq₁Q : q₁ ∈ Q := hE₁.1 hq₁s
    have hq₂Q : q₂ ∈ Q := hE₂.1 hq₂s
    let M : ℤ := mu q₁ + mu q₂ + 1
    let lam : (Fin r → ℤ) →+ ℤ := M • lF + mu
    have hlam : ∀ q, lam q = M * lF q + mu q := fun q => by simp [lam]
    have hM0 : 0 < M := by
      have := (hmu q₁ hq₁Q).1; have := (hmu q₂ hq₂Q).1; simp only [M]; omega
    obtain ⟨v, hvm, -, hvx⟩ := hval lam
      (fun q hq => by rw [hlam]; exact add_nonneg (mul_nonneg hM0.le (hlF q hq).1) (hmu q hq).1)
      (fun q hq hu => by rw [hlam, (hlF q hq).2.2 (hunit q hq hu), (hmu q hq).2.2 hu]; ring)
      (fun q hq hn => by
        rw [hlam]
        have h3 : mu q ≠ 0 := fun h0 => hn.2 ((hmu q hq).2.1 h0)
        have := mul_nonneg hM0.le (hlF q hq).1
        have := (hmu q hq).1
        omega)
    have hv1 : v (x : K) ≤ ((mu q₁ : ℤ) : WithTop ℤ) := by
      rw [hx₁, hvx s₁ h₁ hE₁]
      refine (Finset.inf_le hq₁s).trans ?_
      rw [hlam, (hlF q₁ hq₁Q).2.2 hq₁F]; simp
    have hv2 : v (y : K) ≤ ((mu q₂ : ℤ) : WithTop ℤ) := by
      rw [hy₂, hvx s₂ h₂ hE₂]
      refine (Finset.inf_le hq₂s).trans ?_
      rw [hlam, (hlF q₂ hq₂Q).2.2 hq₂F]; simp
    have hxy0 : ((x * y : R) : K) ≠ 0 := by
      rw [Subalgebra.coe_mul]; exact mul_ne_zero (hne0 x hx) (hne0 y hy)
    obtain ⟨s, h, hE, hs⟩ := hexp _ (x * y).2 hxy0
    have hmemE := mem_monomialSpanOfSet_of_mem_span (R := R) Q e (F : Set (Fin r → ℤ)) hxy
    rw [hs] at hmemE
    have hall := (hf E hEid s h hE).1 hmemE
    have hge : ((M : ℤ) : WithTop ℤ) ≤ v ((x * y : R) : K) := by
      rw [hs, hvx s h hE]
      refine Finset.le_inf fun q hq => ?_
      have hqQ := hE.1 hq
      have hqF := hout q hqQ (hall q hq)
      have h1 : lF q ≠ 0 := fun h0 => hqF ((hlF q hqQ).2.1 h0)
      have h2 := (hlF q hqQ).1
      have h3 := (hmu q hqQ).1
      have h1' : 1 ≤ lF q := by omega
      rw [hlam]; exact_mod_cast (show M ≤ M * lF q + mu q by nlinarith)
    have hprod : v ((x * y : R) : K) = v x + v y := by
      rw [Subalgebra.coe_mul]; exact (hvm x x.2 y y.2).1
    rw [hprod] at hge
    have h4 := hge.trans (add_le_add hv1 hv2)
    rw [← WithTop.coe_add] at h4
    have h5 := WithTop.coe_le_coe.1 h4
    simp only [M] at h5; omega

theorem exists_isUnitIn_div_pow_of_mem (T : IsMonomialChart A Q e α β) {ξ : Subalgebra k K} (hξA : ξ ∈ spec A) (hαξ : unitMonomial e α ∈ nonUnitsIn ξ)
    {φ : (Fin r → ℤ) →+ ℤ} (hφ0 : ∀ q ∈ Q, 0 ≤ φ q) {g : K} (hgξ : g ∈ ξ)
    (hU4 : ∀ b, IsUnitIn ξ (unitMonomial e b / g ^ (φ b)))
    (hmax : ∀ h ∈ ξ, ¬ IsUnitIn ξ h → h ∈ nonunitMonomialIdeal ξ e Q) {x : K} (hx : x ∈ ξ) (hx0 : x ≠ 0) :
    ∃ n : ℤ, 0 ≤ n ∧ IsUnitIn ξ (x / g ^ n) := by
  classical
  obtain ⟨s, h, hE, hxs⟩ := (T.mono ξ hξA hαξ).1 x hx hx0
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hxs; exact hx0 hxs
  obtain ⟨q₀, hq₀s, hmin⟩ := s.exists_min_image φ hne
  have hsing : ∀ q ∈ s, q = q₀ := by
    intro q hq
    refine (hE.2.1 q₀ hq₀s q hq ?_).symm
    have hd : 0 ≤ φ (q - q₀) := by rw [map_sub]; have := hmin q hq; omega
    have : unitMonomial e q / unitMonomial e q₀ = unitMonomial e (q - q₀) / g ^ (φ (q - q₀)) * g ^ (φ (q - q₀)) := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents.unitMonomial_sub]
      by_cases hg0 : g = 0
      · have := (hU4 (q - q₀)).2.1
        rw [hg0] at this
        rcases eq_or_ne (φ (q - q₀)) 0 with h0 | h0
        · simp [h0]
        · exact absurd (by rw [zero_zpow _ h0, div_zero]) this
      · rw [div_mul_cancel₀ _ (zpow_ne_zero _ hg0)]
    rw [this]
    exact ξ.mul_mem (hU4 (q - q₀)).1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.zpow_mem_of_nonneg hgξ hd)
  have hs : s = {q₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hq₀s, hsing⟩
  rw [hs, Finset.sum_singleton] at hxs
  have hhu : IsUnitIn ξ (h q₀) := by
    by_contra hn
    exact (hE.2.2 q₀ hq₀s).2 (hmax _ (hE.2.2 q₀ hq₀s).1 hn)
  refine ⟨φ q₀, hφ0 q₀ (hE.1 hq₀s), ?_⟩
  rw [hxs, mul_comm, mul_div_assoc]
  exact LocalToricChart.isUnitIn_mul hhu (hU4 q₀)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.BoundaryComponentsFacets
