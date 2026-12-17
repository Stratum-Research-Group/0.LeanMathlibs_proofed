import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ExposedFaces
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialSpanOfSet
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialSpanOfSetSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartPropertiesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceIdealPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceIdealPrimeSupplement
open scoped BigOperators
section
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.toricChartFaceIdealPrime_of_monomialStructure (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChartMonomialStructure k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ToricChartFaceIdealPrime k := by
  intro K _ _ _ A p r Q e α hp hnu hPU T R hR F hFQ hface hunit
  classical
  obtain ⟨hexp, hval, -, hd, -, hf⟩ := hM K A p Q e α hp hnu hPU T R hR
  have hQR : ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R := fun q hq => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.unitMonomial_mem_of_mem_spec T hR hq
  have hFiff : ∀ a ∈ Q, ∀ b ∈ Q, (a + b ∈ (F : Set (Fin r → ℤ)) ↔
      a ∈ (F : Set (Fin r → ℤ)) ∧ b ∈ (F : Set (Fin r → ℤ))) := fun a ha b hb =>
    ⟨fun h => ⟨hface a ha b hb h, hface b hb a ha (by rwa [add_comm])⟩, fun h => F.add_mem h.1 h.2⟩
  obtain ⟨lF, hlF⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.exists_functional_exposing_face Q T.toric.1 (F : Set (Fin r → ℤ)) F.zero_mem hFiff
  have hUiff : ∀ a ∈ Q, ∀ b ∈ Q, (a + b ∈ {a | _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a)} ↔
      a ∈ {a | _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a)} ∧ b ∈ {a | _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a)}) := fun a ha b hb => by
    simp only [Set.mem_setOf_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.unitMonomial_add]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.isUnitIn_mul_iff (hQR a ha) (hQR b hb)
  obtain ⟨mu, hmu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.exists_functional_exposing_face Q T.toric.1 {a | _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a)}
    (by simp only [Set.mem_setOf_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.unitMonomial_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.isUnitIn_one R) hUiff
  let E : Set (Fin r → ℤ) := {a | a ∈ Q ∧ a ∉ (F : Set (Fin r → ℤ))}
  have hEid : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E :=
    ⟨fun a ha => ha.1, fun a ha b hb => ⟨Q.add_mem ha.1 hb, fun h => ha.2 (hface a ha.1 b hb h)⟩⟩
  have hout : ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet R e E → q ∉ F := by
    intro q hq hqE hqF
    obtain ⟨b, hb, hbu, hqb⟩ := (hd E hEid q hq).1 hqE
    exact hqb.2 (F.add_mem hqF (hunit b hb hbu))
  let I : Ideal R := Ideal.span {x : R | ∃ a ∈ Q, a ∉ F ∧ (x : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a}
  have hne0 : ∀ z : R, z ∉ I → (z : K) ≠ 0 := fun z hz h0 =>
    hz (by rw [show z = 0 from Subtype.ext h0]; exact I.zero_mem)
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h1
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.mem_monomialSpanOfSet_of_mem_span (R := R) Q e (F : Set (Fin r → ℤ)) h1
    rw [show ((1 : R) : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e 0 by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.unitMonomial_zero]] at this
    exact hout 0 Q.zero_mem this F.zero_mem
  · intro x y hxy
    by_contra hcon
    push Not at hcon
    obtain ⟨hx, hy⟩ := hcon
    have key : ∀ z : R, z ∉ I → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsReducedMonomialExpansion R e Q s h ∧
        (z : K) = ∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h q ∧ ∃ q ∈ s, q ∈ F := by
      intro z hz
      obtain ⟨s, h, hE, hzs⟩ := hexp z z.2 (hne0 z hz)
      refine ⟨s, h, hE, hzs, ?_⟩
      by_contra hno; push Not at hno
      exact hz (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.mem_span_of_eq_sum_unitMonomial_not_mem (F := (F : Set (Fin r → ℤ))) hQR s h hE.1 (fun q hq => (hE.2.2 q hq).1) hno hzs)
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
    have hmemE := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.mem_monomialSpanOfSet_of_mem_span (R := R) Q e (F : Set (Fin r → ℤ)) hxy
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

end

section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.toricChartFaceIdealPrime_of_monomialStructure (k : Type u) [CommRing k] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChartMonomialStructure k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ToricChartFaceIdealPrime k :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.toricChartFaceIdealPrime_of_monomialStructure hM

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceIdealPrimeSupplement
