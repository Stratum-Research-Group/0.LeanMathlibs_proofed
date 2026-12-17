import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.MonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ProductChartCoordValuesOfGraded
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.boundaryCoordinatesMatchAtPoint_of_coordIsUnitOrPrime {p : ℕ} [Fact p.Prime] (Λ : Type u) [CommRing Λ] (hCP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.CoordIsUnitOrPrime Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryCoordinatesMatchAtPoint (p := p) Λ := by
  intro K₁ _ _ _ jj r N F₁ A₁ E α B x hA₁ hX₁ hDD zc₁ R₁ c hR₁ hc
  classical
  have hloc := hDD.2.2.2.1 c
  have hzR : zc₁.A ≤ R₁ := le_of_mem_spec hR₁
  have hBR : B c ≤ R₁ := le_of_mem_spec hc
  have hR₁A : R₁ ∈ spec A₁ := by
    have h := zc₁.sub hR₁
    rwa [hX₁] at h
  have hAR : A₁ ≤ R₁ := le_of_mem_spec hR₁A
  have hx : ∀ l, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l ∈ R₁ := fun l => hzR (zc₁.xA l).2
  have hxc : ∀ i, x c i ∈ R₁ := fun i => hBR (hloc.2.2.2.1 i).1
  have hxc0 : ∀ i, x c i ≠ 0 := fun i => (hloc.2.2.2.1 i).2.1
  set I := Finset.univ.filter (fun i => R₁ ≤ E i) with hI
  have hIP : ∀ i ∈ I, IsPrimeElementIn R₁ (x c i) ∧ ¬ IsUnitIn R₁ (x c i) := fun i hi => by
    have hRE : R₁ ≤ E i := (Finset.mem_filter.1 hi).2
    exact isPrimeElementIn_of_spanIn_eq_nonUnitsIn hRE (hxc i) (hxc0 i) ((hloc.2.2.2.2.2 R₁ hc i).1 hRE)
  have hIU : ∀ i ∉ I, IsUnitIn R₁ (x c i) := fun i hi =>
    (hloc.2.2.2.2.2 R₁ hc i).2 (fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  have hsame : ∀ i ∈ I, ∀ i' ∈ I, (∃ v, IsUnitIn R₁ v ∧ x c i = v * x c i') → i = i' := by
    rintro i hi i' hi' ⟨v, hv, he⟩
    have hRE : R₁ ≤ E i := (Finset.mem_filter.1 hi).2
    have hRE' : R₁ ≤ E i' := (Finset.mem_filter.1 hi').2
    have hs : spanIn R₁ {x c i} = spanIn R₁ {x c i'} := by
      rw [he]
      exact ExistsTorsorWithMonomialBoundaryNoetherian.spanIn_unit_mul hv.1 hv.2.2 hv.2.1
    rw [(hloc.2.2.2.2.2 R₁ hc i).1 hRE, (hloc.2.2.2.2.2 R₁ hc i').1 hRE'] at hs
    apply hDD.2.1
    refine eq_of_mem_nonUnitsIn_iff (hDD.1 i) (hDD.1 i') fun a ha => ?_
    have := Set.ext_iff.1 hs a
    simp only [Set.mem_setOf_eq] at this
    exact ⟨fun h => (this.1 ⟨hAR ha, h⟩).2, fun h => (this.2 ⟨hAR ha, h⟩).2⟩
  have hprime : ∀ l ∈ zc₁.C.xs, IsUnitIn R₁ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l) ∨ IsPrimeElementIn R₁ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l) :=
    fun l hl =>
      hCP K₁ p (pullback F₁.X F₁.π) F₁.X zc₁ R₁ hR₁ l (by have := zc₁.C.α_pos l hl; omega)
  obtain ⟨q, hq, hRq⟩ := hR₁
  have hna : ∀ l ∈ zc₁.C.xs, ∀ l' ∈ zc₁.C.xs, l ≠ l' → ¬ IsUnitIn R₁ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l) →
      ¬ IsUnitIn R₁ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l') →
      ¬ ∃ w ∈ R₁, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l = w * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l' := by
    rintro l hl l' hl' hne hu hu' ⟨w, hw, he⟩
    have hq1 : ∀ m, ¬ IsUnitIn R₁ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ m) → zc₁.xA m ∈ q := fun m hm => by
      by_contra hm'
      exact hm (hRq ▸ ExistsZariskiChartOnPolynomialExtension.isUnitIn_localizationAt hm')
    exact coordinateValue_ne_mul_coordinateValue zc₁ hq hne (by have := zc₁.C.α_pos l' hl'; omega)
      (hq1 l hu) (hq1 l' hu') (hRq ▸ hw) he
  have hm : ((∏ i, zc₁.xA i ^ zc₁.C.α i : zc₁.A) : K₁) =
      ∏ l, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l ^ zc₁.C.α l := by
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue]
    push_cast
    rfl
  have hR₁' : R₁ ∈ spec zc₁.A := ⟨q, hq, hRq⟩
  have hspan : spanIn R₁ {∏ l, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l ^ zc₁.C.α l} =
      spanIn R₁ {∏ i, x c i ^ α i} := by
    rw [← hm, ← zc₁.pi R₁ hR₁', hloc.2.2.2.2.1 R₁ hc]
  obtain ⟨w₀, hw₀, hw⟩ :=
    exists_isUnitIn_eq_mul_of_spanIn_eq (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hxc0 i)) hspan
  obtain ⟨J, μ, hJ, hxU, hαm, hu⟩ := exists_equiv_of_prod_pow_eq_unit_mul_prod_pow (R := R₁) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁) zc₁.C.α zc₁.C.xs
    zc₁.C.α_zero (fun l hl => by have := zc₁.C.α_pos l hl; omega) (x c) α hx hxc I hIP hIU
    hsame hprime hna hDD.2.2.1 w₀ hw₀ hw
  exact ⟨I, J, μ, hJ, hxU, hαm, hu, hIU⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.torsorProductFormOverChart_of_coordIsUnitOrPrime {p : ℕ} [Fact p.Prime] (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ)
    (hCP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.CoordIsUnitOrPrime Λ) (hG : GradedZariskiChartOverMixedLaurentExtension (p := p) Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductFormOverChart Λ hB :=
  torsorProductFormOverChart_of_boundaryCoordinatesMatchLocally Λ hB (boundaryCoordinatesMatchLocally_of_matchAtPoint Λ (boundaryCoordinatesMatchAtPoint_of_coordIsUnitOrPrime Λ hCP)) (existsProductZariskiChartWithCoordValues_of_graded Λ hG)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
