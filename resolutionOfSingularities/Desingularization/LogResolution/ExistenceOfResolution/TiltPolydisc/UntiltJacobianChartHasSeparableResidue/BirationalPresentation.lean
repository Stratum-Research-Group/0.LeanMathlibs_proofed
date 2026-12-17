import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CongruentLiftsOfDividingFractions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.BirationalPresentation
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.birational_of_presentation {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (R : Subalgebra Λ K) {S' : Type u} [CommRing S']
    (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'))
    (A' : Subalgebra Λ K) (σ' : S' →+* A') (z : Ideal S') (δ : Fin D.n → ℕ) (f₀ : K)
    (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltChartPresentation D T R C' L Lb A' σ' z δ f₀) :
    ∀ s' : S', ∃ (s s₁ : D.S) (v : S') (M : ℕ),
      L.Φ s₁ * v - L.Φ (∏ l, D.C.coord l ^ D.C.α l) ^ M ∈ Ideal.span {C'.equation p} ∧
      L.Φ s₁ * s' - L.Φ s ∈ Ideal.span {C'.equation p} := by
  obtain ⟨-, -, -, -, hsurj, hker, hι, -, -, -, -, -, -, -, hδ, -, hf0, hbir, -⟩ := hP
  obtain ⟨c, hc⟩ : ∃ c : A', c • f₀ = ((σ' (∏ l, C'.coord l ^ δ l) : A') : K) := by
    have hm : ((σ' (∏ l, C'.coord l ^ δ l) : A') : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' {f₀} := by
      rw [hf0]; exact Submodule.mem_span_singleton_self _
    exact Submodule.mem_span_singleton.1 hm
  set N := ∑ l, δ l
  have hle : ∀ l, δ l ≤ N * C'.α l := by
    intro l
    by_cases hl : l ∈ C'.xs
    · have h1 := C'.α_pos l hl
      have h2 : δ l ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      nlinarith
    · rw [hδ l hl]; exact Nat.zero_le _
  set Y : S' := ∏ l, C'.coord l ^ (N * C'.α l - δ l)
  have hX : (∏ l, C'.coord l ^ C'.α l) ^ N = (∏ l, C'.coord l ^ δ l) * Y := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' (hle l), mul_comm]
  set e : A' := c * σ' (Y * L.wπ ^ N)
  have hA : σ' (L.Φ (∏ l, D.C.coord l ^ D.C.α l)) ^ N = σ' (∏ l, C'.coord l ^ δ l) * σ' (Y * L.wπ ^ N) := by
    rw [← map_pow, L.hπ, mul_pow, hX, ← map_mul, mul_assoc]
  have hπN : ((σ' (L.Φ (∏ l, D.C.coord l ^ D.C.α l)) : A') : K) ^ N = f₀ * (e : K) := by
    rw [← SubmonoidClass.coe_pow, hA, MulMemClass.coe_mul, ← hc, Subalgebra.smul_def]
    simp only [e, MulMemClass.coe_mul]
    ring
  intro s'
  obtain ⟨m, u, a, a₁, hu, ha, ha₁, -, -, h1, h2⟩ := hbir s'
  obtain ⟨s₁, hs₁⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨a₁, ha₁⟩)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨a, ha⟩)
  have e₁ : ((σ' (L.Φ s₁) : A') : K) = a₁ := hι s₁ ⟨a₁, ha₁⟩ hs₁.symm
  have e₀ : ((σ' (L.Φ s) : A') : K) = a := hι s ⟨a, ha⟩ hs.symm
  obtain ⟨v, hv⟩ := hsurj (⟨u⁻¹, hu.2.2⟩ * e ^ m)
  refine ⟨s, s₁, v, N * m, ?_, ?_⟩
  · rw [← hker, RingHom.mem_ker]
    apply Subtype.val_injective
    simp only [map_sub, map_mul, map_pow, hv, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      ZeroMemClass.coe_zero]
    rw [e₁, pow_mul, hπN, ← h1]
    have hu0 : u ≠ 0 := hu.2.1
    field_simp
    ring
  · rw [← hker, RingHom.mem_ker]
    apply Subtype.val_injective
    simp only [map_sub, map_mul, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, ZeroMemClass.coe_zero]
    rw [e₁, e₀, ← h1, h2, sub_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.tilt_lifts_agree (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
    [CommRing kb] [Field Kb] [Algebra kb Kb] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (R : Subalgebra Λ K)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra Λ K) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : K) (Del : S') (μ : Fin D.n → ℕ) (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltJacobianChart V D T R C' L Lb A' σ' z δ f₀ Del μ) :
    ∀ (j₁ j₂ : S' →+* WittVector p O) (τ₁ τ₂ : Fin D.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') j₁ τ₁ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') j₂ τ₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)) →
      Ideal.span {j₂ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)} = Ideal.span {j₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)} →
      (∀ s : D.S, j₁ (L.Φ s) - j₂ (L.Φ s) ∈ Ideal.span {j₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)}) →
      ∀ s' : S', j₁ s' - j₂ s' ∈ Ideal.span {j₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)} := by
  obtain ⟨⟨hP, -⟩, hJ, -, -, -, -, hN⟩ := h1
  have hΦ : L.Φ = Lb.Φ := hP.1
  intro j₁ j₂ τ₁ τ₂ hj₁ hj₂ hD hsp hag
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltCongrLiftsOfDividingFractions V D.n D.S S' hAC (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) D.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') C' Lb L Del μ hΦ.symm
    (Or.inl ⟨rfl, rfl⟩) (fun C₁ C₁' L₁ h => hJ C₁ C₁' L₁ h.symm) (fun C₁' h => hN C₁' h.symm)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.birational_of_presentation D T R C' L Lb A' σ' z δ f₀ hP) j₁ j₂ τ₁ τ₂ hj₁ hj₂ hD hsp (fun s => by rw [← hΦ]; exact hag s)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltJacobianChartHasSeparableResidue.BirationalPresentation
