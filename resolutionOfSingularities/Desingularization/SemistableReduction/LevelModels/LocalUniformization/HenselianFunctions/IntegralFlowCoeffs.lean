import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ScaledCoeffsAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

theorem exists_isToricRefinement_flowCoeffsIntegral [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (hMonomialOfConstantNormOnBall : MonomialOfConstantNormOnBall k Ω (normValuation Ω)) (Z : Set Ω)
    (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (hz0 : (z : Ω) ≠ 0) (hz1 : ‖(z : Ω)‖ < 1) (hzF : C.IsGroundMaximalIdealMultiple (z : Ω)) (hzM : C.IsMonomial (z : Ω))
    (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hA₀ : (A₀ : Set Ω) ⊆ A.Sg) (hDen : C.HasMonomialDenominatorsOver A₀)
    (hball : ∀ π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π') :
    ∃ C', IsToricRefinement C C' ∧ FlowCoeffsIntegral A C' (z : Ω) := by
  classical
  obtain ⟨B, hBa, hR⟩ := C.exists_isAffineModel_eq_centerSubalgebra
  obtain ⟨s, hs⟩ := hBa.1
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra (w := normValuation Ω) B
  have hsR : ∀ b ∈ (s : Set Ω), b ∈ C.R := fun b hb => hBR (hs ▸ Algebra.subset_adjoin hb)
  have den : ∀ y : Ω, y ∈ C.R → ∃ d : L, C.IsMonomial (d : Ω) ∧ (d : Ω) ∈ C.R ∧ (d : Ω) ∈ A.Sg ∧ y * d ∈ A₀ := by
    intro y hy
    obtain ⟨d, hdA, hdM, hyd⟩ := hDen.2 y hy
    exact ⟨⟨d, mem_of_mem_ring C (hDen.1 hdA)⟩, hdM, hDen.1 hdA, hA₀ hdA, hyd⟩
  choose dg hdgM hdgR hdgSg hdgn using fun b : (s : Set Ω) => den b (hsR b b.2)
  choose dx hdxM hdxR hdxSg hdxn using fun i : Fin C.r => den (C.x i) (C.x_mem i).1
  let xL : Fin C.r → L := fun i => ⟨C.x i, mem_of_mem_ring C (C.x_mem i).1⟩
  let D : (s : Set Ω) ⊕ Fin C.r → DenominatorData A C := fun j => match j with
    | Sum.inl b =>
      { f := ⟨b, mem_of_mem_ring C (hsR b b.2)⟩, hf := hsR b b.2, μ := 1, hμ := ValuationChart.isMonomial_one C,
        hbd := fun π' hπ' => by rw [Subalgebra.coe_one, norm_one]; exact norm_le_one_of_isInUnitBall C hπ' _,
        d := dg b, hdM := hdgM b, hdR := hdgR b, hdSg := hdgSg b,
        hnSg := by rw [IntermediateField.coe_mul]; exact hA₀ (hdgn b) }
    | Sum.inr i =>
      { f := xL i, hf := (C.x_mem i).1, μ := ⟨C.x i, (C.x_mem i).1⟩, hμ := ValuationChart.isMonomial_boundaryCoord C i,
        hbd := fun π' hπ' => (norm_sub_lt_and_norm_apply_eq_boundaryCoord C hπ' i ⟨C.x i, (C.x_mem i).1⟩ rfl).2.le,
        d := dx i, hdM := hdxM i, hdR := hdxR i, hdSg := hdxSg i,
        hnSg := by rw [IntermediateField.coe_mul]; exact hA₀ (hdxn i) }
  obtain ⟨C', hT, hG⟩ := exists_isToricRefinement_denominatorData_mem A C z hB hMonomialOfConstantNormOnBall Z hSg hz0 hz1 hzF hzM hball D
  have hle := ring_le_of_isToricRefinement C hT
  have hxG : ∀ i, NormalizedCoeffsMemRing A (z : Ω) C' (xL i) := fun i => ⟨C.valIndep.1 i, fun e => hG (Sum.inr i) e⟩
  have hx'G : ∀ j (f : L), (f : Ω) = C'.x j → NormalizedCoeffsMemRing A (z : Ω) C' f := by
    intro j f hf
    obtain ⟨γ, a, hγ, ha⟩ := hT.2.1 j
    have hfL : f = algebraMap k L γ * ∏ i, xL i ^ a i := by
      apply Subtype.ext
      rw [hf, ha]
      show algebraMap k Ω γ * laurentMonomial C.x a = L.val (algebraMap k L γ * ∏ i, xL i ^ a i)
      rw [map_mul, AlgHom.commutes, map_prod]
      simp only [map_zpow₀]
      rfl
    rw [hfL]
    exact (normalizedCoeffsMemRing_algebraMap A C' (z : Ω) γ hγ).mul A (z : Ω) C'
      (NormalizedCoeffsMemRing.prod A (z : Ω) C' _ (fun i _ => (hxG i).zpow A (z : Ω) C' (a i)))
  have hx0G : NormalizedCoeffsMemRing A (z : Ω) C' ⟨C'.x0, mem_of_mem_ring C' C'.x0_mem.1⟩ := by
    let xL' : Fin C'.r → L := fun j => ⟨C'.x j, mem_of_mem_ring C' (C'.x_mem j).1⟩
    have hP : ∏ j, C'.x j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ValuationChart.boundaryCoord_ne_zero C' j
    have hx0 : C'.x0 = algebraMap k Ω C'.π * (∏ j, C'.x j)⁻¹ := by rw [← C'.prod_eq, mul_inv_cancel_right₀ hP]
    have h : (⟨C'.x0, mem_of_mem_ring C' C'.x0_mem.1⟩ : L) = algebraMap k L C'.π * ∏ j, xL' j ^ (-1 : ℤ) := by
      apply Subtype.ext
      show C'.x0 = L.val (algebraMap k L C'.π * ∏ j, xL' j ^ (-1 : ℤ))
      rw [hx0, map_mul, AlgHom.commutes, map_prod]
      simp only [zpow_neg, zpow_one, map_inv₀, Finset.prod_inv_distrib]
      rfl
    rw [h]
    exact (normalizedCoeffsMemRing_algebraMap A C' (z : Ω) C'.π C'.pi_ne).mul A (z : Ω) C'
      (NormalizedCoeffsMemRing.prod A (z : Ω) C' _ (fun j _ => (hx'G j (xL' j) rfl).zpow A (z : Ω) C' (-1)))
  have hgen : ∀ y ∈ (s : Set Ω) ∪ insert C'.x0 (Set.range C'.x), ScaledCoeffsMem A (z : Ω) C'.R y ∧ y ∈ L := by
    rintro y (hy | rfl | ⟨j, rfl⟩)
    · refine ⟨fun hyL e => ?_, mem_of_mem_ring C (hsR y hy)⟩
      have := hG (Sum.inl ⟨y, hy⟩) e
      simp only [D, Subalgebra.coe_one, div_one] at this
      exact this
    · have hxR : C'.x0 ∈ C'.R := C'.x0_mem.1
      refine ⟨fun hyL e => ?_, mem_of_mem_ring C' hxR⟩
      have h1 := hx0G.2 e
      unfold normalizedCoeff at h1
      have hx0 : C'.x0 ≠ 0 := by
        intro h0; have := C'.prod_eq; rw [h0, zero_mul] at this
        exact C'.pi_ne ((map_eq_zero_iff _ (algebraMap k Ω).injective).1 this.symm)
      have : (z : Ω) ^ e * A.coeff e ⟨C'.x0, hyL⟩ =
          (z : Ω) ^ e * A.coeff e ⟨C'.x0, mem_of_mem_ring C' C'.x0_mem.1⟩ / C'.x0 * C'.x0 := by field_simp
      rw [this]; exact Subalgebra.mul_mem _ h1 hxR
    · have hxR : C'.x j ∈ C'.R := (C'.x_mem j).1
      refine ⟨fun hyL e => ?_, mem_of_mem_ring C' hxR⟩
      have h1 := (hx'G j ⟨C'.x j, hyL⟩ rfl).2 e
      unfold normalizedCoeff at h1
      have hx0 : C'.x j ≠ 0 := C'.valIndep.1 j
      have : (z : Ω) ^ e * A.coeff e ⟨C'.x j, hyL⟩ =
          (z : Ω) ^ e * A.coeff e ⟨C'.x j, hyL⟩ / C'.x j * C'.x j := by field_simp
      rw [this]; exact Subalgebra.mul_mem _ h1 hxR
  have hR' : C'.R = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((s : Set Ω) ∪ insert C'.x0 (Set.range C'.x))) := by
    rw [hT.2.2.2.2.1, hR, centerSubalgebra_sup_centerSubalgebra, Algebra.adjoin_union, hs]
  have hadj := scaledCoeffsMem_of_mem_adjoin A (z : Ω) C'.R _ hgen
  have hadjR : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((s : Set Ω) ∪ insert C'.x0 (Set.range C'.x)) ≤ C'.R := by
    rw [hR']; exact le_centerSubalgebra _
  have hall : ∀ y ∈ C'.R, ScaledCoeffsMem A (z : Ω) C'.R y := by
    intro y hy
    rw [hR'] at hy
    exact scaledCoeffsMem_of_mem_centerSubalgebra A (z : Ω) C' _ hadj hadjR y hy
  refine ⟨C', hT, fun f hf e => ?_, fun j f hf e => by
    have := (hx'G j f hf).2 e; unfold normalizedCoeff at this; rwa [hf] at this⟩
  exact hall f hf f.2 e

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
