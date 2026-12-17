import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ScaledCoeffMembershipAdjoin
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ScaledCoeffsInChartIffBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : MonomialChart (normValuation Ω) L) (z : C.R)

theorem normValuation_algebraMap_eq_one_of_largeField (hB : LargeField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
  rw [normValuation_apply]
  exact NNReal.coe_injective (by rw [coe_nnnorm, hB.triv c hc, NNReal.coe_one])

theorem exists_isToricRefinement_scaledCoeffsInChart [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hB : LargeField k Ω) (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (hz0 : (z : Ω) ≠ 0) (hz1 : ‖(z : Ω)‖ < 1) (hzM : C.IsMonomial (z : Ω))
    (A₀ : Subalgebra k Ω) (hA₀ : (A₀ : Set Ω) ⊆ A.Sg) (hDen : C.HasMonomialDenominatorsOver A₀)
    (hball : ∀ π, InUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', InUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π') :
    ∃ C', IsToricRefinement C C' ∧ ScaledCoeffsInChart A C' (z : Ω) := by
  classical
  have hToricRefinementMonomial := NormValuationDescent.existsToricRefinementMonomial_normValuation (k := k) (Ω := Ω) (normValuation_algebraMap_eq_one_of_largeField hB)
  obtain ⟨B, hBa, hR⟩ := C.exists_isAffineModel_localRing_eq
  obtain ⟨s, hs⟩ := hBa.1
  have hBR : B ≤ C.R := by rw [hR]; exact le_localizationAtCenterSubalgebra (w := normValuation Ω) B
  have hsR : ∀ b ∈ (s : Set Ω), b ∈ C.R := fun b hb => hBR (hs ▸ Algebra.subset_adjoin hb)
  have den : ∀ y : Ω, y ∈ C.R → ∃ d : L, C.IsMonomial (d : Ω) ∧ (d : Ω) ∈ C.R ∧ (d : Ω) ∈ A.Sg ∧ y * d ∈ A₀ := by
    intro y hy
    obtain ⟨d, hdA, hdM, hyd⟩ := hDen.2 y hy
    exact ⟨⟨d, mem_of_mem_localRing C (hDen.1 hdA)⟩, hdM, hDen.1 hdA, hA₀ hdA, hyd⟩
  choose dg hdgM hdgR hdgSg hdgn using fun b : (s : Set Ω) => den b (hsR b b.2)
  choose dx hdxM hdxR hdxSg hdxn using fun i : Fin C.r => den (C.x i) (C.x_mem i).1
  let xL : Fin C.r → L := fun i => ⟨C.x i, mem_of_mem_localRing C (C.x_mem i).1⟩
  let D : (s : Set Ω) ⊕ Fin C.r → BoundedDenominatorData A C := fun j => match j with
    | Sum.inl b =>
      { f := ⟨b, mem_of_mem_localRing C (hsR b b.2)⟩, hf := hsR b b.2, μ := 1, hμ := MonomialChart.isMonomial_one C,
        hbd := fun π' hπ' => by rw [Subalgebra.coe_one, norm_one]; exact norm_apply_le_one_of_inUnitBall C hπ' _,
        d := dg b, hdM := hdgM b, hdR := hdgR b, hdSg := hdgSg b,
        hnSg := by rw [IntermediateField.coe_mul]; exact hA₀ (hdgn b) }
    | Sum.inr i =>
      { f := xL i, hf := (C.x_mem i).1, μ := ⟨C.x i, (C.x_mem i).1⟩, hμ := MonomialChart.isMonomial_monomialCoordinates C i,
        hbd := fun π' hπ' => (norm_sub_lt_and_norm_eq_of_inUnitBall C hπ' i ⟨C.x i, (C.x_mem i).1⟩ rfl).2.le,
        d := dx i, hdM := hdxM i, hdR := hdxR i, hdSg := hdxSg i,
        hnSg := by rw [IntermediateField.coe_mul]; exact hA₀ (hdxn i) }
  obtain ⟨C', hT, hG⟩ := exists_isToricRefinement_scaledCoeff_div_monomialBound_mem A C z hB hToricRefinementMonomial Z hSg hz0 hz1 hzM hball D
  have hle := localRing_le_of_isToricRefinement C hT
  have hxG : ∀ i, NormalizedCoeffsMem A (z : Ω) C' (xL i) := fun i => ⟨C.valIndep.1 i, fun e => hG (Sum.inr i) e⟩
  have hx'G : ∀ j (f : L), (f : Ω) = C'.x j → NormalizedCoeffsMem A (z : Ω) C' f := by
    intro j f hf
    obtain ⟨a, ha⟩ := hT.2.1 j
    have hfL : f = ∏ i, xL i ^ a i := by
      apply Subtype.ext
      rw [hf, ha]
      show _ = L.val (∏ i, xL i ^ a i)
      rw [map_prod]
      simp only [map_zpow₀]
      rfl
    rw [hfL]
    exact NormalizedCoeffsMem.prod A (z : Ω) C' _ (fun i _ => (hxG i).zpow A (z : Ω) C' (a i))
  have hgen : ∀ y ∈ (s : Set Ω) ∪ Set.range C'.x, ScaledCoeffsMem A (z : Ω) C'.R y ∧ y ∈ L := by
    rintro y (hy | ⟨j, rfl⟩)
    · refine ⟨fun hyL e => ?_, mem_of_mem_localRing C (hsR y hy)⟩
      have := hG (Sum.inl ⟨y, hy⟩) e
      simp only [D, Subalgebra.coe_one, div_one] at this
      exact this
    · have hxR : C'.x j ∈ C'.R := (C'.x_mem j).1
      refine ⟨fun hyL e => ?_, mem_of_mem_localRing C' hxR⟩
      have h1 := (hx'G j ⟨C'.x j, hyL⟩ rfl).2 e
      unfold normalizedCoeff at h1
      have hx0 : C'.x j ≠ 0 := C'.valIndep.1 j
      have : (z : Ω) ^ e * A.coeff e ⟨C'.x j, hyL⟩ =
          (z : Ω) ^ e * A.coeff e ⟨C'.x j, hyL⟩ / C'.x j * C'.x j := by field_simp
      rw [this]; exact Subalgebra.mul_mem _ h1 hxR
  have hR' : C'.R = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((s : Set Ω) ∪ Set.range C'.x)) := by
    rw [hT.2.2.2.2, hR, localizationAtCenterSubalgebra_sup_left, Algebra.adjoin_union, hs]
  have hadj := scaledCoeffsMem_adjoin A (z : Ω) C'.R _ hgen
  have hadjR : Algebra.adjoin k ((s : Set Ω) ∪ Set.range C'.x) ≤ C'.R := by
    rw [hR']; exact le_localizationAtCenterSubalgebra _
  have hall : ∀ y ∈ C'.R, ScaledCoeffsMem A (z : Ω) C'.R y := by
    intro y hy
    rw [hR'] at hy
    exact scaledCoeffsMem_of_mem_centerSubalgebra A (z : Ω) C' _ hadj hadjR y hy
  refine ⟨C', hT, fun f hf e => ?_, fun j f hf e => by
    have := (hx'G j f hf).2 e; unfold normalizedCoeff at this; rwa [hf] at this⟩
  exact hall f hf f.2 e

end ScaledCoeffsInChartIffBall
end Desingularization.SemistableReduction.FormalFlows
