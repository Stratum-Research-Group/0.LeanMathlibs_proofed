import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.LiftToField
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.AwayLiftKernel
section

open IsLocalRing

universe u

variable {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb] {S' : Type u} [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift_ker (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (h : S') (hh0 : ((σ' h : A') : Kb) ≠ 0)
    (q : S') (hker : RingHom.ker σ' = Ideal.span {q}) :
    RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A' σ' h hh0) = Ideal.span {algebraMap S' (Localization.Away h) q} := by
  have hmap : Ideal.span {algebraMap S' (Localization.Away h) q} = (Ideal.span {q}).map (algebraMap S' _) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [hmap]
  apply le_antisymm
  · intro x hx
    obtain ⟨s, e, hs, hl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.exists_liftToField_mul_pow_eq A' σ' h hh0 x
    rw [RingHom.mem_ker] at hx
    have hx' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField A' σ' h hh0 x = 0 := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift_coe hB, hx]; rfl
    rw [hx', zero_mul] at hl
    have hsk : s ∈ RingHom.ker σ' := by rw [RingHom.mem_ker]; exact Subtype.ext hl.symm
    rw [hker] at hsk
    exact (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers h) _).2 ⟨(⟨s, hsk⟩, ⟨h ^ e, e, rfl⟩), hs⟩
  · refine Ideal.map_le_iff_le_comap.2 fun s hs => ?_
    rw [Ideal.mem_comap, RingHom.mem_ker]
    rw [← hker, RingHom.mem_ker] at hs
    apply Subtype.ext
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField_algebraMap, hs]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.mul_mem_nonUnitsIn {R : Subalgebra kb Kb} {x y : Kb} (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R) (hy : y ∈ R) : x * y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R := by
  refine ⟨mul_mem hx.1 hy, fun hu => hx.2 ⟨hx.1, fun h0 => hu.2.1 (by rw [h0, zero_mul]), ?_⟩⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by
    have hy0 : y ≠ 0 := fun h0 => hu.2.1 (by rw [h0, mul_zero])
    field_simp
  rw [this]; exact mul_mem hy hu.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.away_le_of_isUnitIn (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) {A' Rb : Subalgebra kb Kb} {f : Kb} (hf : f ∈ A') (h0 : f ≠ 0) (hAR : A' ≤ Rb)
    (hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A' f ≤ Rb := by
  intro x hx
  obtain ⟨e, he⟩ := (hB.mem_away hf h0).1 hx
  have : x = (f⁻¹) ^ e * (f ^ e * x) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
  rw [this]; exact mul_mem (pow_mem hu.2.2 e) (hAR he)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.mem_nonUnitsIn_iff_awayLift (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (Rb A' : Subalgebra kb Kb) (σ' : S' →+* A') (hσ : Function.Surjective σ') (h : S')
    (hh0 : ((σ' h : A') : Kb) ≠ 0) (z : Ideal S') (hAR : A' ≤ Rb) (hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb ((σ' h : A') : Kb))
    (hN : ∀ a : A', (a : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb ↔ ∃ s ∈ z, σ' s = a) :
    ∀ a : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A' ((σ' h : A') : Kb), (a : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb ↔
      ∃ s ∈ z.map (algebraMap S' (Localization.Away h)), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A' σ' h hh0 s = a := by
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.away_le_of_isUnitIn hB (σ' h).2 hh0 hAR hu
  intro a
  constructor
  · intro ha
    obtain ⟨x, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift_surjective hB A' σ' hσ h hh0 a
    obtain ⟨s, e, -, hl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.exists_liftToField_mul_pow_eq A' σ' h hh0 x
    have h1 : ((σ' s : A') : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb := by
      rw [← hl]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.mul_mem_nonUnitsIn ha (pow_mem (hAR (σ' h).2) e)
    obtain ⟨s₀, hs₀, he⟩ := (hN (σ' s)).1 h1
    refine ⟨algebraMap S' _ s₀ * IsLocalization.Away.invSelf h ^ e,
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hs₀), Subtype.ext ?_⟩
    have hi : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField A' σ' h hh0 (IsLocalization.Away.invSelf h) = ((σ' h : A') : Kb)⁻¹ := by
      have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField A' σ' h hh0) (IsLocalization.Away.mul_invSelf (S := Localization.Away h) h)
      rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField_algebraMap, map_one] at this
      exact eq_inv_of_mul_eq_one_right this
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift_coe, map_mul, map_pow, hi, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField_algebraMap, he, ← hl, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hh0, one_pow, mul_one]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨⟨⟨s₀, hs₀⟩, ⟨_, e, rfl⟩⟩, hse⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers h) _).1 hs
    have hl := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField A' σ' h hh0) hse
    simp only [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.liftToField_algebraMap, map_pow] at hl
    have h1 := (hN (σ' s₀)).2 ⟨s₀, hs₀, rfl⟩
    refine ⟨hle (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.awayLift hB A' σ' h hh0 s).2, fun hU => h1.2 ?_⟩
    rw [← hl]
    push_cast at hU ⊢
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul hU (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.isUnitIn_pow hu e)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.AwayLiftKernel
