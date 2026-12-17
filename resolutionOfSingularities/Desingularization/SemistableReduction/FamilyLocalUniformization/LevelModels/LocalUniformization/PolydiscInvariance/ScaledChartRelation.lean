import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.RestrictionsAndCenters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

variable {k K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K'] [Algebra k K']

theorem coeff_scaled_apply (w : K') (F : K' → MvPowerSeries Unit K') (f : K') (d : Unit →₀ ℕ) :
    coeff d (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.rescaleBy (fun _ => w) F f) = w ^ d () * coeff (Finsupp.single () (d ())) (F f) := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.rescaleBy
  rw [coeff_rescale]
  conv_lhs => rw [Finsupp.unique_single d]
  rw [Finsupp.prod_single_index (by simp)]

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K'} {L' : IntermediateField k Ω} {P' : K' →ₐ[k] Ω} {C0 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η'} {C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L'}

theorem apply_mem_ring_iff (hRel : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageChart P' C0 C') (f : K') : P' f ∈ C'.R ↔ f ∈ C0.R := by
  have h := hRel.1
  constructor
  · intro hf
    have hm : P' f ∈ (C'.R : Set Ω) := hf
    rw [h] at hm
    obtain ⟨g, hg, he⟩ := hm
    rwa [← (RingHom.injective P'.toRingHom) he]
  · intro hf
    have hm : P' f ∈ (C'.R : Set Ω) := by rw [h]; exact ⟨f, hf, rfl⟩
    exact hm

theorem exists_target_coord_eq_image (hRel : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageChart P' C0 C') (i : Fin C0.r) :
    ∃ i' : Fin C'.r, C'.x i' = P' (C0.x i) := by
  obtain ⟨hr, -, -, hx, -, -⟩ := hRel.2
  refine ⟨Fin.cast hr.symm i, ?_⟩
  rw [hx]; simp

theorem exists_source_coord_of_target_coord (hRel : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageChart P' C0 C') (i' : Fin C'.r) :
    ∃ i : Fin C0.r, C'.x i' = P' (C0.x i) := by
  obtain ⟨hr, -, -, hx, -, -⟩ := hRel.2
  exact ⟨_, hx i'⟩

theorem preservesFamily_scaled_and_visible_of_chartRel (hRel : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageChart P' C0 C') (hP' : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η' P') (hL' : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P' L')
    (τ' : L' →ₐ[k] PowerSeries L') (α' : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K' Unit) (hmove : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsDeformationMap α')
    (hco : ∀ (f : K') (z : L'), (z : Ω) = P' f → ∀ n : ℕ,
      ((PowerSeries.coeff n (τ' z) : L') : Ω) = P' (coeff (Finsupp.single () n) (α' f)))
    (w : K') (u0 : Ω) (hw : P' w = u0)
    (hkeep : ∀ f : L', (f : Ω) ∈ C'.R → ∀ e, u0 ^ e * (PowerSeries.coeff e (τ' f) : L') ∈ C'.R)
    (hscale : ∀ i (f : L'), (f : Ω) = C'.x i → ∀ e, u0 ^ e * (PowerSeries.coeff e (τ' f) : L') / C'.x i ∈ C'.R) :
    C0.PreservesCoordinates (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.rescaleBy (fun _ => w) α') ∧
      ((∃ (f : L') (e : ℕ), 0 < e ∧
        (((f : Ω) ∈ C'.R ∧ ‖u0 ^ e * (PowerSeries.coeff e (τ' f) : L')‖ = 1) ∨
         ∃ i, (f : Ω) = C'.x i ∧ ‖u0 ^ e * (PowerSeries.coeff e (τ' f) : L') / C'.x i‖ = 1)) →
        Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.MovesVisibly C0.R (Set.range C0.x) (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.rescaleBy (fun _ => w) α')) := by
  have himg : ∀ (f : K') (z : L'), (z : Ω) = P' f → ∀ d,
      P' (coeff d (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.rescaleBy (fun _ => w) α' f)) = u0 ^ d () * ((PowerSeries.coeff (d ()) (τ' z) : L') : Ω) := by
    intro f z hz d
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.coeff_scaled_apply, map_mul, map_pow, hw, hco f z hz]
  have hz : ∀ f : K', ∃ z : L', (z : Ω) = P' f := fun f => ⟨⟨P' f, (hL' _).2 ⟨f, rfl⟩⟩, rfl⟩
  have hkeeps : ∀ f ∈ C0.R, ∀ d, coeff d (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.rescaleBy (fun _ => w) α' f) ∈ C0.R := by
    intro f hf d
    obtain ⟨z, hz⟩ := hz f
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.apply_mem_ring_iff hRel, himg f z hz]
    exact hkeep z (by rw [hz]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.apply_mem_ring_iff hRel f).2 hf) _
  have hsc : ∀ i d, coeff d (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.rescaleBy (fun _ => w) α' (C0.x i)) / C0.x i ∈ C0.R := by
    intro i d
    obtain ⟨i', hi'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.exists_target_coord_eq_image hRel i
    obtain ⟨z, hz⟩ := hz (C0.x i)
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.apply_mem_ring_iff hRel, map_div₀, himg _ z hz, ← hi']
    exact hscale i' z (by rw [hz, hi']) _
  have hs0 : C0.s = 0 := by
    obtain ⟨hr, hc, hs, -⟩ := hRel.2
    have h1 := C'.dim_eq
    have h2 : Algebra.trdeg k L' = Algebra.trdeg k K' := by
      have hL : L' = P'.fieldRange := by ext z; rw [hL' z]; rfl
      subst hL; exact (AlgEquiv.ofInjectiveField P').trdeg_eq.symm
    rw [h2, C0.dim, hr, hc, hs] at h1
    have h3 : C0.r + C0.c + C0.d = C0.r + C0.c + C0.d + C0.s := by exact_mod_cast h1
    omega
  refine ⟨⟨fun f hf d => hkeeps f hf d, fun i => ?_, fun j => Fin.elim0 (Fin.cast hs0 j)⟩, ?_⟩
  · refine ⟨C (C0.x i)⁻¹ * Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.rescaleBy (fun _ => w) α' (C0.x i), fun d => ?_, ?_, ?_⟩
    · rw [coeff_C_mul, mul_comm, ← div_eq_mul_inv]; exact hsc i d
    · rw [map_mul, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.coeff_scaled_apply]
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, one_mul, Finsupp.single_zero]
      rw [coeff_zero_eq_constantCoeff_apply, hmove]
      exact inv_mul_cancel₀ (C0.x_ne i)
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (C0.x_ne i), map_one, one_mul]
  · rintro ⟨f, e, he, h | ⟨i', hfx, hn⟩⟩
    · obtain ⟨f0, hf0⟩ := (hL' f).1 f.2
      refine ⟨Finsupp.single () e, Finsupp.single_ne_zero.2 he.ne', Or.inl ⟨f0, ?_, ?_⟩⟩
      · rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.apply_mem_ring_iff hRel, hf0]; exact h.1
      · refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.isUnit_of_hasCenter_of_toFun_eq_one C0.cen (hkeeps f0 ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.apply_mem_ring_iff hRel f0).1 (hf0 ▸ h.1)) _) ?_
        rw [← hP'.2.1, himg f0 f hf0.symm]
        simpa using h.2
    · obtain ⟨i, hi⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.exists_source_coord_of_target_coord hRel i'
      refine ⟨Finsupp.single () e, Finsupp.single_ne_zero.2 he.ne', Or.inr ⟨C0.x i, ⟨i, rfl⟩, ?_⟩⟩
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries.isUnit_of_hasCenter_of_toFun_eq_one C0.cen (hsc i _) ?_
      rw [← hP'.2.1, map_div₀, himg _ f (hfx.trans hi), ← hi]
      simpa using hn

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.AdmissibleSeries
