import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.PrimitiveEndomorphism
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ReductionSetting
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift

theorem exists_separable_primitiveElement {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    PrimitiveSeries k p := by
  intro K P _ _ _ _ _ v η n t s j hj hη hfr hsj Y W Z
  have : CompleteSpace Z.E.Q := completeSpace_of_sphericallyComplete Z.E.big.sph
  have hKK : ∀ a : Y.T.K', (a : P) ∈ Y.T.KK := fun a => Y.T.le₂ a.2
  have hN₀ : ∀ x : P, x ∈ Y.T.KK → Z.E.i x ∈ Z.N₀ := fun x hx => by
    rw [Z.N₀_eq]; exact ⟨x, hx, rfl⟩
  set ι : Y.T.K' →+* Z.E.Q := (Z.E.i : P →+* Z.E.Q).comp Y.T.K'.subtype with hιdef
  have hιB : ∀ a, ι a ∈ Z.N₀ := fun a => hN₀ _ (hKK a)
  have hmemψ : ∀ (a : Y.T.K') (m : ℕ),
      (-1) ^ m * Z.E.i (PowerSeries.coeff m (W.ψ a) : Y.T.K') ∈ Z.N₀ :=
    fun a m => Z.N₀.mul_mem (Z.N₀.pow_mem (Z.N₀.neg_mem Z.N₀.one_mem) m) (hN₀ _ (hKK _))
  let Λs : Y.T.K' → MvPowerSeries Unit Z.N₀ := fun a I =>
    ⟨(-1) ^ (I ()) * Z.E.i (PowerSeries.coeff (I ()) (W.ψ a) : Y.T.K'), hmemψ a (I ())⟩
  have hΛc : ∀ a I, ((MvPowerSeries.coeff I (Λs a) : Z.N₀) : Z.E.Q) =
      (-1) ^ (I ()) * Z.E.i (PowerSeries.coeff (I ()) (W.ψ a) : Y.T.K') := fun a I => rfl
  have hΛn : ∀ a I, ‖((MvPowerSeries.coeff I (Λs a) : Z.N₀) : Z.E.Q)‖ ≤ ‖ι a‖ := by
    intro a I
    rw [hΛc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
    exact (W.le a (I ())).trans (Z.E.iso (a : P)).symm.le
  have hΛb : ∀ a, IsBounded (Λs a) := fun a => ⟨‖ι a‖, fun I => hΛn a I⟩
  set Λ : Y.T.K' → {f : MvPowerSeries Unit Z.N₀ // IsBounded f} := fun a => ⟨Λs a, hΛb a⟩
  have hB : PrimitiveElementData ι (Z.N₀ : Set Z.E.Q) := by
    have h := isPrimitive_map Y.T.K'.subtype (Z.E.i : P →+* Z.E.Q) Z.E.iso _ (endomorphism_isPrimitiveElement Y)
    have he : (Z.E.i : P →+* Z.E.Q) '' (Y.T.KK : Set P) = (Z.N₀ : Set Z.E.Q) := by
      rw [Z.N₀_eq]; rfl
    rwa [he] at h
  have hPrim : PrimitiveElementData Z.κ (Z.N : Set Z.E.Q) := by
    refine isPrimitive_powerSeries_sub (σ := Unit) Z.N₀ (Z.N : Set Z.E.Q) Z.Z.ζ Z.Z.add Z.Z.mul Z.Z.iso
      Z.Z.cst (fun x hx => Z.Z.dense x hx 1 one_pos) ι Z.κ (fun a => ?_) hιB Λ (fun a => ?_)
      (fun a => ?_) (fun a I => hΛn a I) (fun r hr0 hr1 => ?_) ?_ hB
    · rw [Z.κ_iso]; exact (Z.E.iso (a : P)).symm
    · refine (Z.κ_eq a (Λ a) fun m => ?_).symm
      show ((MvPowerSeries.coeff (Finsupp.single () m) (Λs a) : Z.N₀) : Z.E.Q) = _
      rw [hΛc, Finsupp.single_eq_same]
    · show ((MvPowerSeries.coeff 0 (Λs a) : Z.N₀) : Z.E.Q) = ι a
      rw [hΛc]
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, one_mul, W.const]
      rfl
    · obtain ⟨x, hxP, hx⟩ := Y.T.P₀_onto r hr0.le
      exact ⟨Z.E.i x, hN₀ _ (Y.T.le₂ (Y.T.le₁ hxP)), by rw [Z.E.iso, hx]⟩
    · refine exists_transcendental Z.N₀ (Z.N : Set Z.E.Q) (fun c hc => ?_) Z.small
      have := Z.Z.cst ⟨c, hc⟩ ⟨MvPowerSeries.C ⟨c, hc⟩, hasBoundedCoeffs_C _⟩ rfl
      have hm := Z.Z.mem ⟨MvPowerSeries.C ⟨c, hc⟩, hasBoundedCoeffs_C _⟩
      rw [this] at hm; exact hm
  exact isPrimitiveElement_of_isPrimitive Z.κ (Z.N : Set Z.E.Q) hPrim

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
