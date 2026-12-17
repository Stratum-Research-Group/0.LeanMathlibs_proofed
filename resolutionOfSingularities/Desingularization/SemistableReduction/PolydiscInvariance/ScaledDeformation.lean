import Desingularization.SemistableReduction.PolydiscInvariance.Deformations
open scoped NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledDeformation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

variable {k K' : Type u} [Field k] [Field K'] [Algebra k K']

theorem coeff_rescale_apply (w : K') (F : K' → MvPowerSeries Unit K') (f : K') (d : Unit →₀ ℕ) :
    coeff d (rescaleSeries (fun _ => w) F f) = w ^ d () * coeff (Finsupp.single () (d ())) (F f) := by
  unfold rescaleSeries
  rw [coeff_rescale]
  conv_lhs => rw [Finsupp.unique_single d]
  rw [Finsupp.prod_single_index (by simp)]

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η' : Desingularization.LogRegularModels.SeminormPoint k K'} {L' : IntermediateField k Ω} {P' : K' →ₐ[k] Ω} {C0 : LogCoordinateSystem η'} {C' : MonomialChart (normValuation Ω) L'}

theorem map_mem_localRing_iff (hRel : IsImageChart P' C0 C') (f : K') : P' f ∈ C'.R ↔ f ∈ C0.R := by
  have h := hRel.1
  constructor
  · intro hf
    have : P' f ∈ (C'.R : Set Ω) := hf
    rw [h] at this
    obtain ⟨g, hg, he⟩ := this
    rwa [← (RingHom.injective P'.toRingHom) he]
  · intro hf
    have : P' f ∈ (C'.R : Set Ω) := by rw [h]; exact ⟨f, hf, rfl⟩
    exact this

theorem map_monomialCoordinates_mem_range (hRel : IsImageChart P' C0 C') (i : Fin C0.r) :
    ∃ i' : Fin C'.r, C'.x i' = P' (C0.x i) := by
  obtain ⟨hr, -, -, hx, -, -⟩ := hRel.2
  refine ⟨Fin.cast hr.symm i, ?_⟩
  rw [hx]; simp

theorem monomialCoordinates_mem_range_map (hRel : IsImageChart P' C0 C') (i' : Fin C'.r) :
    ∃ i : Fin C0.r, C'.x i' = P' (C0.x i) := by
  obtain ⟨hr, -, -, hx, -, -⟩ := hRel.2
  exact ⟨_, hx i'⟩

theorem scaledDeformation_properties_of_chartRel (hRel : IsImageChart P' C0 C') (hP' : IsIsometricEmbedding η' P') (hL' : IsImageField P' L')
    (τ' : L' →ₐ[k] PowerSeries L') (α' : SeriesAlgHom k K' Unit) (hmove : IsDeformation α')
    (hco : ∀ (f : K') (z : L'), (z : Ω) = P' f → ∀ n : ℕ,
      ((PowerSeries.coeff n (τ' z) : L') : Ω) = P' (coeff (Finsupp.single () n) (α' f)))
    (w : K') (u0 : Ω) (hw : P' w = u0)
    (hkeep : ∀ f : L', (f : Ω) ∈ C'.R → ∀ e, u0 ^ e * (PowerSeries.coeff e (τ' f) : L') ∈ C'.R)
    (hscale : ∀ i (f : L'), (f : Ω) = C'.x i → ∀ e, u0 ^ e * (PowerSeries.coeff e (τ' f) : L') / C'.x i ∈ C'.R) :
    C0.PreservesChart (rescaleSeries (fun _ => w) α') ∧
      ((∃ (f : L') (e : ℕ), 0 < e ∧
        (((f : Ω) ∈ C'.R ∧ ‖u0 ^ e * (PowerSeries.coeff e (τ' f) : L')‖ = 1) ∨
         ∃ i, (f : Ω) = C'.x i ∧ ‖u0 ^ e * (PowerSeries.coeff e (τ' f) : L') / C'.x i‖ = 1)) →
        MovesVisibly C0.R (Set.range C0.x) (rescaleSeries (fun _ => w) α')) := by
  have himg : ∀ (f : K') (z : L'), (z : Ω) = P' f → ∀ d,
      P' (coeff d (rescaleSeries (fun _ => w) α' f)) = u0 ^ d () * ((PowerSeries.coeff (d ()) (τ' z) : L') : Ω) := by
    intro f z hz d
    rw [coeff_rescale_apply, map_mul, map_pow, hw, hco f z hz]
  have hz : ∀ f : K', ∃ z : L', (z : Ω) = P' f := fun f => ⟨⟨P' f, (hL' _).2 ⟨f, rfl⟩⟩, rfl⟩
  have hkeeps : ∀ f ∈ C0.R, ∀ d, coeff d (rescaleSeries (fun _ => w) α' f) ∈ C0.R := by
    intro f hf d
    obtain ⟨z, hz⟩ := hz f
    rw [← map_mem_localRing_iff hRel, himg f z hz]
    exact hkeep z (by rw [hz]; exact (map_mem_localRing_iff hRel f).2 hf) _
  have hsc : ∀ i d, coeff d (rescaleSeries (fun _ => w) α' (C0.x i)) / C0.x i ∈ C0.R := by
    intro i d
    obtain ⟨i', hi'⟩ := map_monomialCoordinates_mem_range hRel i
    obtain ⟨z, hz⟩ := hz (C0.x i)
    rw [← map_mem_localRing_iff hRel, map_div₀, himg _ z hz, ← hi']
    exact hscale i' z (by rw [hz, hi']) _
  refine ⟨⟨fun f hf d => hkeeps f hf d, fun i => ?_⟩, ?_⟩
  · refine ⟨C (C0.x i)⁻¹ * rescaleSeries (fun _ => w) α' (C0.x i), fun d => ?_, ?_, ?_⟩
    · rw [coeff_C_mul, mul_comm, ← div_eq_mul_inv]; exact hsc i d
    · rw [map_mul, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale_apply]
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, one_mul, Finsupp.single_zero]
      rw [coeff_zero_eq_constantCoeff_apply, hmove]
      exact inv_mul_cancel₀ (C0.x_ne i)
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (C0.x_ne i), map_one, one_mul]
  · rintro ⟨f, e, he, h | ⟨i', hfx, hn⟩⟩
    · obtain ⟨f0, hf0⟩ := (hL' f).1 f.2
      refine ⟨Finsupp.single () e, Finsupp.single_ne_zero.2 he.ne', Or.inl ⟨f0, ?_, ?_⟩⟩
      · rw [← map_mem_localRing_iff hRel, hf0]; exact h.1
      · refine isUnitIn_of_toFun_eq_one C0.cen (hkeeps f0 ((map_mem_localRing_iff hRel f0).1 (hf0 ▸ h.1)) _) ?_
        rw [← hP'.2, himg f0 f hf0.symm]
        simpa using h.2
    · obtain ⟨i, hi⟩ := monomialCoordinates_mem_range_map hRel i'
      refine ⟨Finsupp.single () e, Finsupp.single_ne_zero.2 he.ne', Or.inr ⟨C0.x i, ⟨i, rfl⟩, ?_⟩⟩
      refine isUnitIn_of_toFun_eq_one C0.cen (hsc i _) ?_
      rw [← hP'.2, map_div₀, himg _ f (hfx.trans hi), ← hi]
      simpa using hn

end Desingularization.SemistableReduction.CubeTranslations.ScaledDeformation
