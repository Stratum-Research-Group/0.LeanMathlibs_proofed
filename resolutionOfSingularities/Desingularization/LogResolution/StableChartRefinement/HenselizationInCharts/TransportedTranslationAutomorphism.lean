import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.AutomorphismSeries
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace TransportedTaylorExpansion
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.ExpansionCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Fact (ringExpChar Ω).Prime]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

theorem isTranslationAutomorphism_transportedTranslation [CompleteSpace Ω] (A : PowerSeriesFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1)
    (hlaw : ‖Q A.lawc‖ ≤ 1)
    {N : ℕ} {a : Fin N → Ω} {z' : L} {j : Fin N} {Φ : IsometricAutFixing L a} {Φ₁ : IsometricAutFixing Q.fieldRange a}
    {S : Subalgebra k Ω} {π : S →ₐ[k] Ω}
    (hΦ : IsTranslationAutomorphism A z' j Φ) (hSgS : (A.Sg : Set Ω) ⊆ S) (hΦS : ∀ f : L, (f : Ω) ∈ A.Sg → Φ.g f ∈ S)
    (hz'S : (z' : Ω) ∈ S) (hz' : ‖(z' : Ω)‖ < 1) (haS : ∀ i, a i ∈ S)
    (htail : ∀ (f : L) (E : ℕ), (f : Ω) ∈ A.Sg →
      (Φ.g f - ∑ e ∈ Finset.range E, A.coeff e f * ((z' : Ω) * a j) ^ e) / (z' : Ω) ^ E ∈ S)
    (hπ1 : ∀ s : S, ‖π s‖ ≤ 1) (hπc : ∀ s : S, ‖(s : Ω)‖ < 1 → ‖π s‖ < 1)
    (hπa : ∀ i (s : S), (s : Ω) = a i → π s = a i) (hπQ : ∀ (f : L) (s : S), (f : Ω) = s → π s = Q f)
    (hΦ₁ : ∀ (f : L) (s : S), (f : Ω) ∈ A.Sg → (s : Ω) = Φ.g f → Φ₁.g (Q f) = π s)
    (hfix : ∀ f : Q.fieldRange, (f : Ω) = Q z' → Φ₁.g f = f) :
    IsTranslationAutomorphism (transportedTranslation Q A hQ hlaw) (Q z') j Φ₁ := by
  set T := transportedTaylor Q A.τ with hT
  set Y := Q z' * a j with hYdef
  have hY : ‖Y‖ < 1 := by
    set zS : S := ⟨z', hz'S⟩
    set aS : S := ⟨a j, haS j⟩
    have hπz : π zS = Q z' := hπQ z' zS rfl
    have hπaj : π aS = a j := hπa j aS rfl
    have hQz : ‖Q z'‖ < 1 := by rw [← hπz]; exact hπc zS hz'
    have haj : ‖a j‖ ≤ 1 := by rw [← hπaj]; exact hπ1 aS
    rw [hYdef, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) haj).trans_lt hQz
  have hQSn : ∀ x ∈ mappedFlowSubalgebra Q A, ‖x‖ ≤ 1 := by rintro _ ⟨s, hs, rfl⟩; exact hQ s hs
  have hbd : ∀ x : Q.fieldRange, (x : Ω) ∈ centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A) → ∀ e, ‖expansionCoeff T e x‖ ≤ 1 := fun x hx e =>
    norm_le_one_of_mem_centerSubalgebra hQSn ((transportedTranslation Q A hQ hlaw).Sg_co x e hx)
  have hgen : ∀ s : L, s ∈ axisRingComap A → HasSum (fun e => expansionCoeff T e (equivFieldRange Q s) * Y ^ e) (Φ₁.g (Q s)) := by
    intro s hs
    have h := hasSum_aut_of_mem_axisRing Q A hQ hΦ hSgS hz'S hz' haS htail hπ1 hπc hπa hπQ s hs ⟨Φ.g s, hΦS s hs⟩ rfl
    rw [hΦ₁ s ⟨Φ.g s, hΦS s hs⟩ hs rfl]
    simpa only [hT, expansionCoeff_transportedTaylor] using h
  refine ⟨fun f' hf' => ?_, fun f hf => ?_⟩
  · obtain ⟨_, ⟨g0, hg0, rfl⟩, _, ⟨h0, hh0, rfl⟩, h1, hfe⟩ := hf'
    have hQh : ‖Q h0‖ = 1 := normValuation_eq_one_iff.1 h1
    set gE := equivFieldRange Q g0
    set hE := equivFieldRange Q h0
    have hE0 : hE ≠ 0 := by
      intro h'; have := congrArg Subtype.val h'; simp [hE] at this; rw [this, map_zero, norm_zero] at hQh; exact zero_ne_one hQh
    have hfx : f' = gE * hE⁻¹ := Subtype.ext (by simp [gE, hE, hfe, div_eq_mul_inv])
    have hgm : ((gE : Q.fieldRange) : Ω) ∈ centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A) := ExpansionCoefficients.le_centerSubalgebra _ ⟨g0, hg0, rfl⟩
    have hhm : ((hE : Q.fieldRange) : Ω) ∈ centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A) := ExpansionCoefficients.le_centerSubalgebra _ ⟨h0, hh0, rfl⟩
    have him : ((hE⁻¹ : Q.fieldRange) : Ω) ∈ centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A) := by
      simpa [hE] using ExpansionCoefficients.inv_mem_centerSubalgebra (X := mappedFlowSubalgebra Q A) ⟨h0, hh0, rfl⟩ h1
    have hsi := hasSum_expansionCoeff_inv T hY hE0 (hbd _ hhm) (hbd _ him) (hgen h0 hh0)
    have hsf := hasSum_expansionCoeff_mul T hY (hbd _ hgm) (hbd _ him) (hgen g0 hg0) hsi
    rw [hfx]
    change HasSum (fun e => expansionCoeff T e (gE * hE⁻¹) * Y ^ e) (Φ₁.g ((gE : Ω) * ((hE⁻¹ : Q.fieldRange) : Ω)))
    rw [map_mul]
    have : ((hE⁻¹ : Q.fieldRange) : Ω) = (Q h0)⁻¹ := by simp [hE]
    rw [this, map_inv₀]
    exact hsf
  · have hfz : f = equivFieldRange Q z' := Subtype.ext (by rw [hf]; rfl)
    obtain ⟨hτ, _⟩ := hΦ.2 z' rfl
    refine ⟨?_, ?_⟩
    · rw [hfz]
      change transportedTaylor Q A.τ (equivFieldRange Q z') = _
      rw [transportedTaylor_equivFieldRange, hτ, PowerSeries.map_C]; rfl
    · have := hfix f hf
      rw [hf] at this; exact this

end TransportedTaylorExpansion
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
