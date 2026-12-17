import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.VectorExtension
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FiberCoefficientBound
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ResidueSubspace
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind} (Y : ChartDatum p η t j hj κ)

lemma lift_rel (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
    (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {d : ℕ} (h' : Fin d → Y.S.M) (A : Fin d → Y.Kj) (h0 : ∑ l, (A l : P) * η (h' l) = 0) :
    ∑ l, (A l : P) • Y.Hj.ex (h' l) = 0 := by
  have hfib : ∑ l, (A l : P) • Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ (h' l)) = 0 := by
    ext I
    have hle := FiberCoefficients.coeff_fiber_linearCombination_le Y hT1 hT2 hT3 h' A I
    rw [h0, norm_zero] at hle
    rw [norm_le_zero_iff.1 hle, map_zero]
  obtain ⟨e, Ψ, ⟨c, hcA, hc0, hcΨ⟩, hΨ⟩ := Y.Hj_over
  have hs := BoundedSeriesAlgebra.isAutomorphism_integralSubst hcA hc0
  obtain ⟨G, hG, h1, -⟩ := BoundedSeriesAlgebra.inverse_mem_integers c hs.1 hs.2
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hc0
  have e1 : subst c (∑ l, (A l : P) • Y.Hj.ex (h' l)) = 0 := by
    rw [← MvPowerSeries.coe_substAlgHom hsub, map_sum]
    simp only [map_smul, MvPowerSeries.coe_substAlgHom, hcΨ]
    ext I
    have hI := congrArg (coeff (Finsupp.mapDomain e I)) hfib
    simp only [map_sum, MvPowerSeries.coeff_smul, map_zero] at hI ⊢
    simp only [hΨ]
    exact hI
  have key := h1 (∑ l, (A l : P) • Y.Hj.ex (h' l))
  rw [e1, ← MvPowerSeries.coe_substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hG.2),
    map_zero] at key
  exact key.symm

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem exists_frame_basis (K₀ : Subfield Ω) (hK : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K₀)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r) {ι : Type*} (T : Finset ι) (f : ι → Ω) :
    ∃ (d : ℕ) (h' : Fin d → ι) (A : Matrix (Fin d) (Fin d) K₀),
      (∀ b, ‖∑ l, (A b l : Ω) * f (h' l)‖ = 1) ∧
      StabilizerClosure.normalFormRing K₀ (fun b => ∑ l, (A b l : Ω) * f (h' l)) ∧
      ∀ h ∈ T, ∃ β : Fin d → K₀, f h = ∑ b, (β b : Ω) * ∑ l, (A b l : Ω) * f (h' l) := by
  classical
  set s : Set Ω := f '' (T : Set ι) with hs
  obtain ⟨B, hBs, hspan, hli⟩ := exists_linearIndependent K₀ s
  have hBfin : B.Finite := (T.finite_toSet.image f).subset hBs
  set d := hBfin.toFinset.card
  let enum : Fin d ≃ hBfin.toFinset := hBfin.toFinset.equivFin.symm
  have hmem : ∀ i : Fin d, ((enum i : Ω)) ∈ s := fun i => hBs ((hBfin.mem_toFinset).1 (enum i).2)
  choose h' hh'T hh' using fun i => (hmem i)
  set w : Fin d → Ω := fun i => f (h' i) with hw
  have hwe : ∀ i, w i = (enum i : Ω) := fun i => hh' i
  have hwli : LinearIndependent K₀ w := by
    have hcomp : w = (Subtype.val : B → Ω) ∘
        fun i => ⟨(enum i : Ω), (hBfin.mem_toFinset).1 (enum i).2⟩ := by
      funext i; exact hwe i
    rw [hcomp]
    refine hli.comp _ fun i i' hii => ?_
    apply enum.injective
    have h2 : ((enum i : Ω)) = (enum i' : Ω) := congrArg (fun z : B => (z : Ω)) hii
    exact Subtype.ext h2
  obtain ⟨y, hy1, hyo, hys⟩ := StabilizerClosure.gramDet_eq hK honto d w hwli
  have hA : ∀ b, ∃ c : Fin d → K₀, ∑ l, c l • w l = y b := fun b =>
    (Submodule.mem_span_range_iff_exists_fun K₀).1 (hys b)
  choose A hA using hA
  have hAy : ∀ b, ∑ l, (A b l : Ω) * f (h' l) = y b := fun b => by
    rw [← hA b]; rfl
  have hyli : LinearIndependent K₀ y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hle := hyo g i
    have e : ∑ j, (g j : Ω) * y j = 0 := by rw [← hg]; rfl
    rw [e, norm_zero] at hle
    exact_mod_cast norm_le_zero_iff.1 hle
  have hspan_eq : Submodule.span K₀ (Set.range y) = Submodule.span K₀ (Set.range w) := by
    have : FiniteDimensional K₀ (Submodule.span K₀ (Set.range w)) :=
      FiniteDimensional.span_of_finite K₀ (Set.finite_range w)
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact hys b
    · rw [finrank_span_eq_card hyli, finrank_span_eq_card hwli]
  refine ⟨d, h', A, fun b => by rw [hAy, hy1], fun c i => by simp only [hAy]; exact hyo c i,
    fun h hh => ?_⟩
  have h1 : f h ∈ Submodule.span K₀ (Set.range w) := by
    have hin : f h ∈ Submodule.span K₀ s := Submodule.subset_span ⟨h, hh, rfl⟩
    rw [← hspan] at hin
    refine Submodule.span_mono ?_ hin
    intro x hx
    obtain ⟨i, hi⟩ := enum.surjective ⟨x, (hBfin.mem_toFinset).2 hx⟩
    exact ⟨i, by rw [hwe, hi]⟩
  rw [← hspan_eq] at h1
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K₀).1 h1
  refine ⟨β, ?_⟩
  rw [← hβ]
  simp only [hAy]
  rfl

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
