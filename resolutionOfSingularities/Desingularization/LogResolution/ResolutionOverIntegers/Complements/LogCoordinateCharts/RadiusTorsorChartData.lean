import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GaussPointRingNormality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorCover
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor Polynomial
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isLocalSubalgebra_point (w : LocalSeminorm k K) : IsLocalSubalgebra w.R := by
  intro x hx
  by_cases hu : IsUnitIn w.R x
  · exact Or.inl hu
  · right
    have h0 : w.v x = 0 := (w.supp x hx).2 hu
    by_contra hn
    have h1 : w.v (1 - x) = 0 := (w.supp _ (sub_mem w.R.one_mem hx)).2 hn
    have := w.add (1 - x) (sub_mem w.R.one_mem hx) x hx
    rw [sub_add_cancel, w.one, h0, h1, max_self] at this
    linarith

variable [FaithfulSMul k K]

theorem exists_isRadiusTorsorChartData_of_one_mem (hb : ChartAxioms k) (hgr : GradingProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V' : PointSpace k K} {Nn Dd : IdealSheaf k K}
    (hInv : F.G.IsCoveredByHomogeneousCharts V') (hTH : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F V' Nn Dd) {R : Subalgebra k K} (hRV : R ∈ V')
    (h1 : (1 : K) ∈ Nn R) :
    ∃ A m₁ m₂, IsRadiusTorsorChartData F.G V' Nn Dd A m₁ m₂ ∧ R ∈ spec A ∧ m₁ / m₂ ∈ A ∧ m₂ / m₁ ∈ A := by
  obtain ⟨-, -, hNinv, hDinv, hND, hMono⟩ := hTH
  obtain ⟨A₀, hA₀, hA₀i, hRA₀, hA₀V⟩ := hInv R hRV
  obtain ⟨⟨m, hm, hN⟩, ⟨m', hm', hD'⟩⟩ := hMono R hRV
  obtain ⟨s₁, f₁, hs₁A, hs₁h, hf₁A, hf₁h, hf₁U, hgen₁⟩ := exists_homogeneous_generator_of_spanIn_eq hb hgr hNinv hA₀ hA₀i hA₀V hRA₀ hm.2.1 hN
  have hc₁ := hb.away_chart hA₀ hf₁A hf₁U.2.1
  set A₁ := away A₀ f₁
  have hA₁V : spec A₁ ⊆ V' := fun R'' h => hA₀V (by rw [hc₁.2] at h; exact h.1)
  have hRA₁ : R ∈ spec A₁ := by rw [hc₁.2]; exact ⟨hRA₀, hf₁U⟩
  have hA₁i : F.G.IsHomogeneous A₁ := isHomogeneous_away hgr hA₀i hf₁h
  obtain ⟨s₂, f₂, hs₂A, hs₂h, hf₂A, hf₂h, hf₂U, hgen₂⟩ := exists_homogeneous_generator_of_spanIn_eq hb hgr hDinv hc₁.1 hA₁i hA₁V hRA₁ hm'.2.1 hD'
  have hc₂ := hb.away_chart hc₁.1 hf₂A hf₂U.2.1
  set A₂ := away A₁ f₂
  have hsub : ∀ R'' ∈ spec A₂, R'' ∈ spec A₁ := fun R'' h => by rw [hc₂.2] at h; exact h.1
  have hRA₂ : R ∈ spec A₂ := by rw [hc₂.2]; exact ⟨hRA₁, hf₂U⟩
  have hA₂i : F.G.IsHomogeneous A₂ := isHomogeneous_away hgr hA₁i hf₂h
  have hs₁A₂ : s₁ ∈ A₂ := le_away _ _ (le_away _ _ hs₁A)
  have hs₂A₂ : s₂ ∈ A₂ := le_away _ _ hs₂A
  have hRs : A₂ ≤ R := le_of_mem_spec hRA₂
  have hu₁ : IsUnitIn R s₁ := isUnitIn_of_one_mem_spanIn (hRs hs₁A₂) (by rw [← hgen₁ R (hsub R hRA₂)]; exact h1)
  have hu₂ : IsUnitIn R s₂ := isUnitIn_of_one_mem_spanIn (hRs hs₂A₂) (by rw [← hgen₂ R hRA₂]; exact hND R hRV h1)
  have hfA : s₁ * s₂ ∈ A₂ := mul_mem hs₁A₂ hs₂A₂
  have hf0 : s₁ * s₂ ≠ 0 := mul_ne_zero hu₁.2.1 hu₂.2.1
  have hc₃ := hb.away_chart hc₂.1 hfA hf0
  have hsub₃ : ∀ R'' ∈ spec (away A₂ (s₁ * s₂)), R'' ∈ spec A₂ := fun R'' h => by rw [hc₃.2] at h; exact h.1
  have hfh : IsHomogeneous F.G (s₁ * s₂) := by
    obtain ⟨l₁, hl₁⟩ := hs₁h; obtain ⟨l₂, hl₂⟩ := hs₂h; exact ⟨l₁ + l₂, F.G.mul _ _ _ _ hl₁ hl₂⟩
  refine ⟨away A₂ (s₁ * s₂), s₁, s₂, ⟨hc₃.1, isHomogeneous_away hgr hA₂i hfh,
    fun R'' h => hA₁V (hsub R'' (hsub₃ R'' h)), le_away _ _ hs₁A₂, le_away _ _ hs₂A₂, hs₁h, hs₂h,
    fun R'' h => ⟨hgen₁ R'' (hsub R'' (hsub₃ R'' h)), hgen₂ R'' (hsub₃ R'' h)⟩⟩,
    by rw [hc₃.2]; exact ⟨hRA₂, isUnitIn_mul hu₁ hu₂⟩, ?_, ?_⟩
  · refine (hb.mem_away hfA hf0).2 ⟨1, ?_⟩
    rw [pow_one, show s₁ * s₂ * (s₁ / s₂) = s₁ * s₁ by field_simp [hu₂.2.1]]
    exact mul_mem hs₁A₂ hs₁A₂
  · refine (hb.mem_away hfA hf0).2 ⟨1, ?_⟩
    rw [pow_one, show s₁ * s₂ * (s₂ / s₁) = s₂ * s₂ by field_simp [hu₁.2.1]]
    exact mul_mem hs₂A₂ hs₂A₂

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
