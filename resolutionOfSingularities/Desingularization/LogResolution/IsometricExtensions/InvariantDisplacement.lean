import Desingularization.LogResolution.IsometricExtensions.AutomorphismGroupInverse
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.ConstantDisplacement

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def integralInvariants (Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := {f | HasIntegralCoeffs f ∧ ∀ γ ∈ Γ, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ f = f}

noncomputable def invariantDisplacement (Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (x y : Fin j → P) : ℝ :=
  sSup ((fun f => ‖Desingularization.NonarchimedeanAnalysis.evalTsum x f - Desingularization.NonarchimedeanAnalysis.evalTsum y f‖) '' integralInvariants Γ)

noncomputable def mapByRingEquiv (g : P ≃+* P) (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun l => map (g : P →+* P) (δ l)

lemma mapPoint_mapByRingEquiv_zero (g : P ≃+* P) (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    mapPoint (mapByRingEquiv g δ) 0 = fun l => g (mapPoint δ 0 l) := by
  rw [mapPoint_zero, mapPoint_zero]
  funext l
  rw [mapByRingEquiv, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

variable [CompleteSpace P]

lemma image_map_ringHom_id (Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    ((fun δ m => map (RingHom.id P) (δ m)) '' Δ) = Δ := by
  simp [MvPowerSeries.map_id]

section
variable (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {τa : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτa : IsIntegralConstantCoeffLtOne τa)
include hg hτa

lemma evalTsum_zero_map_symm_comp {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum 0 (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f)) = g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint τa 0) f) := by
  rw [evalTsum_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, ← evalTsum_zero, evalTsum_comp hτa inOpenUnitPolydisc_zero hf]

lemma evalTsum_map_symm_comp {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f)) = g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint τa fun l => g (x l)) f) := by
  have hx' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun l => g (x l)) := inOpenUnitPolydisc_map g hg hx
  have e : x = fun l => g.symm (g (x l)) := by
    funext l
    simp
  conv_lhs => rw [e]
  rw [evalTsum_map g.symm (norm_symm_apply g hg), evalTsum_comp hτa hx' hf]

end

end

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [Algebra k P]

theorem exists_invariantDisplacement_eq_at_zero (hinv : ExistsInverseOfIsAut.{u}) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    {Δ Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ} (hΔ : IsFreeAutGroup Δ ρ) (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β Δ) (hΓ : Γ ⊆ Δ)
    {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : σ ∈ Δ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ∃ Γ0 ⊆ Δ, ∃ σ0 ∈ Δ, invariantDisplacement Γ (mapPoint σ a) a = invariantDisplacement Γ0 (mapPoint σ0 0) 0 := by
  obtain ⟨g, τa, hc, hconj⟩ := hH P (RingHom.id P) hP (fun x => rfl) a ha
  obtain ⟨hg, hτA, -, -, h3⟩ := hconj
  rw [image_map_ringHom_id] at h3
  have hτa : IsIntegralConstantCoeffLtOne τa := isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτA
  obtain ⟨τi, hτi, hai, hia⟩ := hinv j P τa hτA
  have hpa : mapPoint τa 0 = a := by
    rw [mapPoint_zero]
    funext l
    exact hc l
  have h3' : ∀ δ' ∈ Δ, ∃ δ ∈ Δ, comp τa δ' = comp (mapByRingEquiv g δ) τa := fun δ' hδ' => by
    obtain ⟨δ, hδ, hR⟩ := h3 δ' hδ'
    exact ⟨δ, hδ, funext hR⟩
  obtain ⟨σ0, hσ0, hRσ⟩ := h3' σ hσ
  set Γ0 : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := {δ | δ ∈ Δ ∧ ∃ γ ∈ Γ, comp τa γ = comp (mapByRingEquiv g δ) τa} with hΓ0
  refine ⟨Γ0, fun δ hδ => hδ.1, σ0, hσ0, ?_⟩
  have hadσ := isIntegralConstantCoeffLtOne_of_mem hΔ hσ
  have hadσ0 := isIntegralConstantCoeffLtOne_of_mem hΔ hσ0
  have hpt : mapPoint τa (fun l => g (mapPoint σ0 0 l)) = mapPoint σ a := by
    have e := congrArg (fun t => mapPoint t 0) hRσ
    rw [mapPoint_comp hτa hadσ inOpenUnitPolydisc_zero,
      mapPoint_comp (show IsIntegralConstantCoeffLtOne (mapByRingEquiv g σ0) from isIntegralConstantCoeffLtOne_map g hg hadσ0) hτa inOpenUnitPolydisc_zero, hpa, mapPoint_mapByRingEquiv_zero] at e
    exact e.symm
  have hx0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (mapPoint σ0 0) := inOpenUnitPolydisc_mapPoint hadσ0 inOpenUnitPolydisc_zero
  have hval : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f →
      ‖Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ0 0) (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f)) -
          Desingularization.NonarchimedeanAnalysis.evalTsum 0 (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f))‖
        = ‖Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ a) f - Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ := fun f hf => by
    rw [evalTsum_map_symm_comp g hg hτa hf hx0, evalTsum_zero_map_symm_comp g hg hτa hf, hpt, hpa, ← map_sub, norm_symm_apply g hg]
  unfold invariantDisplacement
  congr 1
  ext v
  simp only [Set.mem_image]
  constructor
  · rintro ⟨f, ⟨hfI, hfinv⟩, rfl⟩
    have hfb := hasBoundedCoeffs_of_hasIntegralCoeffs hfI
    refine ⟨map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f),
      ⟨hasIntegralCoeffs_map g.symm (norm_symm_apply g hg) (hasIntegralCoeffs_comp hτa hfI), ?_⟩, hval f hfb⟩
    rintro δ ⟨hδΔ, γ, hγ, hR⟩
    have hadδ := isIntegralConstantCoeffLtOne_of_mem hΔ hδΔ
    have key : map (g : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f))) =
        map (g : P →+* P) (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f)) := by
      rw [map_comp g hg, map_map_symm]
      change Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mapByRingEquiv g δ) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f) = _
      rw [comp_comp_of_hasBoundedCoeffs (show IsIntegralConstantCoeffLtOne (mapByRingEquiv g δ) from isIntegralConstantCoeffLtOne_map g hg hadδ) hτa hfb]
      rw [← hR, ← comp_comp_of_hasBoundedCoeffs hτa (isIntegralConstantCoeffLtOne_of_mem hΔ (hΓ hγ)) hfb, hfinv γ hγ]
    have := congrArg (map (g.symm : P →+* P)) key
    rwa [map_symm_map, map_symm_map] at this
  · rintro ⟨φ, ⟨hφI, hφinv⟩, rfl⟩
    have hφb := hasBoundedCoeffs_of_hasIntegralCoeffs hφI
    have hgφ : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g : P →+* P) φ) := hasBoundedCoeffs_map g hg hφb
    set f := Desingularization.NonarchimedeanAnalysis.Polydisc.comp τi (map (g : P →+* P) φ) with hfdef
    have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := hasBoundedCoeffs_comp hτi hgφ
    have hτf : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f = map (g : P →+* P) φ := by
      rw [hfdef, comp_comp_of_hasBoundedCoeffs hτa hτi hgφ, hai]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _
    have hback : ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F → Desingularization.NonarchimedeanAnalysis.Polydisc.comp τi (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa F) = F := fun F hF => by
      rw [comp_comp_of_hasBoundedCoeffs hτi hτa hF, hia]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _
    refine ⟨f, ⟨hasIntegralCoeffs_comp hτi (hasIntegralCoeffs_map g hg hφI), fun γ hγ => ?_⟩, ?_⟩
    · obtain ⟨δ, hδΔ, hR⟩ := h3' γ (hΓ hγ)
      have hadδ := isIntegralConstantCoeffLtOne_of_mem hΔ hδΔ
      have hγad := isIntegralConstantCoeffLtOne_of_mem hΔ (hΓ hγ)
      have e1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa (Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f := by
        rw [comp_comp_of_hasBoundedCoeffs hτa hγad hfb, hR,
          ← comp_comp_of_hasBoundedCoeffs (show IsIntegralConstantCoeffLtOne (mapByRingEquiv g δ) from isIntegralConstantCoeffLtOne_map g hg hadδ) hτa hfb, hτf]
        change Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map (g : P →+* P) (δ l)) (map (g : P →+* P) φ) = _
        rw [← map_comp g hg, hφinv δ ⟨hδΔ, γ, hγ, hR⟩]
      rw [← hback _ (hasBoundedCoeffs_comp hγad hfb), e1, hback _ hfb]
    · rw [← hval f hfb, hτf, map_symm_map]

end

end Desingularization.LogResolution.FiberSystems.ConstantDisplacement
