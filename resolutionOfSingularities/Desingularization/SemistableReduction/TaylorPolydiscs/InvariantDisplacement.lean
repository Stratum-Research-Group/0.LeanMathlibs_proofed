import Desingularization.SemistableReduction.TaylorPolydiscs.AutomorphismInverse
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def integralInvariants (Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := {f | HasIntegralCoeffs f ∧ ∀ γ ∈ Γ, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ f = f}

noncomputable def invariantDisplacement (Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (x y : Fin j → P) : ℝ :=
  sSup ((fun f => ‖Desingularization.NonarchimedeanAnalysis.evalTsum x f - Desingularization.NonarchimedeanAnalysis.evalTsum y f‖) '' integralInvariants Γ)

noncomputable def twistByRingEquiv (g : P ≃+* P) (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun l => map (g : P →+* P) (δ l)

lemma mapPoint_twistByRingEquiv_zero (g : P ≃+* P) (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    mapPoint (twistByRingEquiv g δ) 0 = fun l => g (mapPoint δ 0 l) := by
  rw [mapPoint_zero, mapPoint_zero]
  funext l
  rw [twistByRingEquiv, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

variable [CompleteSpace P]

lemma image_map_id (Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    ((fun δ m => map (RingHom.id P) (δ m)) '' Δ) = Δ := by
  simp [MvPowerSeries.map_id]

section
variable (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {τa : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτa : IsIntegralMapToOpenPolydisc τa)
include hg hτa

lemma evalAt_zero_map_symm_cmp {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum 0 (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f)) = g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint τa 0) f) := by
  rw [eval_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, ← eval_zero, eval_subst hτa memOpenPolydisc_zero hf]

lemma evalAt_map_symm_cmp {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f)) = g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint τa fun l => g (x l)) f) := by
  have hx' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun l => g (x l)) := memOpenPolydisc_map g hg hx
  have e : x = fun l => g.symm (g (x l)) := by
    funext l
    simp
  conv_lhs => rw [e]
  rw [eval_map g.symm (norm_symm_apply g hg), eval_subst hτa hx' hf]

end

end

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [Algebra k P]

theorem exists_invariantDisplacement_eq_at_zero (hinv : AutomorphismHasInverse.{u}) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    {Δ Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ} (hΔ : IsFreeAutGroup Δ ρ) (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β Δ) (hΓ : Γ ⊆ Δ)
    {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : σ ∈ Δ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ∃ Γ0 ⊆ Δ, ∃ σ0 ∈ Δ, invariantDisplacement Γ (mapPoint σ a) a = invariantDisplacement Γ0 (mapPoint σ0 0) 0 := by
  obtain ⟨g, τa, hc, hconj⟩ := hH P (RingHom.id P) hP (fun x => rfl) a ha
  obtain ⟨hg, hτA, -, -, h3⟩ := hconj
  rw [image_map_id] at h3
  have hτa : IsIntegralMapToOpenPolydisc τa := isIntegralMapToOpenPolydisc_of_isAutomorphism hτA
  obtain ⟨τi, hτi, hai, hia⟩ := hinv j P τa hτA
  have hpa : mapPoint τa 0 = a := by
    rw [mapPoint_zero]
    funext l
    exact hc l
  have h3' : ∀ δ' ∈ Δ, ∃ δ ∈ Δ, comp τa δ' = comp (twistByRingEquiv g δ) τa := fun δ' hδ' => by
    obtain ⟨δ, hδ, hR⟩ := h3 δ' hδ'
    exact ⟨δ, hδ, funext hR⟩
  obtain ⟨σ0, hσ0, hRσ⟩ := h3' σ hσ
  set Γ0 : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := {δ | δ ∈ Δ ∧ ∃ γ ∈ Γ, comp τa γ = comp (twistByRingEquiv g δ) τa} with hΓ0
  refine ⟨Γ0, fun δ hδ => hδ.1, σ0, hσ0, ?_⟩
  have hadσ := isIntegralMapToOpenPolydisc_of_mem hΔ hσ
  have hadσ0 := isIntegralMapToOpenPolydisc_of_mem hΔ hσ0
  have hpt : mapPoint τa (fun l => g (mapPoint σ0 0 l)) = mapPoint σ a := by
    have e := congrArg (fun t => mapPoint t 0) hRσ
    rw [mapPoint_comp hτa hadσ memOpenPolydisc_zero,
      mapPoint_comp (show IsIntegralMapToOpenPolydisc (twistByRingEquiv g σ0) from isIntegralMapToOpenPolydisc_map g hg hadσ0) hτa memOpenPolydisc_zero, hpa, mapPoint_twistByRingEquiv_zero] at e
    exact e.symm
  have hx0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (mapPoint σ0 0) := memOpenPolydisc_mapPoint hadσ0 memOpenPolydisc_zero
  have hval : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f →
      ‖Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ0 0) (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f)) -
          Desingularization.NonarchimedeanAnalysis.evalTsum 0 (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f))‖
        = ‖Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ a) f - Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ := fun f hf => by
    rw [evalAt_map_symm_cmp g hg hτa hf hx0, evalAt_zero_map_symm_cmp g hg hτa hf, hpt, hpa, ← map_sub, norm_symm_apply g hg]
  unfold invariantDisplacement
  congr 1
  ext v
  simp only [Set.mem_image]
  constructor
  · rintro ⟨f, ⟨hfI, hfinv⟩, rfl⟩
    have hfb := isBounded_of_isIntegral hfI
    refine ⟨map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f),
      ⟨isIntegral_map g.symm (norm_symm_apply g hg) (isIntegral_subst hτa hfI), ?_⟩, hval f hfb⟩
    rintro δ ⟨hδΔ, γ, hγ, hR⟩
    have hadδ := isIntegralMapToOpenPolydisc_of_mem hΔ hδΔ
    have key : map (g : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f))) =
        map (g : P →+* P) (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f)) := by
      rw [map_subst g hg, map_map_symm]
      change Desingularization.NonarchimedeanAnalysis.Polydisc.comp (twistByRingEquiv g δ) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f) = _
      rw [subst_subst (show IsIntegralMapToOpenPolydisc (twistByRingEquiv g δ) from isIntegralMapToOpenPolydisc_map g hg hadδ) hτa hfb]
      rw [← hR, ← subst_subst hτa (isIntegralMapToOpenPolydisc_of_mem hΔ (hΓ hγ)) hfb, hfinv γ hγ]
    have := congrArg (map (g.symm : P →+* P)) key
    rwa [map_symm_map, map_symm_map] at this
  · rintro ⟨φ, ⟨hφI, hφinv⟩, rfl⟩
    have hφb := isBounded_of_isIntegral hφI
    have hgφ : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g : P →+* P) φ) := isBounded_map g hg hφb
    set f := Desingularization.NonarchimedeanAnalysis.Polydisc.comp τi (map (g : P →+* P) φ) with hfdef
    have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := isBounded_subst hτi hgφ
    have hτf : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f = map (g : P →+* P) φ := by
      rw [hfdef, subst_subst hτa hτi hgφ, hai]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _
    have hback : ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F → Desingularization.NonarchimedeanAnalysis.Polydisc.comp τi (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa F) = F := fun F hF => by
      rw [subst_subst hτi hτa hF, hia]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _
    refine ⟨f, ⟨isIntegral_subst hτi (isIntegral_map g hg hφI), fun γ hγ => ?_⟩, ?_⟩
    · obtain ⟨δ, hδΔ, hR⟩ := h3' γ (hΓ hγ)
      have hadδ := isIntegralMapToOpenPolydisc_of_mem hΔ hδΔ
      have hγad := isIntegralMapToOpenPolydisc_of_mem hΔ (hΓ hγ)
      have e1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa (Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f := by
        rw [subst_subst hτa hγad hfb, hR,
          ← subst_subst (show IsIntegralMapToOpenPolydisc (twistByRingEquiv g δ) from isIntegralMapToOpenPolydisc_map g hg hadδ) hτa hfb, hτf]
        change Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map (g : P →+* P) (δ l)) (map (g : P →+* P) φ) = _
        rw [← map_subst g hg, hφinv δ ⟨hδΔ, γ, hγ, hR⟩]
      rw [← hback _ (isBounded_subst hγad hfb), e1, hback _ hfb]
    · rw [← hval f hfb, hτf, map_symm_map]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.InvariantDisplacement
