import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AutomorphismInvariance
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def InvariantSet (Γ : Set (Fin j → series j P)) : Set (series j P) := {f | Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f ∧ ∀ γ ∈ Γ, comparison γ f = f}

noncomputable def doubleDifference (Γ : Set (Fin j → series j P)) (x y : Fin j → P) : ℝ :=
  sSup ((fun f => ‖evalAt x f - evalAt y f‖) '' InvariantSet Γ)

noncomputable def goodDegree (g : P ≃+* P) (δ : Fin j → series j P) : Fin j → series j P :=
  fun l => map (g : P →+* P) (δ l)

lemma good_point_zero (g : P ≃+* P) (δ : Fin j → series j P) :
    point (goodDegree g δ) 0 = fun l => g (point δ 0 l) := by
  rw [point_zero, point_zero]; funext l
  rw [goodDegree, ← coeff_zero_eq_constantCoeff_apply, coeff_map_series, coeff_zero_eq_constantCoeff_apply]

variable [CompleteSpace P]

lemma image_map_id (Δ : Set (Fin j → series j P)) :
    ((fun δ m => map (RingHom.id P) (δ m)) '' Δ) = Δ := by
  simp [MvPowerSeries.map_id]

section
variable (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {τa : Fin j → series j P} (hτa : IsAdmissible τa)
include hg hτa

lemma valuation_zero {f : series j P} (hf : IsBounded f) :
    evalAt 0 (map (g.symm : P →+* P) (comparison τa f)) = g.symm (evalAt (point τa 0) f) := by
  rw [eval_zero_point, ← coeff_zero_eq_constantCoeff_apply, coeff_map_series, coeff_zero_eq_constantCoeff_apply,
    ← eval_zero_point, eval_comp hτa zero_mem_disk hf]

lemma valuation_X {f : series j P} (hf : IsBounded f) {x : Fin j → P} (hx : IsInDomain x) :
    evalAt x (map (g.symm : P →+* P) (comparison τa f)) = g.symm (evalAt (point τa fun l => g (x l)) f) := by
  have hx' : IsInDomain (fun l => g (x l)) := mem_disk_map g hg hx
  have e : x = fun l => g.symm (g (x l)) := by funext l; simp
  conv_lhs => rw [e]
  rw [eval_map g.symm (series_symm g hg), eval_comp hτa hx' hf]

end

end

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [Algebra k P]

theorem transport (hinv : IsAutomorphismInvariant.{u}) (hP : LargeAction k P) {β : Fin j → series j P}
    {Δ Γ : Set (Fin j → series j P)} {ρ : ℝ} (hΔ : FreeFiniteAction Δ ρ) (hH : AllHomsAgree k β Δ) (hΓ : Γ ⊆ Δ)
    {σ : Fin j → series j P} (hσ : σ ∈ Δ) {a : Fin j → P} (ha : IsInDomain a) :
    ∃ Γ0 ⊆ Δ, ∃ σ0 ∈ Δ, doubleDifference Γ (point σ a) a = doubleDifference Γ0 (point σ0 0) 0 := by
  obtain ⟨g, τa, hc, hconj⟩ := hH P (RingHom.id P) hP (fun x => rfl) a ha
  obtain ⟨hg, hτA, -, -, h3⟩ := hconj
  rw [image_map_id] at h3
  have hτa : IsAdmissible τa := admissible_of_isAutomorphism hτA
  obtain ⟨τi, hτi, hai, hia⟩ := hinv j P τa hτA
  have hpa : point τa 0 = a := by rw [point_zero]; funext l; exact hc l
  have h3' : ∀ δ' ∈ Δ, ∃ δ ∈ Δ, comp τa δ' = comp (goodDegree g δ) τa := fun δ' hδ' => by
    obtain ⟨δ, hδ, hR⟩ := h3 δ' hδ'
    exact ⟨δ, hδ, funext hR⟩
  obtain ⟨σ0, hσ0, hRσ⟩ := h3' σ hσ
  set Γ0 : Set (Fin j → series j P) := {δ | δ ∈ Δ ∧ ∃ γ ∈ Γ, comp τa γ = comp (goodDegree g δ) τa} with hΓ0
  refine ⟨Γ0, fun δ hδ => hδ.1, σ0, hσ0, ?_⟩
  have hadσ := admissible_of_mem hΔ hσ
  have hadσ0 := admissible_of_mem hΔ hσ0
  have hpt : point τa (fun l => g (point σ0 0 l)) = point σ a := by
    have e := congrArg (fun t => point t 0) hRσ
    rw [point_comp hτa hadσ zero_mem_disk, point_comp (show IsAdmissible (goodDegree g σ0) from admissible_map g hg hadσ0) hτa zero_mem_disk, hpa, good_point_zero] at e
    exact e.symm
  have hx0 : IsInDomain (point σ0 0) := mem_disk_point hadσ0 zero_mem_disk
  have hval : ∀ f : series j P, IsBounded f →
      ‖evalAt (point σ0 0) (map (g.symm : P →+* P) (comparison τa f)) - evalAt 0 (map (g.symm : P →+* P) (comparison τa f))‖
        = ‖evalAt (point σ a) f - evalAt a f‖ := fun f hf => by
    rw [valuation_X g hg hτa hf hx0, valuation_zero g hg hτa hf, hpt, hpa, ← map_sub, series_symm g hg]
  unfold doubleDifference
  congr 1
  ext v
  simp only [Set.mem_image]
  constructor
  · rintro ⟨f, ⟨hfI, hfinv⟩, rfl⟩
    have hfb := isBounded_of_isIntegral hfI
    refine ⟨map (g.symm : P →+* P) (comparison τa f), ⟨isIntegral_map g.symm (series_symm g hg) (isIntegral_comp hτa hfI), ?_⟩,
      hval f hfb⟩
    rintro δ ⟨hδΔ, γ, hγ, hR⟩
    have hadδ := admissible_of_mem hΔ hδΔ
    have key : map (g : P →+* P) (comparison δ (map (g.symm : P →+* P) (comparison τa f))) =
        map (g : P →+* P) (map (g.symm : P →+* P) (comparison τa f)) := by
      rw [map_comp g hg, map_map_symm]
      change comparison (goodDegree g δ) (comparison τa f) = _
      rw [comp_comp (show IsAdmissible (goodDegree g δ) from admissible_map g hg hadδ) hτa hfb]
      rw [← hR, ← comp_comp hτa (admissible_of_mem hΔ (hΓ hγ)) hfb, hfinv γ hγ]
    have := congrArg (map (g.symm : P →+* P)) key
    rwa [map_symm_map, map_symm_map] at this
  · rintro ⟨φ, ⟨hφI, hφinv⟩, rfl⟩
    have hφb := isBounded_of_isIntegral hφI
    have hgφ : IsBounded (map (g : P →+* P) φ) := isBounded_map g hg hφb
    set f := comparison τi (map (g : P →+* P) φ) with hfdef
    have hfb : IsBounded f := isBounded_comp hτi hgφ
    have hτf : comparison τa f = map (g : P →+* P) φ := by
      rw [hfdef, comp_comp hτa hτi hgφ, hai]; exact comp_X_eq_self _
    have hback : ∀ F : series j P, IsBounded F → comparison τi (comparison τa F) = F := fun F hF => by
      rw [comp_comp hτi hτa hF, hia]; exact comp_X_eq_self _
    refine ⟨f, ⟨isIntegral_comp hτi (isIntegral_map g hg hφI), fun γ hγ => ?_⟩, ?_⟩
    · obtain ⟨δ, hδΔ, hR⟩ := h3' γ (hΓ hγ)
      have hadδ := admissible_of_mem hΔ hδΔ
      have hγad := admissible_of_mem hΔ (hΓ hγ)
      have e1 : comparison τa (comparison γ f) = comparison τa f := by
        rw [comp_comp hτa hγad hfb, hR, ← comp_comp (show IsAdmissible (goodDegree g δ) from admissible_map g hg hadδ) hτa hfb, hτf]
        change comparison (fun l => map (g : P →+* P) (δ l)) (map (g : P →+* P) φ) = _
        rw [← map_comp g hg, hφinv δ ⟨hδΔ, γ, hγ, hR⟩]
      rw [← hback _ (isBounded_comp hγad hfb), e1, hback _ hfb]
    · rw [← hval f hfb, hτf, map_symm_map]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement
