import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
open scoped NNReal
open Desingularization.SemistableReduction.PositiveCharUniformization

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.Transport

noncomputable abbrev integersEquiv {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K']
    (vC : Valuation k ℝ≥0) (e : K ≃ₐ[k] K') : K ≃ₐ[vC.integer] K' := e.restrictScalars vC.integer

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K']
  (e : K ≃ₐ[k] K') {vC : Valuation k ℝ≥0} {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0}
  (he : ∀ x, v' (e x) = v x)
include he

theorem ringEquiv_symm : ∀ x, v (e.symm x) = v' x := fun x => by rw [← he, e.apply_symm_apply]

theorem isValueIndependent_map {m : ℕ} {x : Fin m → K} (h : IsValueIndependent vC v x) : IsValueIndependent vC v' (fun i => e (x i)) :=
  ⟨fun i => by simpa using h.1 i, fun a γ hγ ha => h.2 a γ hγ (by simpa [he] using ha)⟩

theorem isResidueAlgIndependent_map {m : ℕ} {W : Fin m → K} (h : IsResidueAlgIndependent vC v W) : IsResidueAlgIndependent vC v' (fun i => e (W i)) := by
  intro P hP hP'
  have : MvPolynomial.aeval (fun i => e (W i)) P = e (MvPolynomial.aeval W P) :=
    (MvPolynomial.comp_aeval_apply W (e : K →ₐ[k] K') P).symm
  rw [this, he]
  exact h P hP hP'

theorem isRationalRank_map {r : ℕ} (h : IsRationalRank vC v r) : IsRationalRank vC v' r := by
  obtain ⟨⟨x, hx⟩, hn⟩ := h
  exact ⟨⟨_, isValueIndependent_map e he hx⟩, fun ⟨x', hx'⟩ => hn ⟨_, isValueIndependent_map e.symm (ringEquiv_symm e he) hx'⟩⟩

theorem isResidueFieldTrdeg_map {s : ℕ} (h : IsResidueFieldTrdeg vC v s) : IsResidueFieldTrdeg vC v' s := by
  obtain ⟨⟨W, hW⟩, hn⟩ := h
  exact ⟨⟨_, isResidueAlgIndependent_map e he hW⟩, fun ⟨W', hW'⟩ => hn ⟨_, isResidueAlgIndependent_map e.symm (ringEquiv_symm e he) hW'⟩⟩

omit he in
theorem hasTranscendenceBasisOfCard_map (e' : K ≃ₐ[k] K') {n : ℕ} (h : HasTranscendenceBasisOfCard k K n) : HasTranscendenceBasisOfCard k K' n :=
  hasTranscendenceBasisOfCard_of (by rw [← AlgEquiv.trdeg_eq e']; exact trdeg_eq h)

section
variable {R : Subalgebra vC.integer K}

omit he in
theorem isMonomial_map {r : ℕ} {x : Fin (r + 1) → K} {ψ : K} (h : IsMonomial R x ψ) :
    IsMonomial (R.map (integersEquiv vC e : K →ₐ[vC.integer] K')) (fun i => e (x i)) (e ψ) := by
  obtain ⟨γ, a, u, hγ, hu, hR, hR', rfl⟩ := h
  refine ⟨γ, a, e u, hγ, by simpa using hu, ⟨u, hR, rfl⟩, ⟨u⁻¹, hR', map_inv₀ _ _⟩, ?_⟩
  simp only [map_mul, map_prod, map_zpow₀, AlgEquiv.commutes]

omit he in
theorem isPseudouniformizerMultiple_map {ψ : K} (h : IsPseudouniformizerMultiple R ψ) : IsPseudouniformizerMultiple (R.map (integersEquiv vC e : K →ₐ[vC.integer] K')) (e ψ) := by
  obtain ⟨ϖ, hϖ, g, hg, rfl⟩ := h
  exact ⟨ϖ, hϖ, e g, ⟨g, hg, rfl⟩, by rw [map_mul, AlgEquiv.commutes]⟩

theorem monomializesElement_map {r : ℕ} {x : Fin (r + 1) → K} {ψ : K} (h : MonomializesElement v R x ψ) :
    MonomializesElement v' (R.map (integersEquiv vC e : K →ₐ[vC.integer] K')) (fun i => e (x i)) (e ψ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨isMonomial_map e h1, fun hv => ⟨ψ, h2 (by rwa [he] at hv), rfl⟩, fun hv => isPseudouniformizerMultiple_map e (h3 (by rwa [he] at hv))⟩

theorem hasMonomialDenominatorsOver_map {A : Subalgebra vC.integer K} {r : ℕ} {x : Fin (r + 1) → K} (h : HasMonomialDenominatorsOver A R x) :
    HasMonomialDenominatorsOver (A.map (integersEquiv vC e : K →ₐ[vC.integer] K')) (R.map (integersEquiv vC e : K →ₐ[vC.integer] K')) (fun i => e (x i)) := by
  obtain ⟨hAR, hR⟩ := h
  refine ⟨Subalgebra.map_mono hAR, fun g hg => ?_⟩
  obtain ⟨g0, hg0, rfl⟩ := hg
  obtain ⟨a, ha, b, hb, hm, rfl⟩ := hR g0 hg0
  exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, isMonomial_map e hm, map_div₀ _ _ _⟩

theorem isEtaleSemistableChart_map {r c s : ℕ} {π : vC.integer} {x : Fin (r + 1) → K} {y : Fin c → K} {W : Fin s → K}
    (h : IsEtaleSemistableChart vC v π R x y W) :
    IsEtaleSemistableChart vC v' π (R.map (integersEquiv vC e : K →ₐ[vC.integer] K')) (fun i => e (x i)) (fun j => e (y j))
      (fun l => e (W l)) := by
  obtain ⟨h0, h1, ⟨E, f, hf, hx, hy, hW, hE, hRE⟩, hfr, hxl, hyl, hWi, hxi⟩ := h
  let φ := (integersEquiv vC e).subalgebraMap E
  refine ⟨h0, h1, ⟨E.map (integersEquiv vC e : K →ₐ[vC.integer] K'), φ.toAlgHom.comp f, ?_, fun i => ?_, fun j => ?_,
    fun l => ?_, ?_, fun g => ⟨fun hg => ?_, ?_⟩⟩, ?_, fun i => by rw [he]; exact hxl i,
    fun j => by rw [he]; exact hyl j, isResidueAlgIndependent_map e he hWi, isValueIndependent_map e he hxi⟩
  · exact RingHom.Etale.stableUnderComposition _ _ hf (RingHom.Etale.of_bijective φ.bijective)
  · exact congrArg e (hx i)
  · exact congrArg e (hy j)
  · exact congrArg e (hW l)
  · rintro _ ⟨g, hg, rfl⟩
    show v' (e g) ≤ 1
    rw [he]; exact hE g hg
  · obtain ⟨g0, hg0, rfl⟩ := hg
    obtain ⟨a, ha, b, hb, hb1, rfl⟩ := (hRE g0).1 hg0
    exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, by rw [he, hb1], map_div₀ _ _ _⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hb1, rfl⟩
    have hb1' : v b = 1 := by rw [← he]; exact hb1
    exact ⟨a / b, (hRE _).2 ⟨a, ha, b, hb, hb1', rfl⟩, map_div₀ _ _ _⟩
  · refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective R (e.symm z)
    refine ⟨((integersEquiv vC e).subalgebraMap R) a, ((integersEquiv vC e).subalgebraMap R) b, ?_⟩
    have := congrArg e hab
    rw [map_div₀, e.apply_symm_apply] at this
    exact this.symm
end

theorem hasLocalUniformizationMonomialDenominators_map (h : HasLocalUniformizationMonomialDenominators vC v) : HasLocalUniformizationMonomialDenominators vC v' := by
  classical
  obtain ⟨r, s, c, h1, h2, h3, hm⟩ := h
  refine ⟨r, s, c, isRationalRank_map e he h1, isResidueFieldTrdeg_map e he h2, hasTranscendenceBasisOfCard_map e h3,
    fun A' hfg hle hfr Ψ' hΨ' => ?_⟩
  set A := A'.map ((integersEquiv vC e).symm : K' →ₐ[vC.integer] K) with hAdef
  have hAA : A.map (integersEquiv vC e : K →ₐ[vC.integer] K') = A' := by
    ext f
    simp [A, Subalgebra.mem_map]
  have hleA : ∀ f ∈ A, v f ≤ 1 := fun f hf => by
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
    rw [AlgEquiv.coe_toAlgHom]
    show v (e.symm g) ≤ 1
    rw [ringEquiv_symm e he]
    exact hle g hg
  have hfrA : IsFractionRing A K := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective A' (e z)
    refine ⟨((integersEquiv vC e).symm.subalgebraMap A') a, ((integersEquiv vC e).symm.subalgebraMap A') b, ?_⟩
    have := congrArg e.symm hab
    rw [map_div₀, e.symm_apply_apply] at this
    exact this.symm
  have hΨ : (0 : K) ∉ Ψ'.image e.symm := by
    intro h0
    obtain ⟨y, hy, hy0⟩ := Finset.mem_image.1 h0
    rw [map_eq_zero_iff _ e.symm.injective] at hy0
    exact hΨ' (hy0 ▸ hy)
  obtain ⟨π, R, x, y, W, hC, hD, hS⟩ := hm A (hfg.map _) hleA hfrA _ hΨ
  refine ⟨π, R.map (integersEquiv vC e : K →ₐ[vC.integer] K'), fun i => e (x i), fun j => e (y j), fun l => e (W l),
    isEtaleSemistableChart_map e he hC, hAA ▸ hasMonomialDenominatorsOver_map e he hD, fun ψ hψ => ?_⟩
  have := monomializesElement_map e he (hS _ (Finset.mem_image_of_mem _ hψ))
  rwa [e.apply_symm_apply] at this

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.Transport
