import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DerivationMatrixNearIdentity
open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem expNegEps_le_nnnorm_det_derivationMatrix (hD : DualDerivationsExist k Ω (normValuation Ω)) {K E : IntermediateField k Ω} (hKE : K ≤ E)
    (C₁ C'' : ValuationChart (normValuation Ω) K) (hLE : C₁.IsRefinedBy C'') {d : C''.CoordinateIndex → Derivation k K Ω} (hd : C''.IsDualDerivationBasis d)
    (P : K →ₐ[k] Ω) (hPE : ∀ f, P f ∈ E) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθε : θ < C''.expNegEps)
    (hε1 : C''.expNegEps ≤ 1) (hP : ∀ f : K, ‖P f - f‖ ≤ θ * ‖(f : Ω)‖)
    (Dr : C₁.CoordinateIndex → Derivation k E Ω) (hDr : ∀ i (f : K), Dr i ⟨f, hKE f.2⟩ = d (indexEquiv C₁ C'' i) f)
    (hb : ∀ i (g : E), ‖Dr i g‖₊ * C''.expNegEps ≤ ‖(g : Ω)‖₊) :
    C₁.expNegEps ≤ ‖det (of fun i j => Dr i ⟨P (coordInField C₁ j), hPE _⟩ / P (logScaleInField C₁ j))‖₊ := by
  set ε : ℝ≥0 := C''.expNegEps
  set e := indexEquiv C₁ C''
  have hθ1 : θ < 1 := hθε.trans_le (by exact_mod_cast hε1)
  have hbR : ∀ i (g : E), ‖Dr i g‖ * ε ≤ ‖(g : Ω)‖ := fun i g => by exact_mod_cast hb i g
  rw [derivationMatrix_eq_mul_normalizedDerivative hD C₁ C'' hd P hPE Dr, det_mul, nnnorm_mul]
  set c : ℝ≥0 := θ.toNNReal / ε
  have hεpos : (0 : ℝ≥0) < ε := by
    have : (0 : ℝ) < ε := hθ0.trans_lt hθε
    exact_mod_cast this
  have hc : c < 1 := by
    show θ.toNNReal / ε < 1
    rw [div_lt_one hεpos]
    exact (Real.toNNReal_lt_iff_lt_coe hθ0).2 hθε
  have hB := nnnorm_det_eq_one_of_near_one (of fun i i' => Dr i ⟨P (coordInField C'' (e i')), hPE _⟩ / P (logScaleInField C'' (e i'))) c hc fun i i' => by
    have := norm_derivationMatrix_sub_one_le hKE C₁ C'' hd P hPE θ ε hθ0 hθε (by exact_mod_cast hε1) hP Dr hDr hbR i i'
    have h2 : ((‖Dr i ⟨P (coordInField C'' (e i')), hPE _⟩ / P (logScaleInField C'' (e i')) - (1 : Matrix C₁.CoordinateIndex C₁.CoordinateIndex Ω) i i'‖₊ : ℝ≥0) : ℝ)
        ≤ ((c : ℝ≥0) : ℝ) := by
      simp only [coe_nnnorm, c, NNReal.coe_div, Real.coe_toNNReal _ hθ0]; exact this
    exact_mod_cast h2
  rw [hB, one_mul]
  set Jk : Matrix C₁.CoordinateIndex C₁.CoordinateIndex K :=
    of fun i' j => normalizedDerivative hD C'' hd (e i') (coordInField C₁ j) / logScaleInField C₁ j * logScaleInField C'' (e i') with hJk
  have hJm : (of fun i' j => P (normalizedDerivative hD C'' hd (e i') (coordInField C₁ j) / logScaleInField C₁ j * logScaleInField C'' (e i'))) =
      P.toRingHom.mapMatrix Jk := by ext; rfl
  rw [hJm, ← RingHom.map_det]
  have hPJ : ‖P.toRingHom Jk.det‖₊ = ‖((Jk.det : K) : Ω)‖₊ := by
    have h := norm_eq_of_norm_sub_le_mul hθ1 (hP Jk.det)
    show ‖P Jk.det‖₊ = ‖((Jk.det : K) : Ω)‖₊
    exact NNReal.eq (by simpa using h)
  rw [hPJ]
  have hcoe : ((Jk.det : K) : Ω) = det (of fun i j => d (e j) (coordInField C₁ i) / C₁.logScale i)ᵀ := by
    have h1 := RingHom.map_det (K.val : K →+* Ω) Jk
    rw [show ((Jk.det : K) : Ω) = (K.val : K →+* Ω) Jk.det from rfl, h1]
    congr 1
    ext i' j
    simp only [RingHom.mapMatrix_apply, map_apply, transpose_apply, of_apply, hJk]
    show ((normalizedDerivative hD C'' hd (e i') (coordInField C₁ j) / logScaleInField C₁ j * logScaleInField C'' (e i') : K) : Ω) = _
    push_cast
    rw [coe_normalizedDerivative]
    have hn1 : C''.logScale (e i') ≠ 0 := logScale_ne_zero C'' _
    have hn2 : C₁.logScale j ≠ 0 := logScale_ne_zero C₁ _
    show d (e i') (coordInField C₁ j) / C''.logScale (e i') / C₁.logScale j * C''.logScale (e i') = d (e i') (coordInField C₁ j) / C₁.logScale j
    field_simp
  rw [hcoe, det_transpose]
  exact expNegEps_le_valuation_of_isLogJacobian hLE ⟨e, d, coordInField C₁, hd, fun _ => rfl, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations
