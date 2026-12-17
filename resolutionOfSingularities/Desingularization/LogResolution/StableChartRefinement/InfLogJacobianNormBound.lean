import Desingularization.LogResolution.StableChartRefinement.DerivationMatrixNearIdentity
open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

theorem infLogJacobianNorm_le_nnnorm_det (hD : DualDerivationsExistUnique k Ω (normValuation Ω)) {K E : IntermediateField k Ω} (hKE : K ≤ E)
    (C₁ C'' : ValuationChart (normValuation Ω) K) (hLE : C₁.IsDominatedBy C'') {d : C''.CoordinateIndex → Derivation k K Ω} (hd : C''.IsDualDerivations d)
    (P : K →ₐ[k] Ω) (hPE : ∀ f, P f ∈ E) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθε : θ < C''.infLogJacobianNorm)
    (hε1 : C''.infLogJacobianNorm ≤ 1) (hP : ∀ f : K, ‖P f - f‖ ≤ θ * ‖(f : Ω)‖)
    (Dr : C₁.CoordinateIndex → Derivation k E Ω) (hDr : ∀ i (f : K), Dr i ⟨f, hKE f.2⟩ = d (chartIdxEquiv C₁ C'' i) f)
    (hb : ∀ i (g : E), ‖Dr i g‖₊ * C''.infLogJacobianNorm ≤ ‖(g : Ω)‖₊) :
    C₁.infLogJacobianNorm ≤ ‖det (of fun i j => Dr i ⟨P (coordInField C₁ j), hPE _⟩ / P (nuInField C₁ j))‖₊ := by
  set ε : ℝ≥0 := C''.infLogJacobianNorm
  set e := chartIdxEquiv C₁ C''
  have hθ1 : θ < 1 := hθε.trans_le (by exact_mod_cast hε1)
  have hbR : ∀ i (g : E), ‖Dr i g‖ * ε ≤ ‖(g : Ω)‖ := fun i g => by exact_mod_cast hb i g
  rw [derivationMatrix_eq_mul_derivationCoeffMatrix hD C₁ C'' hd P hPE Dr, det_mul, nnnorm_mul]
  set c : ℝ≥0 := θ.toNNReal / ε
  have hεpos : (0 : ℝ≥0) < ε := by
    have : (0 : ℝ) < ε := hθ0.trans_lt hθε
    exact_mod_cast this
  have hc : c < 1 := by
    show θ.toNNReal / ε < 1
    rw [div_lt_one hεpos]
    exact (Real.toNNReal_lt_iff_lt_coe hθ0).2 hθε
  have hB := Desingularization.HenselianFunctions.DualNumberJacobian.nnnorm_det_eq_one_of_near_one (of fun i i' => Dr i ⟨P (coordInField C'' (e i')), hPE _⟩ / P (nuInField C'' (e i'))) c hc fun i i' => by
    have := norm_derivationMatrix_sub_one_le hKE C₁ C'' hd P hPE θ ε hθ0 hθε (by exact_mod_cast hε1) hP Dr hDr hbR i i'
    have h2 : ((‖Dr i ⟨P (coordInField C'' (e i')), hPE _⟩ / P (nuInField C'' (e i')) - (1 : Matrix C₁.CoordinateIndex C₁.CoordinateIndex Ω) i i'‖₊ : ℝ≥0) : ℝ)
        ≤ ((c : ℝ≥0) : ℝ) := by
      simp only [coe_nnnorm, c, NNReal.coe_div, Real.coe_toNNReal _ hθ0]; exact this
    exact_mod_cast h2
  rw [hB, one_mul]
  set Jk : Matrix C₁.CoordinateIndex C₁.CoordinateIndex K :=
    of fun i' j => derivationCoeff hD C'' hd (e i') (coordInField C₁ j) / nuInField C₁ j * nuInField C'' (e i') with hJk
  have hJm : (of fun i' j => P (derivationCoeff hD C'' hd (e i') (coordInField C₁ j) / nuInField C₁ j * nuInField C'' (e i'))) =
      P.toRingHom.mapMatrix Jk := by ext; rfl
  rw [hJm, ← RingHom.map_det]
  have hPJ : ‖P.toRingHom Jk.det‖₊ = ‖((Jk.det : K) : Ω)‖₊ := by
    have h := Desingularization.HenselianFunctions.DualNumberJacobian.norm_eq_of_norm_sub_le_mul hθ1 (hP Jk.det)
    show ‖P Jk.det‖₊ = ‖((Jk.det : K) : Ω)‖₊
    exact NNReal.eq (by simpa using h)
  rw [hPJ]
  have hcoe : ((Jk.det : K) : Ω) = det (of fun i j => d (e j) (coordInField C₁ i) / C₁.logNormalizer i)ᵀ := by
    have h1 := RingHom.map_det (K.val : K →+* Ω) Jk
    rw [show ((Jk.det : K) : Ω) = (K.val : K →+* Ω) Jk.det from rfl, h1]
    congr 1
    ext i' j
    simp only [RingHom.mapMatrix_apply, map_apply, transpose_apply, of_apply, hJk]
    show ((derivationCoeff hD C'' hd (e i') (coordInField C₁ j) / nuInField C₁ j * nuInField C'' (e i') : K) : Ω) = _
    push_cast
    rw [coe_derivationCoeff]
    have hn1 : C''.logNormalizer (e i') ≠ 0 := logNormalizer_ne_zero C'' _
    have hn2 : C₁.logNormalizer j ≠ 0 := logNormalizer_ne_zero C₁ _
    show d (e i') (coordInField C₁ j) / C''.logNormalizer (e i') / C₁.logNormalizer j * C''.logNormalizer (e i') = d (e i') (coordInField C₁ j) / C₁.logNormalizer j
    field_simp
  rw [hcoe, det_transpose]
  exact infLogJacobianNorm_le_of_isLogJacobian hLE ⟨e, d, coordInField C₁, hd, fun _ => rfl, rfl⟩

end Desingularization.LogResolution.PushedBall.DerivationExtension
