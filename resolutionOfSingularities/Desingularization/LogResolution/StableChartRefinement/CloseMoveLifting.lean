import Desingularization.LogResolution.StableChartRefinement.LogNormalizer
import Desingularization.LogResolution.StableChartRefinement.MonomialDenominators
import Desingularization.LogResolution.StableChartRefinement.MovedGround.GaussTupleExtension
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem nnnorm_eq_of_norm_eq {x y : Ω} (h : ‖x‖ = ‖y‖) : ‖x‖₊ = ‖y‖₊ := by
  rw [← NNReal.coe_inj, coe_nnnorm, coe_nnnorm]; exact h

theorem liftsCloseMoves_of_jacobian_det_bound [CompleteSpace Ω] (Z : GaussExtension Y) (hB : PushedBallLemmaOfMemAt p K a FF ℓA)
    (e : X.C₁.CoordinateIndex ⊕ Fin (Z.m + 1) ≃ Z.R₁.CoordinateIndex) (d : Z.R₁.CoordinateIndex → Derivation k Z.Qb.fieldRange Ω)
    (τ ν : X.C₁.CoordinateIndex ⊕ Fin (Z.m + 1) → Z.Qb.fieldRange) (hdual : Z.R₁.IsDualDerivations d)
    (hτ : ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = X.C₁.coords i → (τ (Sum.inl i) : Ω) = Z.Qb f)
    (hν : ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = X.C₁.logNormalizer i → (ν (Sum.inl i) : Ω) = Z.Qb f)
    (hτν : ∀ j, (τ (Sum.inr j) : Ω) = (Fin.cons Y.u Z.b : Fin (Z.m + 1) → Ω) j ∧
      (ν (Sum.inr j) : Ω) = (Fin.cons Y.u Z.b : Fin (Z.m + 1) → Ω) j)
    (hE : X.C₁.infLogJacobianNorm ≤ ‖Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω))‖₊)
    (hJmem : Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)) ∈ Z.R₁.R)
    (hJmono : Z.R₁.IsMonomial (Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)))) : Z.LiftsCloseMoves := by
  classical
  intro π Q₀ Q₁ hπ hU hC
  rw [X.close_def] at hC
  obtain ⟨⟨θC, hθC, hC1⟩, hC2, hC3⟩ := hC
  set Jv := Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)) with hJv
  let J : Z.R₁.R := ⟨Jv, hJmem⟩
  let ιR := Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z.R₁ a)
  let ιC := Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin X.C₁ a)
  let P : Z.R₁.R →ₐ[k] Ω := π.comp ιR
  have hP : IsCentredPoint Z.R₁.R Z.R₁.x P := ⟨fun f => hπ.1 (ιR f), fun i f hf => hπ.2 i (ιR f) hf⟩
  let πC : X.C₁.R →ₐ[k] Ω := Q₁.comp ιC
  let ζ : Fin (Z.m + 1) → Ω := fun j =>
    if h : (Fin.cons Y.u Z.b : Fin (Z.m + 1) → Ω) j ∈ Z.R₁.R then P ⟨_, h⟩ else 0
  have hPJ : ‖P J‖₊ = ‖Jv‖₊ := nnnorm_eq_of_norm_eq (norm_point_eq_of_isMonomial le_rfl P hP J hJmono)
  have hPJle : ‖P J‖₊ ≤ 1 := by
    have := (hP.1 J).1; rw [← coe_nnnorm] at this; exact_mod_cast this
  have hδ : X.θ < ‖P J‖₊ ^ 2 := by
    have hE1 : X.C₁.infLogJacobianNorm ≤ 1 := hE.trans (nnnorm_le_one_of_mem_centerRing Z.R₁ hJmem)
    calc X.θ < X.C₁.infLogJacobianNorm ^ 4 := X.θ_lt
      _ ≤ X.C₁.infLogJacobianNorm ^ 2 := pow_le_pow_of_le_one zero_le hE1 (by norm_num)
      _ ≤ ‖Jv‖₊ ^ 2 := pow_le_pow_left₀ zero_le hE 2
      _ = ‖P J‖₊ ^ 2 := by rw [hPJ]
  have hR : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → Z.Qb f ∈ Z.R₁.R :=
    fun f hf => (Z.above f (firstChart_centerRing_le_thirdChart X hf)).1
  have hmonoC : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → X.C₁.IsMonomial f → Z.R₁.IsMonomial (Z.Qb f) :=
    fun f hf hm => (Z.above f (firstChart_centerRing_le_thirdChart X hf)).2.2 (isMonomial_thirdChart_of_firstChart X hm)
  have hnear : ∃ θu : ℝ, θu < 1 ∧ ∀ (f : X.C₁.R) (g : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (g' : Z.R₁.R), (g : Ω) = f →
      (g' : Ω) = Z.Qb g → ‖πC f - P g'‖ ≤ θu := by
    refine ⟨θC, hθC, fun f g g' hg hg' => ?_⟩
    have h1 := hU.1 g (ιC f) (ιR g') (by rw [hg]; exact f.2) hg hg'
    show ‖Q₁ (ιC f) - π (ιR g')‖ ≤ θC
    rw [← h1]; exact hC1 _
  have ht : ∀ i (f : X.C₁.R) (n : X.C₁.R) (g g' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (G G' : Z.R₁.R),
      (f : Ω) = X.C₁.coords i → (n : Ω) = X.C₁.logNormalizer i → (g : Ω) = f → (g' : Ω) = n → (G : Ω) = Z.Qb g →
      (G' : Ω) = Z.Qb g' → ‖πC f - P G‖₊ ≤ X.θ * ‖P G'‖₊ := by
    intro i f n g g' G G' hf hn hg hg' hG hG'
    have h1 := hU.1 g (ιC f) (ιR G) (by rw [hg]; exact f.2) hg hG
    have hm : Z.R₁.IsMonomial (G' : Ω) := by
      rw [hG']; exact hmonoC g' (by rw [hg']; exact n.2) (by rw [hg', hn]; exact isMonomial_logNormalizer _ i)
    have h2 := norm_point_eq_of_isMonomial le_rfl P hP G' hm
    rw [hG', norm_extendedPoint_logNormalizer Z i g' (hg'.trans hn)] at h2
    have h2' : ‖π (ιR G')‖₊ = ‖X.C₁.logNormalizer i‖₊ := nnnorm_eq_of_norm_eq h2
    show ‖Q₁ (ιC f) - π (ιR G)‖₊ ≤ X.θ * ‖π (ιR G')‖₊
    rw [← h1, h2']
    exact hC2 i (ιC f) hf
  have hζ : ∀ j (G : Z.R₁.R), (G : Ω) = (Fin.cons Y.u Z.b : Fin (Z.m + 1) → Ω) j →
      ‖ζ j - P G‖₊ ≤ X.θ * ‖P G‖₊ := by
    intro j G hG
    have hmem : (Fin.cons Y.u Z.b : Fin (Z.m + 1) → Ω) j ∈ Z.R₁.R := hG ▸ G.2
    have e : ζ j = P G := by
      show (if h : (Fin.cons Y.u Z.b : Fin (Z.m + 1) → Ω) j ∈ Z.R₁.R then P ⟨_, h⟩ else 0) = P G
      rw [dif_pos hmem]; exact congrArg P (Subtype.ext hG.symm)
    rw [e, sub_self, nnnorm_zero]; exact zero_le
  obtain ⟨P', hP'1, hP'2, ⟨θP, hθP, hP'3⟩, hP'4⟩ := hB X (toParameterData Y) Z.m Z.b Z.Qb Z.R₁ hR e d τ ν hdual hτ hν hτν hmonoC
    Z.mono.1 Z.mono.2 (mem_centerRing_of_hasMonomialDenominators Z.Qb (extension_apply_eq_of_apply_eq Y.Q Z.Qb Y.Q_u Z.Qb_Q) Z.Qb_b Z.den).1
    (mem_centerRing_of_hasMonomialDenominators Z.Qb (extension_apply_eq_of_apply_eq Y.Q Z.Qb Y.Q_u Z.Qb_Q) Z.Qb_b Z.den).2 J rfl P hP πC ζ X.θ hnear ht hζ hδ
  obtain ⟨π', hπ'R, hπ'a, hπ'near⟩ := exists_algHom_extension_of_isGaussTuple Z.R₁ (isGaussTuple_extendedPoint_fieldRange Z) π (fun f => (hπ.1 f).1) P' θP hθP (fun f => hP'3 f)
  refine ⟨π', ⟨⟨θP, hθP, hπ'near⟩, fun i f hf => ?_⟩, ⟨fun f f₀ f₁ hfC hf₀ hf₁ => ?_, fun i f₀ f₁ h₀ h₁ => ?_⟩, fun f hf => ?_⟩
  · let fR : Z.R₁.R := ⟨Z.R₁.x i, (Z.R₁.x_mem i).1⟩
    have ef : f = ιR fR := Subtype.ext hf
    rw [ef, hπ'R fR]
    have h4 := hP'4 (Sum.inl i) fR fR rfl rfl
    have hPx : ‖P fR‖₊ = ‖Z.R₁.x i‖₊ := nnnorm_eq_of_norm_eq (hP.2 i fR rfl)
    have hx0 : 0 < ‖P fR‖₊ := by rw [hPx]; exact nnnorm_pos.2 (monomialCoords_ne_zero _ i)
    have hθc : X.θ < ‖P J‖₊ := hδ.trans_le (pow_le_of_le_one zero_le hPJle (by norm_num))
    have h5 : ‖P' fR - P fR‖₊ * ‖P J‖₊ < ‖P fR‖₊ * ‖P J‖₊ :=
      h4.trans_lt (by rw [mul_comm (‖P fR‖₊)]; exact mul_lt_mul_of_pos_right hθc hx0)
    have h6 := lt_of_mul_lt_mul_right h5 zero_le
    show ‖P' fR - P fR‖ < ‖P fR‖
    exact_mod_cast h6
  · let fC : X.C₁.R := ⟨f, hfC⟩
    let G : Z.R₁.R := ⟨Z.Qb f, hR f hfC⟩
    have e1 : f₁ = ιR G := Subtype.ext hf₁
    have e0 : f₀ = ιC fC := Subtype.ext hf₀.symm
    rw [e0, e1, hπ'R G, hP'1 fC f G rfl rfl]
    rfl
  · rw [hπ'a i f₁ h₁, ← hU.2 i f₀ f₁ h₀ h₁, hC3 i f₀ h₀]
  · have hL : (f : Ω) ∈ Z.Qb.fieldRange := by
      rcases hf with h | ⟨i, h⟩
      · rw [h]; exact gaussVariable_mem_extendedPoint_fieldRange Z
      · rw [h]; exact gaussVars_mem_extendedPoint_fieldRange Z i
    have hfR := mem_centerRing_of_mem_field Z.R₁ (isGaussTuple_extendedPoint_fieldRange Z) f hL
    let G : Z.R₁.R := ⟨f, hfR⟩
    obtain ⟨j, hj⟩ : ∃ j, (f : Ω) = (Fin.cons Y.u Z.b : Fin (Z.m + 1) → Ω) j := by
      rcases hf with h | ⟨i, h⟩
      · exact ⟨0, by simp [h]⟩
      · exact ⟨i.succ, by simp [h]⟩
    show π' (ιR G) = π (ιR G)
    rw [hπ'R G, hP'2 j G hj]
    have hmem : (Fin.cons Y.u Z.b : Fin (Z.m + 1) → Ω) j ∈ Z.R₁.R := hj ▸ hfR
    show (if h : (Fin.cons Y.u Z.b : Fin (Z.m + 1) → Ω) j ∈ Z.R₁.R then P ⟨_, h⟩ else 0) = P G
    rw [dif_pos hmem]; exact congrArg P (Subtype.ext hj.symm)

end MonomialElements
end Desingularization.LogResolution.PushedBall
