import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TwistedCoefficients
open Set

open MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

section
variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (RealHahnSeriesField κ)] {N : ℕ}

theorem coeff_zero_eval₂ {Q : K →ₐ[k] RealHahnSeriesField κ} {a : Fin N → RealHahnSeriesField κ} (ha : ∀ j, ‖a j‖ ≤ 1)
    {f : MvPolynomial (Fin N) K} (hf : ∀ m, ‖Q (f.coeff m)‖ ≤ 1) :
    (eval₂ (Q : K →+* RealHahnSeriesField κ) a f).coeff 0 =
      ∑ m ∈ f.support, (Q (f.coeff m)).coeff 0 * ∏ i, (a i).coeff 0 ^ m i := by
  have h := congrArg residueMap (show (⟨eval₂ (Q : K →+* RealHahnSeriesField κ) a f, norm_eval₂_le ha zero_le_one hf⟩ : integerSubring κ) =
      ∑ m ∈ f.support, (⟨Q (f.coeff m), hf m⟩ : integerSubring κ) * ∏ i, (⟨a i, ha i⟩ : integerSubring κ) ^ m i from
    Subtype.ext (by simp [eval₂_eq_sum]))
  simp only [map_sum, map_mul, map_prod, map_pow] at h
  exact h

end

section
variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ] {N : ℕ}

theorem aeval_sum_monomial {L : IntermediateField k κ} (x : Fin N → κ) (s : Finset (Fin N →₀ ℕ))
    (c : (Fin N →₀ ℕ) → L) :
    aeval x (∑ m ∈ s, monomial m (c m) : MvPolynomial (Fin N) L) =
      ∑ m ∈ s, (c m : κ) * ∏ i, x i ^ m i := by
  simp [aeval_monomial, Finsupp.prod_fintype]

end

section
variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (RealHahnSeriesField κ)] {N : ℕ}
variable {E : Type*} [NormedField E] [Algebra k E] {v : AbsoluteValue K ℝ}

noncomputable def signedAutomorphism (T : GaussPointFamily k E v N) (b : Bool) : E ≃ₐ[k] E := if b then T.Φ else T.Φ.symm

theorem norm_signedAutomorphism (T : GaussPointFamily k E v N) (b : Bool) (x : E) : ‖signedAutomorphism T b x‖ = ‖x‖ := by
  cases b
  · change ‖T.Φ.symm x‖ = _
    rw [← T.norm_Φ, AlgEquiv.apply_symm_apply]
  · exact T.norm_Φ x

theorem signedAutomorphism_gaussPoint (T : GaussPointFamily k E v N) (b : Bool) (i : Fin N) : signedAutomorphism T b (T.a i) = T.a i := by
  cases b
  · exact T.Φ.symm_apply_eq.2 (T.Φ_a i).symm
  · exact T.Φ_a i

theorem signedAutomorphism_not (T : GaussPointFamily k E v N) (b : Bool) (x : E) : signedAutomorphism T b (signedAutomorphism T (!b) x) = x := by
  cases b
  · exact T.Φ.symm_apply_apply x
  · exact T.Φ.apply_symm_apply x

variable {T : GaussPointFamily k E v N} {b : Bool} {a' : Fin N → RealHahnSeriesField κ} {Q Q' : K →ₐ[k] RealHahnSeriesField κ}

theorem mem_pointsOverValuation_of_isMove (h : T.IsMove b a' Q Q') : Q' ∈ pointsOverValuation k κ v := fun f => by
  obtain ⟨j, h1, -, -, h4⟩ := h
  rw [h4, h1]
  exact (norm_signedAutomorphism T b _).trans (T.norm_ι f)

theorem isMove_symm (h : T.IsMove b a' Q Q') : T.IsMove (!b) a' Q' Q := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  refine ⟨j.comp (signedAutomorphism T b : E →ₐ[k] E), fun x => (h1 _).trans (norm_signedAutomorphism T b x),
    fun f => (h4 f).symm, fun i => (congrArg j (signedAutomorphism_gaussPoint T b i)).trans (h3 i), fun f => ?_⟩
  exact ((congrArg j (signedAutomorphism_not T b _)).trans (h2 f)).symm

theorem isGaussPoint_of_isMove (h : T.IsMove b a' Q Q') : IsGaussPoint Q a' := by
  obtain ⟨j, h1, h2, h3, -⟩ := h
  have := isGaussPoint_comp h1 T.gauss
  rwa [show j.comp T.ι = Q from AlgHom.ext h2, funext h3] at this

theorem isMove_comp (h : T.IsMove b a' Q Q') (g : isometries k (RealHahnSeriesField κ)) :
    T.IsMove b (fun i => (g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (a' i))
      (((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp Q)
      (((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp Q') := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  exact ⟨((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp j,
    fun x => (isometries.norm_apply g (j x)).trans (h1 x), fun f => congrArg g.1 (h2 f),
    fun i => congrArg g.1 (h3 i), fun f => congrArg g.1 (h4 f)⟩

theorem exists_isMove [IsUltrametricDist E] (T : GaussPointFamily k E v N) (b : Bool) (hQ : Q ∈ pointsOverValuation k κ v)
    (h : IsGaussPoint Q a') : ∃ Q', T.IsMove b a' Q Q' := by
  obtain ⟨j, h1, h2, h3⟩ := exists_isometric_algHom_of_isGaussPoint T hQ h
  exact ⟨j.comp ((signedAutomorphism T b : E →ₐ[k] E).comp T.ι), j, h1, h2, h3, fun _ => rfl⟩

theorem isNear_of_isMove {a'' : Fin N → RealHahnSeriesField κ} {P P' : K →ₐ[k] RealHahnSeriesField κ} (h : T.IsMove b a' Q Q')
    (h' : T.IsMove b a'' P P') (hn : IsNear Q P) (ha : ∀ i, (a'' i).coeff 0 = (a' i).coeff 0) :
    IsNear Q' P' := by
  have g1 := (isGaussPoint_of_isMove h).1
  have g2 := (isGaussPoint_of_isMove h').1
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  obtain ⟨j', h1', h2', h3', h4'⟩ := h'
  obtain ⟨θ, hθ, hn⟩ := hn
  have hlt : ‖a'' - a'‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => norm_sub_lt_one_of_coeff_zero_eq (g2 i) (g1 i) (ha i)
  refine ⟨max θ ‖a'' - a'‖, max_lt hθ hlt, fun f => ?_⟩
  rw [h4, h4', h1]
  refine norm_sub_le_of_norm_sub_le_on_generators T h1 h1' (le_max_of_le_right (norm_nonneg _)) (fun f => ?_) (fun i => ?_) _
  · rw [← h1 (T.ι f), h2, h2']
    exact (hn f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [h3, h3']
    exact le_max_of_le_right (norm_le_pi_norm (a'' - a') i)

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
