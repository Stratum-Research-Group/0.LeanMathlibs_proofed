import Desingularization.SemistableReduction.PolydiscInvariance.FirstBlockSubstitution
import Desingularization.SemistableReduction.PolydiscInvariance.GaussExtensions
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
universe u

namespace SmallFiberBallsInvariant
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isInvariantUnderPolydisc_of_trivial_valuation (η : Desingularization.LogRegularModels.SeminormPoint k K) (hR : η.R = ⊤) (htriv : ∀ f : K, η.v f = 0 ∨ η.v f = 1) {m e : ℕ}
    (B : SeriesAlgHom k K (Fin m ⊕ Fin e)) : IsInvariantUnderPolydisc η (Sum.elim (fun _ => 0) fun _ => 1) B := by
  intro f _
  refine ⟨fun d => by simp [hR], fun d => ?_⟩
  have hrp : radiusPow (Sum.elim (fun _ => (0 : ℝ)) fun _ => 1) d ≤ 1 := by
    unfold radiusPow
    refine Finset.prod_le_one₀ (fun i _ => pow_nonneg (by cases i <;> simp) _) (fun i _ => ?_)
    exact pow_le_one₀ (by cases i <;> simp) (by cases i <;> simp)
  have hrp0 : 0 ≤ radiusPow (Sum.elim (fun _ => (0 : ℝ)) fun _ => 1) d :=
    radiusPow_nonneg (fun i => by cases i <;> simp) d
  by_cases hf : f = 0
  · subst hf; simp [PointNorm.toFun_zero]
  · have h1 : η.v f = 1 := by
      rcases htriv f with h | h
      · exact absurd ((η.supp f (by simp [hR])).1 h) (fun hu => hu ⟨by simp [hR], hf, by simp [hR]⟩)
      · exact h
    rw [h1]
    have hc : η.v (coeff d (B f)) ≤ 1 := by rcases htriv (coeff d (B f)) with h | h <;> rw [h]; exact zero_le_one
    calc η.v (coeff d (B f)) * radiusPow _ d ≤ 1 * 1 := mul_le_mul hc hrp hrp0 zero_le_one
      _ = 1 := one_mul 1

end SmallFiberBallsInvariant

namespace SmallFiberBallsInvariant
variable {k : Type u} [Field k]

theorem smallFiberBallsInvariant_of_weightedBoundProperties (hWeightedBoundProperties : WeightedBoundProperties k) (hDeformationExtensionProperties : DeformationExtensionProperties k) (hTr : TranscendenceBasisExchange k) (hTay : TaylorMapExtension k) : Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant k := by
  intro K _ _ σ _ η ω m e q v B hR hω hfix hsep hq hind hball
  classical
  haveI := Fintype.ofFinite σ
  by_cases hnt : ∃ f : K, η.v f ≠ 0 ∧ η.v f ≠ 1
  swap
  · refine ⟨1, one_pos, isInvariantUnderPolydisc_of_trivial_valuation η hR (fun f => ?_) B⟩
    push_neg at hnt
    by_cases h : η.v f = 0
    · exact Or.inl h
    · exact Or.inr (hnt f h)
  obtain ⟨A⟩ := nonempty_algClosedValuedExtension hWeightedBoundProperties η hR σ hnt
  obtain ⟨n, c, hc, r, hr, hc0, hcb, hkey⟩ := exists_taylorMapSubst_eq_C_add_X_pow hWeightedBoundProperties η hR A hTr hTay ω hfix hsep v hind
  set Q := ringExpChar A.Ω ^ n with hQ
  have hQ0 : Q ≠ 0 := pow_ne_zero n (expChar_ne_zero A.Ω _)
  have hωb_alg : ∀ c' : k, contractionBounded hWeightedBoundProperties η hR ω hfix (algebraMap k K c') = algebraMap k (boundedSeries hWeightedBoundProperties η hR σ) c' := by
    intro c'; apply Subtype.ext
    rw [coe_contractionBounded, Subalgebra.coe_algebraMap]; exact ω.commutes c'
  let ωL : K →ₐ[k] BoundedFractionField hWeightedBoundProperties η hR σ :=
    { (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ)).comp (contractionBounded hWeightedBoundProperties η hR ω hfix) with
      commutes' := fun c' => by
        show algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) (contractionBounded hWeightedBoundProperties η hR ω hfix (algebraMap k K c')) = _
        rw [hωb_alg, ← IsScalarTower.algebraMap_apply] }
  let φ₁ := (taylorMapSubst hWeightedBoundProperties η hR A c hc).comp ωL
  have hφ₁ : ∀ f, φ₁ f = taylorMapSubst hWeightedBoundProperties η hR A c hc (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) (contractionBounded hWeightedBoundProperties η hR ω hfix f)) :=
    fun f => rfl
  let ιωa : K →ₐ[k] A.Ω :=
    { contractionEmbedding hWeightedBoundProperties η hR A ω hfix with
      commutes' := fun c' => by
        show boundedToExtension hWeightedBoundProperties η hR A (contractionBounded hWeightedBoundProperties η hR ω hfix (algebraMap k K c')) = _
        rw [hωb_alg, boundedToExtension_algebraMap] }
  let mapA : MvPowerSeries (Fin m ⊕ Fin e) K →ₐ[k] MvPowerSeries (Fin m ⊕ Fin e) A.Ω :=
    { MvPowerSeries.map (contractionEmbedding hWeightedBoundProperties η hR A ω hfix) with
      commutes' := fun c' => by
        show MvPowerSeries.map (contractionEmbedding hWeightedBoundProperties η hR A ω hfix) (algebraMap k _ c') = algebraMap k _ c'
        rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, map_C]
        congr 1; exact ιωa.commutes c' }
  set sQ : Fin m ⊕ Fin e → MvPowerSeries (Fin e) A.Ω := Sum.elim (fun _ => 0) (fun j => X j ^ Q) with hsQ
  have hsQ0 : ∀ i, constantCoeff (sQ i) = 0 := by
    intro i; cases i <;> simp [hsQ, zero_pow hQ0]
  have hs : HasSubst sQ := hasSubst_of_constantCoeff_zero hsQ0
  let ψ₁ := ((substAlgHom hs).restrictScalars k).comp (mapA.comp B)
  have hψ₁ : ∀ f, ψ₁ f = subst sQ (MvPowerSeries.map (contractionEmbedding hWeightedBoundProperties η hR A ω hfix) (B f)) := by
    intro f; simp [ψ₁, substAlgHom_apply]; rfl
  have hB := hball.2.2.2.1
  have hBq : ∀ a, B (q a) = C (q a) + X (Sum.inl a) := fun a => by
    have := hB (Sum.inl a); simpa using this
  have hBv : ∀ j, B (v j) = C (v j) + X (Sum.inr j) := fun j => by
    have := hB (Sum.inr j); simpa using this
  have hqb : ∀ a, contractionBounded hWeightedBoundProperties η hR ω hfix (q a) = constBounded (σ := σ) hWeightedBoundProperties η hR (q a) :=
    fun a => Subtype.ext (by rw [coe_contractionBounded, coe_constBounded, hq a])
  have heq : φ₁ = ψ₁ := by
    refine hDeformationExtensionProperties.uniq (Sum.elim q v) φ₁ ψ₁ hball.2.1 (fun f => ?_) (fun i => ?_)
    · rw [hφ₁, constantCoeff_taylorMapSubst hWeightedBoundProperties η hR A c hc hc0, hψ₁, constantCoeff_subst hs hsQ0, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff_apply, hball.1 f]
      rfl
    · rcases i with a | j
      · simp only [Sum.elim_inl]
        rw [hφ₁, hqb, taylorMapSubst_C, hψ₁, hBq a, map_add, map_C, map_X, subst_add hs, subst_C, subst_X hs]
        simp only [hsQ, Sum.elim_inl, add_zero]
        congr 1
        show boundedToExtension hWeightedBoundProperties η hR A (constBounded (σ := σ) hWeightedBoundProperties η hR (q a)) = boundedToExtension hWeightedBoundProperties η hR A (contractionBounded hWeightedBoundProperties η hR ω hfix (q a))
        rw [hqb]
      · simp only [Sum.elim_inr]
        rw [hφ₁, hkey j, hψ₁, hBv j, map_add, map_C, map_X, subst_add hs, subst_C, subst_X hs]
        simp [hsQ]
  have hbd : ∀ f, IsBoundedOnPolydisc A.w (fun _ => r) (ψ₁ f) (η.v f) := by
    intro f
    rw [← heq, hφ₁, ← gaussNorm_apply_of_isDeformation hWeightedBoundProperties η hR ω hω hfix f]
    exact isBoundedOnPolydisc_taylorMapSubst hWeightedBoundProperties η hR A c hc hr.le hc0 hcb (contractionBounded hWeightedBoundProperties η hR ω hfix f)
  refine ⟨r ^ Q, pow_pos hr Q, fun f _ => ⟨fun d => by simp [hR], fun d => ?_⟩⟩
  rw [radiusPow_sumElim_zero]
  by_cases h1 : (splitSum d).1 = 0
  · rw [if_pos h1, one_mul]
    have hd : d = Finsupp.sumFinsuppEquivProdFinsupp.symm (0, (splitSum d).2) := by
      conv_lhs => rw [← Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d]
      show Finsupp.sumFinsuppEquivProdFinsupp.symm (splitSum d) = _
      rw [← h1]
    have h2 := (hbd f).2 (Q • (splitSum d).2)
    rw [hψ₁, coeff_smul_subst_zero_X_pow Q hQ0, coeff_map, ← hd, valuation_contractionEmbedding hWeightedBoundProperties η hR A ω hω hfix, hWeightedBoundProperties.rp_const, map_nsmul,
      smul_eq_mul, pow_mul] at h2
    exact h2
  · rw [if_neg h1, zero_mul, mul_zero]
    exact η.nonneg f

end SmallFiberBallsInvariant
end Desingularization.SemistableReduction.CubeTranslations
