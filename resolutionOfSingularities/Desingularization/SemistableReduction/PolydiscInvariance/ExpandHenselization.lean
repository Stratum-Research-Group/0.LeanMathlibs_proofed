import Desingularization.SemistableReduction.PolydiscInvariance.NewtonIteration
import Desingularization.SemistableReduction.PolydiscInvariance.UnitBallEvaluation
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.Henselization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

theorem map_expand_mem_henselization {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} (hR : η.R = ⊤) (hP : IsIsometricEmbedding η P) {R₀ S : Subalgebra k K} {p : LocalPresentation k K}
    (hc : η.HasCenter R₀) (hm : MaximalIdealNormBounded η R₀) (hF : IsFamilyAt η R₀ S p) (ψ : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω)
    (hψ : ∀ x, ‖ψ x‖ = gaussNorm η x.1) {F : IntermediateField k Ω}
    (hC : ∀ f (h : (C f : MvPowerSeries (Fin p.N) K) ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)), f ∈ S → ψ ⟨_, h⟩ ∈ F)
    (hX : ∀ i (h : (X i : MvPowerSeries (Fin p.N) K) ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)), ψ ⟨_, h⟩ ∈ F) (f : K) :
    ψ ⟨p.τ f, expand_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩ ∈ Desingularization.henselization (normValuation Ω) F := by
  classical
  obtain ⟨hSR, -, θ, n₀, d₀, G, hθS, hGm, hGc, hGθ, hGU, hn₀, hd₀, hdU, hnon, hrep⟩ := hF.car
  have hPolySubalgLeBounded : polynomialSubalgebra S (Fin p.N) ≤ boundedAlgebraicSeriesAlgebra η _ := polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR hP S _
  let Pre : IntermediateField k Ω → Subalgebra k (MvPowerSeries (Fin p.N) K) :=
    fun B => (B.toSubalgebra.comap ψ).map (boundedAlgebraicSeriesAlgebra η _).val
  have memPre : ∀ {B : IntermediateField k Ω} {H} (hH : H ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)), ψ ⟨H, hH⟩ ∈ B → H ∈ Pre B :=
    fun hH h => ⟨⟨_, hH⟩, h, rfl⟩
  have ofPre : ∀ {B : IntermediateField k Ω} {H} (hH : H ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)), H ∈ Pre B → ψ ⟨H, hH⟩ ∈ B := by
    rintro B H hH ⟨x, hx, rfl⟩; exact hx
  have hpS : polynomialSubalgebra S (Fin p.N) ≤ Pre F := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨i, rfl⟩)
    · exact memPre (C_mem_boundedAlgebraicSeriesAlgebra hR hP f) (hC f _ hf)
    · exact memPre (X_mem_boundedAlgebraicSeriesAlgebra hR hP i) (hX i _)
  have hvS : ∀ s ∈ S, η.v s ≤ 1 := fun s hs => (hc.2 s (hSR hs)).1
  have hpB : polynomialSubalgebra S (Fin p.N) ≤ (unitBall hP ψ).map (boundedAlgebraicSeriesAlgebra η _).val := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨⟨_, C_mem_boundedAlgebraicSeriesAlgebra hR hP f⟩, ?_, rfl⟩
      show ‖ψ _‖ ≤ 1
      rw [hψ]
      refine gaussNorm_le fun d => ?_
      rw [coeff_C]; split_ifs
      · exact hvS f hf
      · rw [toFun_zero]; exact zero_le_one
    · refine ⟨⟨_, X_mem_boundedAlgebraicSeriesAlgebra hR hP i⟩, ?_, rfl⟩
      show ‖ψ _‖ ≤ 1
      rw [hψ]
      refine gaussNorm_le fun d => ?_
      rw [coeff_X]; split_ifs
      · rw [toFun_eq_norm hP, map_one, norm_one]
      · rw [toFun_zero]; exact zero_le_one
  have ofBall : ∀ {H} (hH : H ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)), H ∈ (unitBall hP ψ).map (boundedAlgebraicSeriesAlgebra η _).val → ‖ψ ⟨H, hH⟩‖ ≤ 1 := by
    rintro H hH ⟨x, hx, rfl⟩; exact hx
  have hθE : θ ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N) := by
    refine Algebra.subset_adjoin ⟨⟨1, fun d => by rw [hR]; trivial, fun d => ?_⟩, G, hGm.ne_zero,
      fun i => polynomialSubalgebra_mono le_top _ (hGc i), hGθ⟩
    rw [radiusPow_one, mul_one]; exact hvS _ (hθS d)
  set θE : boundedAlgebraicSeriesAlgebra η (Fin p.N) := ⟨θ, hθE⟩
  have hθB : θE ∈ unitBall hP ψ := by
    show ‖_‖ ≤ 1; rw [hψ]; exact gaussNorm_le fun d => hvS _ (hθS d)
  have hGl : G ∈ Polynomial.lifts (boundedAlgebraicSeriesAlgebra η (Fin p.N)).val.toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hPolySubalgLeBounded (hGc n)⟩, rfl⟩
  obtain ⟨q, hq⟩ := Polynomial.mem_lifts _ |>.1 hGl
  have hqc : ∀ n, ((q.coeff n : boundedAlgebraicSeriesAlgebra η (Fin p.N)) : MvPowerSeries (Fin p.N) K) = G.coeff n := by
    intro n; rw [← hq, Polynomial.coeff_map]; rfl
  have hval : ∀ r : Polynomial (boundedAlgebraicSeriesAlgebra η (Fin p.N)),
      ((r.eval θE : boundedAlgebraicSeriesAlgebra η (Fin p.N)) : MvPowerSeries (Fin p.N) K) = (r.map (boundedAlgebraicSeriesAlgebra η _).val.toRingHom).eval θ := by
    intro r; rw [Polynomial.eval_map]; exact (Polynomial.eval₂_hom (boundedAlgebraicSeriesAlgebra η _).val.toRingHom θE).symm
  have hq0 : q.eval θE = 0 := Subtype.val_injective (by rw [hval, hq]; exact hGθ)
  have hqB : ∀ n, q.coeff n ∈ unitBall hP ψ := fun n =>
    ofBall (q.coeff n).2 (by rw [hqc n]; exact hpB (hGc n))
  set Gi := q.map ψ.toRingHom
  have hev : ∀ r : Polynomial (boundedAlgebraicSeriesAlgebra η (Fin p.N)), (r.map ψ.toRingHom).eval (ψ θE) = ψ (r.eval θE) :=
    fun r => by rw [Polynomial.eval_map]; exact Polynomial.eval₂_hom ψ.toRingHom θE
  have r1 : Gi.eval (ψ θE) = 0 := by rw [hev, hq0, map_zero]
  have hGic : ∀ i, ‖Gi.coeff i‖ ≤ 1 := fun i => by
    simp only [Gi, Polynomial.coeff_map]; exact hqB i
  have hGiF : ∀ i, Gi.coeff i ∈ F := fun i => by
    simp only [Gi, Polynomial.coeff_map]
    exact ofPre (q.coeff i).2 (by rw [hqc i]; exact hpS (hGc i))
  have hder : ‖(Polynomial.derivative Gi).eval (ψ θE)‖ = 1 := by
    rw [Polynomial.derivative_map, hev]
    have hmem : (Polynomial.derivative q).eval θE ∈ unitBall hP ψ :=
      derivative_eval_mem_subalgebra _ hqB hθB
    refine le_antisymm hmem ?_
    rw [hψ, hval, ← Polynomial.derivative_map, hq]
    exact one_le_gaussNorm_of_hasUnitCoeff hP hc (by rw [← hq, Polynomial.derivative_map, ← hval]; exact Subtype.property _) hGU
  obtain ⟨c, hc1, hcb⟩ := hm
  set d₀E : boundedAlgebraicSeriesAlgebra η (Fin p.N) := ⟨d₀, hPolySubalgLeBounded hd₀⟩
  set n₀E : boundedAlgebraicSeriesAlgebra η (Fin p.N) := ⟨n₀, hPolySubalgLeBounded hn₀⟩
  have hDn : ‖ψ d₀E‖ = 1 := by
    refine le_antisymm (ofBall _ (hpB hd₀)) ?_
    rw [hψ]; exact one_le_gaussNorm_of_hasUnitCoeff hP hc (hPolySubalgLeBounded hd₀) hdU
  have hD0 : ψ d₀E ≠ 0 := by intro h; rw [h, norm_zero] at hDn; exact zero_ne_one hDn
  have happ : ‖ψ d₀E * ψ θE - ψ n₀E‖ ≤ c := by
    rw [← map_mul, ← map_sub, hψ]
    exact gaussNorm_le fun d => hcb _ (hnon d)
  have hx₀ : ψ n₀E / ψ d₀E ∈ F := div_mem (ofPre _ (hpS hn₀)) (ofPre _ (hpS hd₀))
  have hclose : ‖ψ n₀E / ψ d₀E - ψ θE‖ < 1 := by
    have e : ψ n₀E / ψ d₀E - ψ θE = -(ψ d₀E * ψ θE - ψ n₀E) / ψ d₀E := by field_simp; ring
    rw [e, norm_div, norm_neg, hDn, div_one]; exact happ.trans_lt hc1
  have hθH : ψ θE ∈ Henselization.henselization F :=
    mem_henselization.2 (root_mem_henselization hGiF hGic hθB r1 hder hx₀ hclose)
  have hPre : Pre F ≤ Pre (Henselization.henselization F) := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, le_henselization F hx, rfl⟩
  have hsup : polynomialSubalgebra S (Fin p.N) ⊔ Algebra.adjoin k {θ} ≤ Pre (Henselization.henselization F) :=
    sup_le (hpS.trans hPre) (Algebra.adjoin_le (Set.singleton_subset_iff.2 (memPre hθE hθH)))
  have hsupE : polynomialSubalgebra S (Fin p.N) ⊔ Algebra.adjoin k {θ} ≤ boundedAlgebraicSeriesAlgebra η _ :=
    sup_le hPolySubalgLeBounded (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθE))
  have hS : ∀ f ∈ S, ψ ⟨p.τ f, expand_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩ ∈ Henselization.henselization F := by
    intro f hf
    obtain ⟨P₁, hP₁, P₂, hP₂, hU, he⟩ := hrep f hf
    set P₁E : boundedAlgebraicSeriesAlgebra η (Fin p.N) := ⟨P₁, hsupE hP₁⟩
    set P₂E : boundedAlgebraicSeriesAlgebra η (Fin p.N) := ⟨P₂, hsupE hP₂⟩
    have key : ψ P₂E * ψ ⟨p.τ f, expand_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩ = ψ P₁E := by
      rw [← map_mul]; congr 1; exact Subtype.ext he
    have hne : ψ P₂E ≠ 0 := by
      intro h0
      have := one_le_gaussNorm_of_hasUnitCoeff hP hc (hsupE hP₂) hU
      rw [← hψ P₂E, h0, norm_zero] at this
      exact absurd this (by norm_num)
    have : ψ ⟨p.τ f, expand_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩ = ψ P₁E / ψ P₂E := by
      rw [← key]; field_simp
    rw [this]
    exact div_mem (ofPre _ (hsup hP₁)) (ofPre _ (hsup hP₂))
  refine mem_henselization.1 ?_
  obtain ⟨a, ha, b', hb, hb0, rfl⟩ := hF.frac f
  have keyf : ψ ⟨p.τ b', expand_mem_boundedAlgebraicSeriesAlgebra hR hF b'⟩ * ψ ⟨p.τ (a / b'), expand_mem_boundedAlgebraicSeriesAlgebra hR hF _⟩ = ψ ⟨p.τ a, expand_mem_boundedAlgebraicSeriesAlgebra hR hF a⟩ := by
    rw [← map_mul]; congr 1; apply Subtype.ext
    show p.τ b' * p.τ (a / b') = p.τ a
    rw [← map_mul]; congr 1; field_simp
  have hne : ψ ⟨p.τ b', expand_mem_boundedAlgebraicSeriesAlgebra hR hF b'⟩ ≠ 0 := by
    intro h0
    have h1 := le_gaussNorm_of_mem hP (expand_mem_boundedAlgebraicSeriesAlgebra hR hF b') 0
    rw [show gaussNorm η (p.τ b') = ‖ψ ⟨p.τ b', expand_mem_boundedAlgebraicSeriesAlgebra hR hF b'⟩‖ from (hψ ⟨p.τ b', expand_mem_boundedAlgebraicSeriesAlgebra hR hF b'⟩).symm, h0, norm_zero,
      coeff_zero_eq_constantCoeff_apply, p.id0] at h1
    exact hb0 ((toFun_eq_zero_iff hP).1 (le_antisymm h1 (η.nonneg _)))
  have : ψ ⟨p.τ (a / b'), expand_mem_boundedAlgebraicSeriesAlgebra hR hF _⟩ = ψ ⟨p.τ a, expand_mem_boundedAlgebraicSeriesAlgebra hR hF a⟩ / ψ ⟨p.τ b', expand_mem_boundedAlgebraicSeriesAlgebra hR hF b'⟩ := by
    rw [← keyf]; field_simp
  rw [this]
  exact div_mem (hS a ha) (hS b' hb)

end Desingularization.SemistableReduction.CubeTranslations.Henselization
