import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RootsInUnitBall
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NormOfAlgebraMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoeffsInSubfield
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

section
variable {η : SeminormPoint vk K} {P : K →ₐ[k] Ω} {σ : Type}

def unitBall (hP : IsIsometricEmbedding η P) (ι : boundedAlgebraicSeriesAlgebra η σ →ₐ[k] Ω) : Subalgebra vk.integer (boundedAlgebraicSeriesAlgebra η σ) where
  carrier := {x | ‖ι x‖ ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul, norm_mul] at *
    exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  zero_mem' := by simp
  algebraMap_mem' c := by
    have e : algebraMap vk.integer (boundedAlgebraicSeriesAlgebra η σ) c = algebraMap k (boundedAlgebraicSeriesAlgebra η σ) c.1 := rfl
    have h : vk c.1 ≤ 1 := c.2
    simp only [Set.mem_ofPred_eq]
    rw [e, AlgHom.commutes, hP.norm_algebraMap]; exact_mod_cast h

theorem toFun_eq_one_of_isUnitIn {R₀ : Subalgebra vk.integer K} (hc : η.HasCenter R₀) {f : K} (hu : IsUnitIn R₀ f) : η.v f = 1 :=
  le_antisymm (hc.2 f hu.1).1 (not_lt.1 fun h => ((hc.2 f hu.1).2.1 h) hu)

theorem one_le_gaussNorm_of_hasUnitCoeff (hP : IsIsometricEmbedding η P) {R₀ : Subalgebra vk.integer K} (hc : η.HasCenter R₀) {F : MvPowerSeries σ K}
    (hE : F ∈ boundedAlgebraicSeriesAlgebra η σ) (hU : HasUnitCoeff R₀ F) : 1 ≤ gaussNorm η F := by
  obtain ⟨d, hd⟩ := hU
  exact (toFun_eq_one_of_isUnitIn hc hd).symm.le.trans (le_gaussNorm_of_mem hP hE d)

theorem isIsometricEvaluation_apply_expansion_eq (hR : η.R = ⊤) (hP : IsIsometricEmbedding η P) {R₀ S : Subalgebra vk.integer K} {p : LocalPresentation vk K}
    (hc : η.HasCenter R₀) (hm : NonunitsBoundedAwayFromOne η R₀) (hF : IsFamilyAt η R₀ S p) {b : Fin p.N → Ω}
    {ι₁ ι₂ : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω} (h₁ : IsIsometricEvaluation η P b ι₁) (h₂ : IsIsometricEvaluation η P b ι₂) (f : K) :
    ι₁ ⟨p.τ f, expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩ = ι₂ ⟨p.τ f, expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩ := by
  classical
  obtain ⟨hSR, -, θ, n₀, d₀, G, hθS, hGm, hGc, hGθ, hGU, hn₀, hd₀, hdU, hnon, hrep⟩ := hF.car
  have hSE0 : polynomialSubalgebra S (Fin p.N) ≤ (boundedAlgebraicSeriesAlgebra η (Fin p.N)).restrictScalars vk.integer := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, -, rfl⟩ | ⟨i, rfl⟩)
    · exact C_mem_boundedAlgebraicSeriesAlgebra hR hP f
    · exact X_mem_boundedAlgebraicSeriesAlgebra hR hP i
  have hPolyMemBoundedSeries : ∀ {F : MvPowerSeries (Fin p.N) K}, F ∈ polynomialSubalgebra S (Fin p.N) → F ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N) := fun h => hSE0 h
  let Eqz : Subalgebra vk.integer (MvPowerSeries (Fin p.N) K) :=
    ((AlgHom.equalizer ι₁ ι₂).map (boundedAlgebraicSeriesAlgebra η _).val).restrictScalars vk.integer
  have memEq : ∀ {F} (hF : F ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)), ι₁ ⟨F, hF⟩ = ι₂ ⟨F, hF⟩ → F ∈ Eqz :=
    fun hF h => ⟨⟨_, hF⟩, h, rfl⟩
  have ofEq : ∀ {F} (hF : F ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)), F ∈ Eqz → ι₁ ⟨F, hF⟩ = ι₂ ⟨F, hF⟩ := by
    rintro F hF ⟨x, hx, rfl⟩; exact hx
  have hpS : polynomialSubalgebra S (Fin p.N) ≤ Eqz := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, -, rfl⟩ | ⟨i, rfl⟩)
    · exact memEq (C_mem_boundedAlgebraicSeriesAlgebra hR hP f) (by rw [h₁.1, h₂.1])
    · exact memEq (X_mem_boundedAlgebraicSeriesAlgebra hR hP i) (by rw [h₁.2.1, h₂.2.1])
  have hvS : ∀ s ∈ S, η.v s ≤ 1 := fun s hs => (hc.2 s (hSR hs)).1
  have hpB : ∀ {ι} (_ : IsIsometricEvaluation η P b ι), polynomialSubalgebra S (Fin p.N) ≤ (unitBall hP ι).map ((boundedAlgebraicSeriesAlgebra η _).val.restrictScalars vk.integer) := by
    intro ι hι
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨⟨_, C_mem_boundedAlgebraicSeriesAlgebra hR hP f⟩, ?_, rfl⟩
      show ‖ι _‖ ≤ 1
      rw [hι.1, ← toFun_eq_norm_apply hP]; exact hvS f hf
    · refine ⟨⟨_, X_mem_boundedAlgebraicSeriesAlgebra hR hP i⟩, ?_, rfl⟩
      show ‖ι _‖ ≤ 1
      rw [hι.2.2]
      refine gaussNorm_le fun d => ?_
      rw [coeff_X]; split_ifs
      · rw [toFun_eq_norm_apply hP, map_one, norm_one]
      · rw [toFun_zero]; exact zero_le_one
  have ofBall : ∀ {ι} {F} (hF : F ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)), F ∈ (unitBall hP ι).map ((boundedAlgebraicSeriesAlgebra η _).val.restrictScalars vk.integer) →
      ‖ι ⟨F, hF⟩‖ ≤ 1 := by
    rintro ι F hF ⟨x, hx, rfl⟩; exact hx
  have hθE : θ ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N) := by
    refine Algebra.subset_adjoin ⟨⟨1, fun d => by rw [hR]; trivial, fun d => ?_⟩, G, hGm.ne_zero,
      fun i => polynomialSubalgebra_mono le_top _ (hGc i), hGθ⟩
    rw [radiusPow_one, mul_one]; exact hvS _ (hθS d)
  set θE : boundedAlgebraicSeriesAlgebra η (Fin p.N) := ⟨θ, hθE⟩
  have hθB : ∀ {ι} (_ : IsIsometricEvaluation η P b ι), θE ∈ unitBall hP ι := fun hι => by
    show ‖_‖ ≤ 1; rw [hι.2.2]; exact gaussNorm_le fun d => hvS _ (hθS d)
  have hGl : G ∈ Polynomial.lifts (boundedAlgebraicSeriesAlgebra η (Fin p.N)).val.toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hPolyMemBoundedSeries (hGc n)⟩, rfl⟩
  obtain ⟨q, hq⟩ := Polynomial.mem_lifts _ |>.1 hGl
  have hqc : ∀ n, ((q.coeff n : boundedAlgebraicSeriesAlgebra η (Fin p.N)) : MvPowerSeries (Fin p.N) K) = G.coeff n := by
    intro n; rw [← hq, Polynomial.coeff_map]; rfl
  have hval : ∀ r : Polynomial (boundedAlgebraicSeriesAlgebra η (Fin p.N)),
      ((r.eval θE : boundedAlgebraicSeriesAlgebra η (Fin p.N)) : MvPowerSeries (Fin p.N) K) = (r.map (boundedAlgebraicSeriesAlgebra η _).val.toRingHom).eval θ := by
    intro r; rw [Polynomial.eval_map]; exact (Polynomial.eval₂_hom (boundedAlgebraicSeriesAlgebra η _).val.toRingHom θE).symm
  have hq0 : q.eval θE = 0 := Subtype.val_injective (by rw [hval, hq]; exact hGθ)
  have hqB : ∀ {ι} (hι : IsIsometricEvaluation η P b ι) n, q.coeff n ∈ unitBall hP ι := fun hι n =>
    ofBall (q.coeff n).2 (by rw [hqc n]; exact hpB hι (hGc n))
  have hcq : ∀ n, ι₁ (q.coeff n) = ι₂ (q.coeff n) := fun n =>
    ofEq (q.coeff n).2 (by rw [hqc n]; exact hpS (hGc n))
  set Gi := q.map ι₁.toRingHom
  have hGi2 : q.map ι₂.toRingHom = Gi := Polynomial.ext fun n => by
    simp only [Gi, Polynomial.coeff_map]; exact (hcq n).symm
  have hev : ∀ (ι : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω) (r : Polynomial (boundedAlgebraicSeriesAlgebra η (Fin p.N))),
      (r.map ι.toRingHom).eval (ι θE) = ι (r.eval θE) := fun ι r => by
    rw [Polynomial.eval_map]; exact Polynomial.eval₂_hom ι.toRingHom θE
  have r1 : Gi.eval (ι₁ θE) = 0 := by rw [hev, hq0, map_zero]
  have r2 : Gi.eval (ι₂ θE) = 0 := by rw [← hGi2, hev, hq0, map_zero]
  have hGic : ∀ i, ‖Gi.coeff i‖ ≤ 1 := fun i => by
    simp only [Gi, Polynomial.coeff_map]; exact hqB h₁ i
  have hder : ‖(Polynomial.derivative Gi).eval (ι₁ θE)‖ = 1 := by
    rw [Polynomial.derivative_map, hev]
    have hmem : (Polynomial.derivative q).eval θE ∈ unitBall hP ι₁ :=
      derivative_eval_mem_subalgebra _ (hqB h₁) (hθB h₁)
    refine le_antisymm hmem ?_
    rw [h₁.2.2, hval, ← Polynomial.derivative_map, hq]
    exact one_le_gaussNorm_of_hasUnitCoeff hP hc (by rw [← hq, Polynomial.derivative_map, ← hval]; exact Subtype.property _) hGU
  have hex : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀ := ⟨_, hrep.2.choose_spec.1⟩
  have hpL : ∀ F ∈ polynomialSubalgebra S (Fin p.N), HasCoeffsInFieldOfDefinition vk F := fun F hF =>
    CoeffsInSubfield.coeffsInSubfield_of_mem_adjoin hex (by
      rintro _ (⟨f, -, rfl⟩ | ⟨i, rfl⟩)
      · exact CoeffsInSubfield.coeffsInSubfield_C hex _
      · exact CoeffsInSubfield.coeffsInSubfield_X hex _) hF
  obtain ⟨K₀, hK₀, hK₀c⟩ := CoeffsInSubfield.coeffsInSubfield_sub (CoeffsInSubfield.coeffsInSubfield_mul (hpL d₀ hd₀) hrep.2) (hpL n₀ hn₀)
  obtain ⟨c, hc1, hcb⟩ := hm K₀ hK₀
  set d₀E : boundedAlgebraicSeriesAlgebra η (Fin p.N) := ⟨d₀, hPolyMemBoundedSeries hd₀⟩
  set n₀E : boundedAlgebraicSeriesAlgebra η (Fin p.N) := ⟨n₀, hPolyMemBoundedSeries hn₀⟩
  have hD : ι₁ d₀E = ι₂ d₀E := ofEq _ (hpS hd₀)
  have hN : ι₁ n₀E = ι₂ n₀E := ofEq _ (hpS hn₀)
  have hDn : ‖ι₁ d₀E‖ = 1 := by
    refine le_antisymm (ofBall _ (hpB h₁ hd₀)) ?_
    rw [h₁.2.2]; exact one_le_gaussNorm_of_hasUnitCoeff hP hc (hPolyMemBoundedSeries hd₀) hdU
  have happ : ∀ {ι} (_ : IsIsometricEvaluation η P b ι), ‖ι d₀E * ι θE - ι n₀E‖ ≤ c := by
    intro ι hι
    rw [← map_mul, ← map_sub, hι.2.2]
    exact gaussNorm_le fun d => hcb _ (hnon d) (hK₀c d)
  have hclose : ‖ι₂ θE - ι₁ θE‖ < 1 := by
    have e1 := happ h₁
    have e2 := happ h₂
    rw [← hD, ← hN] at e2
    have : ι₁ d₀E * (ι₂ θE - ι₁ θE) = (ι₁ d₀E * ι₂ θE - ι₁ n₀E) - (ι₁ d₀E * ι₁ θE - ι₁ n₀E) := by ring
    have hn := congrArg norm this
    rw [norm_mul, hDn, one_mul] at hn
    rw [hn]
    have hu := IsUltrametricDist.norm_add_le_max (ι₁ d₀E * ι₂ θE - ι₁ n₀E) (-(ι₁ d₀E * ι₁ θE - ι₁ n₀E))
    rw [← sub_eq_add_neg, norm_neg] at hu
    exact (hu.trans (max_le e2 e1)).trans_lt hc1
  have hθeq : ι₂ θE = ι₁ θE := eq_of_eval_eq_zero_of_norm_sub_lt_one hGic (hθB h₁) r1 r2 hder hclose
  have hθEq : θ ∈ Eqz := memEq hθE hθeq.symm
  have hsup : polynomialSubalgebra S (Fin p.N) ⊔ Algebra.adjoin vk.integer {θ} ≤ Eqz :=
    sup_le hpS (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθEq))
  have hsupE0 : polynomialSubalgebra S (Fin p.N) ⊔ Algebra.adjoin vk.integer {θ} ≤ (boundedAlgebraicSeriesAlgebra η (Fin p.N)).restrictScalars vk.integer :=
    sup_le hSE0 (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθE))
  have hsupE : ∀ {F : MvPowerSeries (Fin p.N) K}, F ∈ polynomialSubalgebra S (Fin p.N) ⊔ Algebra.adjoin vk.integer {θ} → F ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N) :=
    fun h => hsupE0 h
  have hS : ∀ f ∈ S, ι₁ ⟨p.τ f, expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩ = ι₂ ⟨p.τ f, expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩ := by
    intro f hf
    obtain ⟨P₁, hP₁, P₂, hP₂, hU, he⟩ := hrep.1 f hf
    set P₁E : boundedAlgebraicSeriesAlgebra η (Fin p.N) := ⟨P₁, hsupE hP₁⟩
    set P₂E : boundedAlgebraicSeriesAlgebra η (Fin p.N) := ⟨P₂, hsupE hP₂⟩
    have key : ∀ ι : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω, ι P₂E * ι ⟨p.τ f, expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f⟩ = ι P₁E := by
      intro ι; rw [← map_mul]; congr 1; exact Subtype.ext he
    have e1 : ι₁ P₁E = ι₂ P₁E := ofEq _ (hsup hP₁)
    have e2 : ι₁ P₂E = ι₂ P₂E := ofEq _ (hsup hP₂)
    have hne : ι₁ P₂E ≠ 0 := by
      intro h0
      have := one_le_gaussNorm_of_hasUnitCoeff hP hc (hsupE hP₂) hU
      rw [← h₁.2.2 P₂E, h0, norm_zero] at this
      exact absurd this (by norm_num)
    refine mul_left_cancel₀ hne ?_
    rw [key ι₁, e1, ← key ι₂, e2]
  obtain ⟨a, ha, b', hb, hb0, rfl⟩ := hF.frac f
  have keyf : ∀ ι : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω,
      ι ⟨p.τ b', expansion_mem_boundedAlgebraicSeriesAlgebra hR hF b'⟩ * ι ⟨p.τ (a / b'), expansion_mem_boundedAlgebraicSeriesAlgebra hR hF _⟩ = ι ⟨p.τ a, expansion_mem_boundedAlgebraicSeriesAlgebra hR hF a⟩ := by
    intro ι; rw [← map_mul]; congr 1; apply Subtype.ext
    show p.τ b' * p.τ (a / b') = p.τ a
    rw [← map_mul]; congr 1; field_simp
  have hne : ι₁ ⟨p.τ b', expansion_mem_boundedAlgebraicSeriesAlgebra hR hF b'⟩ ≠ 0 := by
    intro h0
    have h1 := le_gaussNorm_of_mem hP (expansion_mem_boundedAlgebraicSeriesAlgebra hR hF b') 0
    rw [show gaussNorm η (p.τ b') = ‖ι₁ ⟨p.τ b', expansion_mem_boundedAlgebraicSeriesAlgebra hR hF b'⟩‖ from (h₁.2.2 ⟨p.τ b', expansion_mem_boundedAlgebraicSeriesAlgebra hR hF b'⟩).symm, h0, norm_zero,
      coeff_zero_eq_constantCoeff_apply, p.id0] at h1
    exact hb0 ((toFun_eq_zero_iff hP).1 (le_antisymm h1 (η.nonneg _)))
  refine mul_left_cancel₀ hne ?_
  rw [keyf ι₁, hS a ha, hS b' hb, keyf ι₂]
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms
