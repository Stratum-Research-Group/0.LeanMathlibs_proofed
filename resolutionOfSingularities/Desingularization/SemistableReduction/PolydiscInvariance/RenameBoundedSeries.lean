import Desingularization.SemistableReduction.PolydiscInvariance.BoundedCoeffs
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

theorem toFun_zero (η : Desingularization.LogRegularModels.SeminormPoint k K) : η.v 0 = 0 := (η.supp 0 (zero_mem _)).2 (fun h => h.2.1 rfl)

section
variable {η : Desingularization.LogRegularModels.SeminormPoint k K}

theorem isAlgebraic_expand {R₀ S : Subalgebra k K} {p : LocalPresentation k K} (hF : IsFamilyAt η R₀ S p) (f : K) :
    IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N)) (p.τ f) := by
  classical
  have : IsDomain (MvPowerSeries (Fin p.N) K) := NoZeroDivisors.to_isDomain _
  set A := polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N)
  obtain ⟨-, -, θ, n₀, d₀, G, -, hGm, hGc, hGθ, -, -, -, -, -, hrep⟩ := hF.car
  have hGl : G ∈ Polynomial.lifts (algebraMap A (MvPowerSeries (Fin p.N) K)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n; exact ⟨⟨_, polynomialSubalgebra_mono le_top _ (hGc n)⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hGl hGm
  have hθ : IsIntegral A θ := ⟨q, hqm, by rw [← Polynomial.eval_map, hq]; exact hGθ⟩
  let I : Subalgebra k (MvPowerSeries (Fin p.N) K) :=
    (integralClosure A (MvPowerSeries (Fin p.N) K)).restrictScalars k
  have hI : polynomialSubalgebra S (Fin p.N) ⊔ Algebra.adjoin k {θ} ≤ I := by
    refine sup_le (fun x hx => ?_) (Algebra.adjoin_le (Set.singleton_subset_iff.2 (by exact hθ)))
    exact isIntegral_algebraMap (x := (⟨x, polynomialSubalgebra_mono le_top _ hx⟩ : A))
  have hS : ∀ f ∈ S, IsAlgebraic A (p.τ f) := by
    intro f hf
    obtain ⟨P₁, h₁, P₂, h₂, ⟨d, hd⟩, he⟩ := hrep f hf
    have hne : P₂ ≠ 0 := fun h0 => hd.2.1 (by rw [h0, map_zero])
    refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hne) (IsIntegral.isAlgebraic (hI h₂)) ?_
    rw [he]; exact IsIntegral.isAlgebraic (hI h₁)
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF.frac f
  have hτb : p.τ b ≠ 0 := fun h0 => hb0 (by rw [← p.id0 b, h0, map_zero])
  refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hτb) (hS b hb) ?_
  have hab : b * (a / b) = a := by field_simp
  rw [← map_mul, hab]; exact hS a ha

theorem expand_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) {R₀ S : Subalgebra k K} {p : LocalPresentation k K} (hF : IsFamilyAt η R₀ S p) (f : K) :
    p.τ f ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N) :=
  Algebra.subset_adjoin (mem_boundedAlgebraicSeries_of_isBoundedOnPolydisc (hF.fixes_valuation f (by rw [hR]; trivial)) (isAlgebraic_expand hF f))

section
variable {σ σ' : Type} (e : σ ↪ σ')

theorem coeff_rename_eq_zero_or_exists (F : MvPowerSeries σ K) (x : σ' →₀ ℕ) :
    coeff x (rename e F) = 0 ∨ ∃ d, coeff x (rename e F) = coeff d F := by
  classical
  by_cases h : x ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨d, rfl⟩ := h
    right; refine ⟨d, ?_⟩
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename]
  · left; exact coeff_rename_eq_zero _ _ h

theorem boundedCoeffs_rename {F : MvPowerSeries σ K} (hb : BoundedCoeffs η F) : BoundedCoeffs η (rename e F) := by
  obtain ⟨t, ht0, ht⟩ := hb
  refine ⟨t, ht0, fun x => ?_⟩
  rcases coeff_rename_eq_zero_or_exists e F x with h | ⟨d, h⟩
  · rw [h, toFun_zero]; exact ht0
  · rw [h]; exact ht d

theorem gaussNorm_rename {F : MvPowerSeries σ K} (hb : BoundedCoeffs η F) : gaussNorm η (rename e F) = gaussNorm η F := by
  refine le_antisymm (gaussNorm_le fun x => ?_) (gaussNorm_le fun d => ?_)
  · rcases coeff_rename_eq_zero_or_exists e F x with h | ⟨d, h⟩
    · rw [h, toFun_zero]; exact gaussNorm_nonneg F
    · rw [h]; exact le_gaussNorm hb d
  · rw [← coeff_embDomain_rename e F d]
    exact le_gaussNorm (boundedCoeffs_rename e hb) _

theorem rename_mem_polynomialSubalgebra (S : Subalgebra k K) {F : MvPowerSeries σ K} (hF : F ∈ polynomialSubalgebra S σ) :
    rename e F ∈ polynomialSubalgebra S σ' := by
  have : (polynomialSubalgebra S σ).map ((rename (R := K) e).restrictScalars k) ≤ polynomialSubalgebra S σ' := by
    rw [polynomialSubalgebra, AlgHom.map_adjoin]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨_, (⟨f, hf, rfl⟩ | ⟨i, rfl⟩), rfl⟩
    · exact Or.inl ⟨f, hf, by simp [rename_C]⟩
    · exact Or.inr ⟨e i, by simp [rename_X]⟩
  exact this ⟨F, hF, rfl⟩

theorem rename_mem_boundedAlgebraicSeries {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeries η σ) : rename e F ∈ boundedAlgebraicSeries η σ' := by
  obtain ⟨⟨t, hc, hb⟩, G, hG0, hGc, hGe⟩ := hF
  have ht0 : 0 ≤ t := by
    have := hb 0; rw [radiusPow_one, mul_one] at this; exact (η.nonneg _).trans this
  refine ⟨⟨t, fun x => ?_, fun x => ?_⟩, G.map (rename e).toRingHom, ?_, fun i => ?_, ?_⟩
  · rcases coeff_rename_eq_zero_or_exists e F x with h | ⟨d, h⟩
    · rw [h]; exact zero_mem _
    · rw [h]; exact hc d
  · rw [radiusPow_one, mul_one]
    rcases coeff_rename_eq_zero_or_exists e F x with h | ⟨d, h⟩
    · rw [h, toFun_zero]; exact ht0
    · rw [h]; have := hb d; rwa [radiusPow_one, mul_one] at this
  · exact (Polynomial.map_ne_zero_iff (rename_injective e)).2 hG0
  · rw [Polynomial.coeff_map]; exact rename_mem_polynomialSubalgebra e ⊤ (hGc i)
  · rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (rename (R := K) e).toRingHom F).trans (by rw [hGe]; exact map_zero _)

theorem rename_mem_boundedAlgebraicSeriesAlgebra {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeriesAlgebra η σ) : rename e F ∈ boundedAlgebraicSeriesAlgebra η σ' := by
  have : (boundedAlgebraicSeriesAlgebra η σ).map ((rename (R := K) e).restrictScalars k) ≤ boundedAlgebraicSeriesAlgebra η σ' := by
    rw [boundedAlgebraicSeriesAlgebra, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨G, hG, rfl⟩
    exact Algebra.subset_adjoin (rename_mem_boundedAlgebraicSeries e hG)
  exact this ⟨F, hF, rfl⟩

noncomputable def renameBounded (η : Desingularization.LogRegularModels.SeminormPoint k K) : boundedAlgebraicSeriesAlgebra η σ →ₐ[k] boundedAlgebraicSeriesAlgebra η σ' :=
  (((rename (R := K) e).restrictScalars k).comp (boundedAlgebraicSeriesAlgebra η σ).val).codRestrict _ fun x => rename_mem_boundedAlgebraicSeriesAlgebra e x.2

theorem coe_renameBounded (F : boundedAlgebraicSeriesAlgebra η σ) : (renameBounded e η F : MvPowerSeries σ' K) = rename e F.1 := rfl
end
end

end Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries
