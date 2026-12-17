import Desingularization.SemistableReduction.PolydiscInvariance.GaussExtensions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CarriedDeformationsSeparablyAlgebraic
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

theorem isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn R f) : Desingularization.LogRegularModels.IsUnitIn R' f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem hasUnitCoeff_mono {R R' : Subalgebra k K} (h : R ≤ R') {F : MvPowerSeries σ K} (hF : HasUnitCoeff R F) : HasUnitCoeff R' F := by
  obtain ⟨d, hd⟩ := hF; exact ⟨d, isUnitIn_mono h hd⟩

theorem inHenselization_of_dominates (τ : K → MvPowerSeries σ K) {R R' S : Subalgebra k K} (hD : Desingularization.LogRegularModels.Dominates R' R)
    (hC : InHenselization R S τ) : InHenselization R' S τ := by
  obtain ⟨hSR, hK, θ, n₀, d₀, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hC
  refine ⟨hSR.trans hD.1, hK, θ, n₀, d₀, G, h1, h2, h3, h4, hasUnitCoeff_mono hD.1 h5, h6, h7, hasUnitCoeff_mono hD.1 h8,
    fun d => hD.2 (h9 d), fun f hf => ?_⟩
  obtain ⟨P₁, hP₁, P₂, hP₂, hu, he⟩ := h10 f hf
  exact ⟨P₁, hP₁, P₂, hP₂, hasUnitCoeff_mono hD.1 hu, he⟩

noncomputable def mvPowerSeriesCoeffIn (S : Subalgebra k K) (σ : Type) : Subalgebra k (MvPowerSeries σ K) where
  carrier := {F | HasCoeffsIn (S : Set K) F}
  mul_mem' {F G} hF hG d := by
    classical
    rw [coeff_mul]; exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)
  add_mem' {F G} hF hG d := by rw [map_add]; exact Subalgebra.add_mem _ (hF d) (hG d)
  algebraMap_mem' c d := by
    classical
    rw [MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact Subalgebra.algebraMap_mem _ _
    · exact Subalgebra.zero_mem _

theorem polynomialSubalgebra_le_mvPowerSeriesCoeffIn (S : Subalgebra k K) : polynomialSubalgebra S σ ≤ mvPowerSeriesCoeffIn S σ := by
  unfold polynomialSubalgebra; rw [Algebra.adjoin_le_iff]
  classical
  rintro F (⟨s, hs, rfl⟩ | ⟨j, rfl⟩) d
  · rw [coeff_C]; split_ifs
    · exact hs
    · exact Subalgebra.zero_mem _
  · rw [coeff_X]; split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _

theorem polynomialSubalgebra_sup_adjoin_le_mvPowerSeriesCoeffIn (S : Subalgebra k K) {θ : MvPowerSeries σ K} (hθ : HasCoeffsIn (S : Set K) θ) :
    polynomialSubalgebra S σ ⊔ Algebra.adjoin k {θ} ≤ mvPowerSeriesCoeffIn S σ := by
  refine sup_le (polynomialSubalgebra_le_mvPowerSeriesCoeffIn S) ?_
  rw [Algebra.adjoin_le_iff]; rintro F rfl; exact hθ

theorem mapAlgHom_apply (i : K →ₐ[k] K') (F : MvPowerSeries σ K) :
    MvPowerSeries.mapAlgHom i F = MvPowerSeries.map (i : K →+* K') F := rfl

theorem polynomialSubalgebra_le_comap_mapAlgHom (i : K →ₐ[k] K') {S : Subalgebra k K} {S' : Subalgebra k K'} (hS : ∀ s ∈ S, i s ∈ S') :
    polynomialSubalgebra S σ ≤ (polynomialSubalgebra S' σ).comap (MvPowerSeries.mapAlgHom i) := by
  unfold polynomialSubalgebra; rw [Algebra.adjoin_le_iff]
  rintro F (⟨s, hs, rfl⟩ | ⟨j, rfl⟩)
  · rw [SetLike.mem_coe, Subalgebra.mem_comap, mapAlgHom_apply, map_C]
    exact Algebra.subset_adjoin (Or.inl ⟨i s, hS s hs, rfl⟩)
  · rw [SetLike.mem_coe, Subalgebra.mem_comap, mapAlgHom_apply, map_X]
    exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

theorem polynomialSubalgebra_sup_adjoin_le_comap_mapAlgHom (i : K →ₐ[k] K') {S : Subalgebra k K} {S' : Subalgebra k K'} (hS : ∀ s ∈ S, i s ∈ S')
    (θ : MvPowerSeries σ K) : polynomialSubalgebra S σ ⊔ Algebra.adjoin k {θ} ≤
      (polynomialSubalgebra S' σ ⊔ Algebra.adjoin k {MvPowerSeries.mapAlgHom i θ}).comap (MvPowerSeries.mapAlgHom i) := by
  refine sup_le (fun x hx => ?_) ?_
  · rw [Subalgebra.mem_comap]; exact (le_sup_left : polynomialSubalgebra S' σ ≤ _) (polynomialSubalgebra_le_comap_mapAlgHom i hS hx)
  rw [Algebra.adjoin_le_iff]; rintro F rfl
  rw [SetLike.mem_coe, Subalgebra.mem_comap]
  exact (le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin rfl)

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (h : R.map i ≤ R') {f : K}
    (hf : Desingularization.LogRegularModels.IsUnitIn R f) : Desingularization.LogRegularModels.IsUnitIn R' (i f) := by
  refine ⟨h ⟨f, hf.1, rfl⟩, by simpa using hf.2.1, ?_⟩
  rw [← map_inv₀]; exact h ⟨_, hf.2.2, rfl⟩

theorem map_mem_nonUnits_of_dominates (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (h : Desingularization.LogRegularModels.Dominates R' (R.map i)) {f : K}
    (hf : f ∈ Desingularization.LogRegularModels.nonUnits R) : i f ∈ Desingularization.LogRegularModels.nonUnits R' := by
  refine h.2 ⟨⟨f, hf.1, rfl⟩, fun hu => hf.2 ⟨hf.1, fun h0 => hu.2.1 (by simp [h0]), ?_⟩⟩
  obtain ⟨g, hg, he⟩ := hu.2.2
  rw [← map_inv₀] at he
  rw [← i.toRingHom.injective he]; exact hg

theorem hasUnitCoeff_map (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (h : R.map i ≤ R')
    {F : MvPowerSeries σ K} (hF : HasUnitCoeff R F) : HasUnitCoeff R' (MvPowerSeries.mapAlgHom i F) := by
  obtain ⟨d, hd⟩ := hF
  exact ⟨d, by show Desingularization.LogRegularModels.IsUnitIn R' (coeff d (MvPowerSeries.map (i : K →+* K') F)); rw [coeff_map]; exact isUnitIn_map i h hd⟩

theorem isUnit_iff_isUnitIn {R : Subalgebra k K} (x : R) : IsUnit x ↔ Desingularization.LogRegularModels.IsUnitIn R (x : K) := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have h0 : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine ⟨(u : R).2, h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Rˣ) : R).2
  · rintro ⟨_, h0, hi⟩
    exact ⟨⟨x, ⟨_, hi⟩, Subtype.ext (by simp [mul_inv_cancel₀ h0]), Subtype.ext (by simp [inv_mul_cancel₀ h0])⟩, rfl⟩

theorem isLocalRing_of_isLocalSubalgebra {R : Subalgebra k K} (hR : IsLocalSubalgebra R) : IsLocalRing R := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  rcases hR x x.2 with h | h
  · exact Or.inl ((isUnit_iff_isUnitIn x).2 h)
  · exact Or.inr ((isUnit_iff_isUnitIn (1 - x)).2 (by simpa using h))

theorem hasUnitCoeff_one {R : Subalgebra k K} : HasUnitCoeff R (1 : MvPowerSeries σ K) :=
  ⟨0, by simp [Desingularization.LogRegularModels.IsUnitIn]⟩

theorem hasUnitCoeff_mul {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {P Q : MvPowerSeries σ K} (hP : HasCoeffsIn (R : Set K) P)
    (hQ : HasCoeffsIn (R : Set K) Q) (hP1 : HasUnitCoeff R P) (hQ1 : HasUnitCoeff R Q) : HasUnitCoeff R (P * Q) := by
  have := isLocalRing_of_isLocalSubalgebra hR
  let LP : MvPowerSeries σ R := fun d => ⟨coeff d P, hP d⟩
  let LQ : MvPowerSeries σ R := fun d => ⟨coeff d Q, hQ d⟩
  have eP : MvPowerSeries.map R.val.toRingHom LP = P := by ext d; rw [coeff_map]; rfl
  have eQ : MvPowerSeries.map R.val.toRingHom LQ = Q := by ext d; rw [coeff_map]; rfl
  let ρ := MvPowerSeries.map (σ := σ) (IsLocalRing.residue R)
  have nz : ∀ (L : MvPowerSeries σ R), HasUnitCoeff R (MvPowerSeries.map R.val.toRingHom L) → ρ L ≠ 0 := by
    rintro L ⟨d, hd⟩ h0
    have := congrArg (coeff d) h0
    rw [coeff_map, map_zero] at this
    rw [coeff_map] at hd
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 ((isUnit_iff_isUnitIn _).2 hd) this
  have hprod : ρ (LP * LQ) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero (nz LP (eP ▸ hP1)) (nz LQ (eQ ▸ hQ1))
  obtain ⟨d, hd⟩ : ∃ d, coeff d (ρ (LP * LQ)) ≠ 0 := by
    by_contra h; simp only [not_exists, not_not] at h; exact hprod (by ext d; rw [h d, map_zero])
  rw [coeff_map, IsLocalRing.residue_ne_zero_iff_isUnit, isUnit_iff_isUnitIn] at hd
  refine ⟨d, ?_⟩
  rw [← eP, ← eQ, ← map_mul, coeff_map]; exact hd

theorem inHenselization_adjoin_of_extendsFixing {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (τ : SeriesAlgHom k K σ)
    (τ' : SeriesAlgHom k K' σ) {R S : Subalgebra k K} {R' : Subalgebra k K'} (hR' : IsLocalSubalgebra R') (hE : ExtendsFixing i v τ τ')
    (hD : Desingularization.LogRegularModels.Dominates R' (R.map i)) (hv : ∀ a, v a ∈ R') (hC : InHenselization R S τ) :
    InHenselization R' (Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)) τ' := by
  set S' := Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v) with hS'def
  obtain ⟨hSR, hK, θ, n₀, d₀, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hC
  set Φ := MvPowerSeries.mapAlgHom (σ := σ) i with hΦ
  have hS : ∀ s ∈ S, i s ∈ S' := fun s hs => Algebra.subset_adjoin (Or.inl ⟨s, hs, rfl⟩)
  have hva : ∀ a, v a ∈ S' := fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  have hcΦ : ∀ F d, coeff d (Φ F) = i (coeff d F) := fun F d => by rw [hΦ, mapAlgHom_apply, coeff_map]; rfl
  have hτ : ∀ f, τ' (i f) = Φ (τ f) := fun f => by ext d; rw [hE.1, hcΦ]
  have hS'R' : S' ≤ R' := Algebra.adjoin_le (by
    rintro x (⟨s, hs, rfl⟩ | ⟨a, rfl⟩)
    · exact hD.1 ⟨s, hSR hs, rfl⟩
    · exact hv a)
  have hθ' : HasCoeffsIn (S' : Set K') (Φ θ) := fun d => by rw [hcΦ]; exact hS _ (h1 d)
  have hTC : ∀ F ∈ polynomialSubalgebra S' σ ⊔ Algebra.adjoin k {Φ θ}, HasCoeffsIn (R' : Set K') F :=
    fun F hF d => hS'R' (polynomialSubalgebra_sup_adjoin_le_mvPowerSeriesCoeffIn S' hθ' hF d)
  have hGd : Polynomial.derivative (G.map (Φ : MvPowerSeries σ K →+* MvPowerSeries σ K')) =
      (Polynomial.derivative G).map (Φ : MvPowerSeries σ K →+* MvPowerSeries σ K') := Polynomial.derivative_map _ _
  have hev : ∀ H : Polynomial (MvPowerSeries σ K),
      (H.map (Φ : MvPowerSeries σ K →+* MvPowerSeries σ K')).eval (Φ θ) = Φ (H.eval θ) := fun H => by
    rw [Polynomial.eval_map]; exact Polynomial.eval₂_at_apply (Φ : MvPowerSeries σ K →+* MvPowerSeries σ K') θ
  refine ⟨hS'R', ?_, Φ θ, Φ n₀, Φ d₀, G.map (Φ : MvPowerSeries σ K →+* MvPowerSeries σ K'), hθ', h2.map _,
    fun j => ?_, ?_, ?_, polynomialSubalgebra_le_comap_mapAlgHom i hS h6, polynomialSubalgebra_le_comap_mapAlgHom i hS h7, hasUnitCoeff_map i hD.1 h8, fun d => ?_, fun f hf => ?_⟩
  · have : S' ≤ (mvPowerSeriesCoeffIn S' σ).comap (τ' : K' →ₐ[k] MvPowerSeries σ K') := Algebra.adjoin_le (by
      classical
      rintro x (⟨s, hs, rfl⟩ | ⟨a, rfl⟩)
      · rw [SetLike.mem_coe, Subalgebra.mem_comap, hτ]; intro d; rw [hcΦ]; exact hS _ (hK s hs d)
      · rw [SetLike.mem_coe, Subalgebra.mem_comap, hE.2]; intro d; rw [coeff_C]; split_ifs
        · exact hva a
        · exact Subalgebra.zero_mem _)
    exact fun f hf => this hf
  · rw [Polynomial.coeff_map]; exact polynomialSubalgebra_le_comap_mapAlgHom i hS (h3 j)
  · rw [hev, h4, map_zero]
  · rw [hGd, hev]; exact hasUnitCoeff_map i hD.1 h5
  · rw [← map_mul, ← map_sub, hcΦ]; exact map_mem_nonUnits_of_dominates i hD (h9 d)
  · induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨s, hs, rfl⟩ | ⟨a, rfl⟩
      · obtain ⟨P₁, hP₁, P₂, hP₂, hu, he⟩ := h10 s hs
        refine ⟨Φ P₁, polynomialSubalgebra_sup_adjoin_le_comap_mapAlgHom i hS θ hP₁, Φ P₂, polynomialSubalgebra_sup_adjoin_le_comap_mapAlgHom i hS θ hP₂, hasUnitCoeff_map i hD.1 hu, ?_⟩
        rw [hτ, ← map_mul, he]
      · refine ⟨C (v a), (le_sup_left : polynomialSubalgebra S' σ ≤ _) (Algebra.subset_adjoin (Or.inl ⟨v a, hva a, rfl⟩)),
          1, Subalgebra.one_mem _, hasUnitCoeff_one, ?_⟩
        rw [hE.2, one_mul]
    | algebraMap c =>
      exact ⟨algebraMap k _ c, Subalgebra.algebraMap_mem _ c, 1, Subalgebra.one_mem _, hasUnitCoeff_one, by
        rw [one_mul, AlgHom.commutes]⟩
    | add x y _ _ hx hy =>
      obtain ⟨P₁, hP₁, P₂, hP₂, hu, he⟩ := hx
      obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hu', he'⟩ := hy
      refine ⟨P₁ * Q₂ + Q₁ * P₂, Subalgebra.add_mem _ (Subalgebra.mul_mem _ hP₁ hQ₂) (Subalgebra.mul_mem _ hQ₁ hP₂),
        P₂ * Q₂, Subalgebra.mul_mem _ hP₂ hQ₂, hasUnitCoeff_mul hR' (hTC _ hP₂) (hTC _ hQ₂) hu hu', ?_⟩
      rw [map_add, ← he, ← he']; ring
    | mul x y _ _ hx hy =>
      obtain ⟨P₁, hP₁, P₂, hP₂, hu, he⟩ := hx
      obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hu', he'⟩ := hy
      refine ⟨P₁ * Q₁, Subalgebra.mul_mem _ hP₁ hQ₁,
        P₂ * Q₂, Subalgebra.mul_mem _ hP₂ hQ₂, hasUnitCoeff_mul hR' (hTC _ hP₂) (hTC _ hQ₂) hu hu', ?_⟩
      rw [map_mul, ← he, ← he']; ring

end Desingularization.SemistableReduction.CubeTranslations.CarriedDeformationsSeparablyAlgebraic
