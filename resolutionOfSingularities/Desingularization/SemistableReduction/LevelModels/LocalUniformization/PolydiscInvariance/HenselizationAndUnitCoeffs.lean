import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionsAndInvariantCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeFieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

theorem isUnitIn_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') {f : K} (hf : IsUnitIn R f) : IsUnitIn R' f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem hasUnitCoeff_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') {F : MvPowerSeries σ K} (hF : HasUnitCoeff R F) : HasUnitCoeff R' F := by
  obtain ⟨d, hd⟩ := hF; exact ⟨d, isUnitIn_mono h hd⟩

theorem isInHenselization_of_dominates (τ : K → MvPowerSeries σ K) {R R' S : Subalgebra vk.integer K} (hD : Dominates R' R)
    (hC : IsInHenselization R S τ) : IsInHenselization R' S τ := by
  obtain ⟨hSR, hK, θ, n₀, d₀, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hC
  refine ⟨hSR.trans hD.1, hK, θ, n₀, d₀, G, h1, h2, h3, h4, hasUnitCoeff_mono hD.1 h5, h6, h7, hasUnitCoeff_mono hD.1 h8,
    fun d => hD.2 (h9 d), fun f hf => ?_, h10.2⟩
  obtain ⟨P₁, hP₁, P₂, hP₂, hu, he⟩ := h10.1 f hf
  exact ⟨P₁, hP₁, P₂, hP₂, hasUnitCoeff_mono hD.1 hu, he⟩

noncomputable def mvPowerSeriesCoeffsIn (S : Subalgebra vk.integer K) (σ : Type) : Subalgebra vk.integer (MvPowerSeries σ K) where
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

theorem polynomialSubalgebra_le_mvPowerSeriesCoeffsIn (S : Subalgebra vk.integer K) : polynomialSubalgebra S σ ≤ mvPowerSeriesCoeffsIn S σ := by
  unfold polynomialSubalgebra; rw [Algebra.adjoin_le_iff]
  classical
  rintro F (⟨s, hs, rfl⟩ | ⟨j, rfl⟩) d
  · rw [coeff_C]; split_ifs
    · exact hs
    · exact Subalgebra.zero_mem _
  · rw [coeff_X]; split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _

theorem polynomialSubalgebra_sup_adjoin_le_mvPowerSeriesCoeffsIn (S : Subalgebra vk.integer K) {θ : MvPowerSeries σ K} (hθ : HasCoeffsIn (S : Set K) θ) :
    polynomialSubalgebra S σ ⊔ Algebra.adjoin vk.integer {θ} ≤ mvPowerSeriesCoeffsIn S σ := by
  refine sup_le (polynomialSubalgebra_le_mvPowerSeriesCoeffsIn S) ?_
  rw [Algebra.adjoin_le_iff]; rintro F rfl; exact hθ

theorem mapAlgHom_apply (i : K →ₐ[k] K') (F : MvPowerSeries σ K) :
    MvPowerSeries.mapAlgHom i F = MvPowerSeries.map (i : K →+* K') F := rfl

theorem polynomialSubalgebra_le_comap_map (i : K →ₐ[k] K') {S : Subalgebra vk.integer K} {S' : Subalgebra vk.integer K'} (hS : ∀ s ∈ S, i s ∈ S') :
    polynomialSubalgebra S σ ≤ (polynomialSubalgebra S' σ).comap ((MvPowerSeries.mapAlgHom i).restrictScalars vk.integer) := by
  unfold polynomialSubalgebra; rw [Algebra.adjoin_le_iff]
  rintro F (⟨s, hs, rfl⟩ | ⟨j, rfl⟩)
  · rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgHom.restrictScalars_apply, mapAlgHom_apply, map_C]
    exact Algebra.subset_adjoin (Or.inl ⟨i s, hS s hs, rfl⟩)
  · rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgHom.restrictScalars_apply, mapAlgHom_apply, map_X]
    exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

theorem polynomialSubalgebra_sup_adjoin_le_comap_map (i : K →ₐ[k] K') {S : Subalgebra vk.integer K} {S' : Subalgebra vk.integer K'} (hS : ∀ s ∈ S, i s ∈ S')
    (θ : MvPowerSeries σ K) : polynomialSubalgebra S σ ⊔ Algebra.adjoin vk.integer {θ} ≤
      (polynomialSubalgebra S' σ ⊔ Algebra.adjoin vk.integer {MvPowerSeries.mapAlgHom i θ}).comap
        ((MvPowerSeries.mapAlgHom i).restrictScalars vk.integer) := by
  refine sup_le (fun x hx => ?_) ?_
  · rw [Subalgebra.mem_comap]; exact (le_sup_left : polynomialSubalgebra S' σ ≤ _) (polynomialSubalgebra_le_comap_map i hS hx)
  rw [Algebra.adjoin_le_iff]; rintro F rfl
  rw [SetLike.mem_coe, Subalgebra.mem_comap]
  exact (le_sup_right : Algebra.adjoin vk.integer _ ≤ _) (Algebra.subset_adjoin rfl)

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (h : R.map (i.restrictScalars vk.integer) ≤ R') {f : K}
    (hf : IsUnitIn R f) : IsUnitIn R' (i f) := by
  refine ⟨h ⟨f, hf.1, rfl⟩, by simpa using hf.2.1, ?_⟩
  rw [← map_inv₀]; exact h ⟨_, hf.2.2, rfl⟩

theorem map_mem_nonunitsIn (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (h : Dominates R' (R.map (i.restrictScalars vk.integer))) {f : K}
    (hf : f ∈ nonunitsIn R) : i f ∈ nonunitsIn R' := by
  refine h.2 ⟨⟨f, hf.1, rfl⟩, fun hu => hf.2 ⟨hf.1, fun h0 => hu.2.1 (by simp [h0]), ?_⟩⟩
  obtain ⟨g, hg, he⟩ := hu.2.2
  rw [← map_inv₀] at he
  rw [← i.toRingHom.injective he]; exact hg

theorem hasUnitCoeff_map (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (h : R.map (i.restrictScalars vk.integer) ≤ R')
    {F : MvPowerSeries σ K} (hF : HasUnitCoeff R F) : HasUnitCoeff R' (MvPowerSeries.mapAlgHom i F) := by
  obtain ⟨d, hd⟩ := hF
  exact ⟨d, by show IsUnitIn R' (coeff d (MvPowerSeries.map (i : K →+* K') F)); rw [coeff_map]; exact isUnitIn_map i h hd⟩

theorem isUnit_iff_isUnitIn {R : Subalgebra vk.integer K} (x : R) : IsUnit x ↔ IsUnitIn R (x : K) := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have h0 : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine ⟨(u : R).2, h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Rˣ) : R).2
  · rintro ⟨_, h0, hi⟩
    exact ⟨⟨x, ⟨_, hi⟩, Subtype.ext (by simp [mul_inv_cancel₀ h0]), Subtype.ext (by simp [inv_mul_cancel₀ h0])⟩, rfl⟩

theorem isLocalRing_of_isLocalSubalgebra {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) : IsLocalRing R := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  rcases hR x x.2 with h | h
  · exact Or.inl ((isUnit_iff_isUnitIn x).2 h)
  · exact Or.inr ((isUnit_iff_isUnitIn (1 - x)).2 (by simpa using h))

theorem hasUnitCoeff_one {R : Subalgebra vk.integer K} : HasUnitCoeff R (1 : MvPowerSeries σ K) :=
  ⟨0, by simp [IsUnitIn]⟩

theorem hasUnitCoeff_mul {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {P Q : MvPowerSeries σ K} (hP : HasCoeffsIn (R : Set K) P)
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

theorem isInHenselization_adjoin_of_isExtensionFixing {ι : Type} [Finite ι] (i : K →ₐ[k] K') (v : ι → K') (τ : PowerSeriesHom vk K σ)
    (τ' : PowerSeriesHom vk K' σ) {R S : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (hR' : IsLocalSubalgebra R') (hE : IsExtensionFixing i v τ τ')
    (hD : Dominates R' (R.map (i.restrictScalars vk.integer))) (hv : ∀ a, v a ∈ R') (hC : IsInHenselization R S τ) (hV : IsPurelyTranscendentalBy i v) :
    IsInHenselization R' (Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v)) τ' := by
  set S' := Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v) with hS'def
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
  have hTC : ∀ F ∈ polynomialSubalgebra S' σ ⊔ Algebra.adjoin vk.integer {Φ θ}, HasCoeffsIn (R' : Set K') F :=
    fun F hF d => hS'R' (polynomialSubalgebra_sup_adjoin_le_mvPowerSeriesCoeffsIn S' hθ' hF d)
  have hGd : Polynomial.derivative (G.map (Φ : MvPowerSeries σ K →+* MvPowerSeries σ K')) =
      (Polynomial.derivative G).map (Φ : MvPowerSeries σ K →+* MvPowerSeries σ K') := Polynomial.derivative_map _ _
  have hev : ∀ H : Polynomial (MvPowerSeries σ K),
      (H.map (Φ : MvPowerSeries σ K →+* MvPowerSeries σ K')).eval (Φ θ) = Φ (H.eval θ) := fun H => by
    rw [Polynomial.eval_map]; exact Polynomial.eval₂_at_apply (Φ : MvPowerSeries σ K →+* MvPowerSeries σ K') θ
  refine ⟨hS'R', ?_, Φ θ, Φ n₀, Φ d₀, G.map (Φ : MvPowerSeries σ K →+* MvPowerSeries σ K'), hθ', h2.map _,
    fun j => ?_, ?_, ?_, polynomialSubalgebra_le_comap_map i hS h6, polynomialSubalgebra_le_comap_map i hS h7, hasUnitCoeff_map i hD.1 h8, fun d => ?_, fun f hf => ?_, ?_⟩
  · have : S' ≤ (mvPowerSeriesCoeffsIn S' σ).comap ((τ' : K' →ₐ[k] MvPowerSeries σ K').restrictScalars vk.integer) := Algebra.adjoin_le (by
      classical
      rintro x (⟨s, hs, rfl⟩ | ⟨a, rfl⟩)
      · rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgHom.restrictScalars_apply, hτ]; intro d; rw [hcΦ]; exact hS _ (hK s hs d)
      · rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgHom.restrictScalars_apply, hE.2]; intro d; rw [coeff_C]; split_ifs
        · exact hva a
        · exact Subalgebra.zero_mem _)
    exact fun f hf => this hf
  · rw [Polynomial.coeff_map]; exact polynomialSubalgebra_le_comap_map i hS (h3 j)
  · rw [hev, h4, map_zero]
  · rw [hGd, hev]; exact hasUnitCoeff_map i hD.1 h5
  · rw [← map_mul, ← map_sub, hcΦ]; exact map_mem_nonunitsIn i hD (h9 d)
  · induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨s, hs, rfl⟩ | ⟨a, rfl⟩
      · obtain ⟨P₁, hP₁, P₂, hP₂, hu, he⟩ := h10.1 s hs
        refine ⟨Φ P₁, polynomialSubalgebra_sup_adjoin_le_comap_map i hS θ hP₁, Φ P₂, polynomialSubalgebra_sup_adjoin_le_comap_map i hS θ hP₂, hasUnitCoeff_map i hD.1 hu, ?_⟩
        rw [hτ, ← map_mul, he]
      · refine ⟨C (v a), (le_sup_left : polynomialSubalgebra S' σ ≤ _) (Algebra.subset_adjoin (Or.inl ⟨v a, hva a, rfl⟩)),
          1, Subalgebra.one_mem _, hasUnitCoeff_one, ?_⟩
        rw [hE.2, one_mul]
    | algebraMap c =>
      exact ⟨algebraMap vk.integer _ c, Subalgebra.algebraMap_mem _ c, 1, Subalgebra.one_mem _, hasUnitCoeff_one, by
        rw [one_mul]; exact ((τ' : K' →ₐ[k] MvPowerSeries σ K').restrictScalars vk.integer).commutes c⟩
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
  · obtain ⟨K₀, hK₀, hθK⟩ := h10.2
    haveI := Fintype.ofFinite ι
    exact ⟨_, BallFamilies.isFieldOfDefinition_cube vk i ι v (fun _ => 1) ⟨fun _ => one_pos, hV.1, hV.2⟩ K₀ hK₀, fun d => by
      rw [hcΦ]; exact Subfield.subset_closure (Or.inl ⟨_, hθK d, rfl⟩)⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords
