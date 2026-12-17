import Desingularization.SemistableReduction.StableCharts.FourthChartPointOfElements
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
namespace ProductChartMemLocalHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem mem_of_mem_localRing {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) : f ∈ L := by
  obtain ⟨B, hB, hR⟩ := C.aff
  rw [← SetLike.mem_coe, hR] at hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf
  exact div_mem ((hB.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩)
    ((hB.2.2 h).2 ⟨h, hh, 1, one_mem _, (div_one h).symm⟩)

theorem inv_mem_localRing_of_norm_eq_one {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) (h1 : ‖f‖ = 1) :
    f⁻¹ ∈ C.R := by
  obtain ⟨B, -, hR⟩ := C.aff
  rw [← SetLike.mem_coe, hR] at hf ⊢
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  have hhn : ‖h‖ = 1 := by rw [← coe_nnnorm, ← normValuation_apply, hh1]; rfl
  have hgn : ‖g‖ = 1 := by rw [norm_div, hhn, div_one] at h1; exact h1
  refine ⟨h, hh, g, hg, ?_, by rw [inv_div]⟩
  rw [normValuation_apply]; exact NNReal.eq (by rw [coe_nnnorm]; exact hgn)

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ = 1) (h : ‖y - x‖ < 1) : ‖y‖ = 1 := by
  have h1 : ‖y - x‖ < ‖x‖ := by rw [hx]; exact h
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h1)
  rw [sub_add_cancel, max_eq_right h1.le] at this
  rw [this, hx]

noncomputable def chartVarPreimage (Z : LaterGaussExtension Y) (i : Fin Z.R₁.r) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  Classical.choose (AlgHom.mem_fieldRange.1 (mem_of_mem_localRing Z.R₁ (Z.R₁.x_mem i).1))

theorem extendedEmbedding_chartVarPreimage (Z : LaterGaussExtension Y) (i : Fin Z.R₁.r) : Z.Qb (chartVarPreimage Z i) = Z.R₁.x i :=
  Classical.choose_spec (AlgHom.mem_fieldRange.1 (mem_of_mem_localRing Z.R₁ (Z.R₁.x_mem i).1))

theorem monomialCoordinates_eq_chartVarPreimage {Z : LaterGaussExtension Y} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} {C' : MonomialChart (normValuation Ω) ϑ.fieldRange}
    (hr : C'.r = Z.R₁.r) (hX : ∀ i, PointMapsTo Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) (i : Fin C'.r) :
    C'.x i = ϑ (chartVarPreimage Z (Fin.cast hr i)) := by
  obtain ⟨f, hf1, hf2⟩ := hX i
  have : f = chartVarPreimage Z (Fin.cast hr i) := Z.Qb.toRingHom.injective (by
    show Z.Qb f = Z.Qb (chartVarPreimage Z (Fin.cast hr i)); rw [hf1, extendedEmbedding_chartVarPreimage])
  rw [← hf2, this]

theorem prod_zpow_monomialCoordinates_eq {Z : LaterGaussExtension Y} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} {C' : MonomialChart (normValuation Ω) ϑ.fieldRange}
    (hr : C'.r = Z.R₁.r) (hX : ∀ i, PointMapsTo Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) (a : Fin Z.R₁.r → ℤ) :
    ∏ i, C'.x i ^ a (Fin.cast hr i) = ϑ (∏ l, chartVarPreimage Z l ^ a l) := by
  rw [map_prod]
  simp_rw [map_zpow₀, monomialCoordinates_eq_chartVarPreimage hr hX]
  exact Fintype.prod_equiv (finCongr hr) _ _ (fun i => rfl)

theorem prod_monomialCoordinates_eq {Z : LaterGaussExtension Y} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} {C' : MonomialChart (normValuation Ω) ϑ.fieldRange}
    (hr : C'.r = Z.R₁.r) (hX : ∀ i, PointMapsTo Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) :
    ∏ i, C'.x i = ϑ (∏ l, chartVarPreimage Z l) := by
  rw [map_prod]
  simp_rw [monomialCoordinates_eq_chartVarPreimage hr hX]
  exact Fintype.prod_equiv (finCongr hr) _ _ (fun i => rfl)

theorem extendedEmbedding_prod_zpow_chartVarPreimage (Z : LaterGaussExtension Y) (a : Fin Z.R₁.r → ℤ) : Z.Qb (∏ l, chartVarPreimage Z l ^ a l) = ∏ l, Z.R₁.x l ^ a l := by
  rw [map_prod]; simp_rw [map_zpow₀, extendedEmbedding_chartVarPreimage]

theorem extendedEmbedding_prod_chartVarPreimage (Z : LaterGaussExtension Y) : Z.Qb (∏ l, chartVarPreimage Z l) = ∏ l, Z.R₁.x l := by
  rw [map_prod]; simp_rw [extendedEmbedding_chartVarPreimage]

theorem chartVarPreimage_ne_zero (Z : LaterGaussExtension Y) (l : Fin Z.R₁.r) : chartVarPreimage Z l ≠ 0 := by
  intro h
  have := extendedEmbedding_chartVarPreimage Z l
  rw [h, map_zero] at this
  exact Z.R₁.valIndep.1 l this.symm

theorem exists_preservesNorms_div_prod_mem_localRing {Z : LaterGaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : GeneratesAffineModel Z H₀) {ι : Type*} [Fintype ι]
    (F : ι → adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hF : ∀ i, Z.R₁.IsMultipleOfFullMonomial (Z.Qb (F i))) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ ϑ, PreservesNorms Z H ϑ → ∀ C' : MonomialChart (normValuation Ω) ϑ.fieldRange,
      HasLocalRingEqLocalizationAtCenterImage Z H₀ ϑ C' → ChartParametersEqImage Z ϑ C' → ∀ i, ϑ (F i) / ∏ l, C'.x l ∈ C'.R := by
  obtain ⟨H, hH⟩ := exists_preservesNorms_forall_mem_localRing hG (fun i => F i / ∏ l, chartVarPreimage Z l) (fun i => by
    rw [map_div₀, extendedEmbedding_prod_chartVarPreimage]; exact hF i)
  refine ⟨H, fun ϑ hK C' hR ⟨hr, hX⟩ i => ?_⟩
  have := (hH ϑ hK C' hR i).1
  rw [map_div₀] at this
  rw [prod_monomialCoordinates_eq hr hX]; exact this

theorem exists_preservesNorms_eq_unit_mul_monomial {Z : LaterGaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : GeneratesAffineModel Z H₀) {ι : Type*} [Fintype ι]
    (F : ι → adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hF : ∀ i, Z.R₁.IsMonomial (Z.Qb (F i))) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ ϑ, PreservesNorms Z H ϑ → ∀ C' : MonomialChart (normValuation Ω) ϑ.fieldRange,
      HasLocalRingEqLocalizationAtCenterImage Z H₀ ϑ C' → ChartParametersEqImage Z ϑ C' → ∀ i, ∃ (ε : Ω) (e : Fin C'.r → ℤ), ε ∈ C'.R ∧ ‖ε‖ = 1 ∧
        ϑ (F i) = ε * ∏ l, C'.x l ^ e l := by
  choose e he h1 a ha using hF
  have hne : ∀ i, ∏ l, Z.R₁.x l ^ a i l ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (Z.R₁.valIndep.1 l))
  obtain ⟨H, hH⟩ := exists_preservesNorms_forall_mem_localRing hG (fun i => F i / ∏ l, chartVarPreimage Z l ^ a i l) (fun i => by
    rw [map_div₀, extendedEmbedding_prod_zpow_chartVarPreimage, ha i, mul_div_cancel_right₀ _ (hne i)]; exact he i)
  refine ⟨H, fun ϑ hK C' hR ⟨hr, hX⟩ i => ?_⟩
  obtain ⟨hm, hn⟩ := hH ϑ hK C' hR i
  refine ⟨ϑ (F i / ∏ l, chartVarPreimage Z l ^ a i l), fun l => a i (Fin.cast hr l), hm, ?_, ?_⟩
  · rw [hn, map_div₀, extendedEmbedding_prod_zpow_chartVarPreimage, ha i, mul_div_cancel_right₀ _ (hne i)]
    have := h1 i; rw [normValuation_apply] at this
    rw [← coe_nnnorm, this]; rfl
  · rw [prod_zpow_monomialCoordinates_eq hr hX, ← map_mul, div_mul_cancel₀]
    exact Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (chartVarPreimage_ne_zero Z l))

end ProductChartMemLocalHenselization
end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
