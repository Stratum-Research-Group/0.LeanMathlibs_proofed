import Desingularization.LogResolution.StableChartRefinement.ParameterPoint
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem mem_of_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) : f ∈ L := by
  obtain ⟨κ, B, hB, hR⟩ := C.aff
  rw [← SetLike.mem_coe, hR] at hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf
  exact div_mem ((hB.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩)
    ((hB.2.2 h).2 ⟨h, hh, 1, one_mem _, (div_one h).symm⟩)

theorem inv_mem_centerRing_of_norm_eq_one {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) (h1 : ‖f‖ = 1) :
    f⁻¹ ∈ C.R := by
  obtain ⟨κ, B, -, hR⟩ := C.aff
  rw [← SetLike.mem_coe, hR] at hf ⊢
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  have hhn : ‖h‖ = 1 := by rw [← coe_nnnorm, ← normValuation_eq_nnnorm, hh1]; rfl
  have hgn : ‖g‖ = 1 := by rw [norm_div, hhn, div_one] at h1; exact h1
  refine ⟨h, hh, g, hg, ?_, by rw [inv_div]⟩
  rw [normValuation_eq_nnnorm]; exact NNReal.eq (by rw [coe_nnnorm]; exact hgn)

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ = 1) (h : ‖y - x‖ < 1) : ‖y‖ = 1 := by
  have h1 : ‖y - x‖ < ‖x‖ := by rw [hx]; exact h
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h1)
  rw [sub_add_cancel, max_eq_right h1.le] at this
  rw [this, hx]

noncomputable def chartCoordPreimage (Z : GaussExtension Y) (i : Fin Z.R₁.r) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  Classical.choose (AlgHom.mem_fieldRange.1 (mem_of_mem_centerRing Z.R₁ (Z.R₁.x_mem i).1))

theorem extendedPoint_chartCoordPreimage (Z : GaussExtension Y) (i : Fin Z.R₁.r) : Z.Qb (chartCoordPreimage Z i) = Z.R₁.x i :=
  Classical.choose_spec (AlgHom.mem_fieldRange.1 (mem_of_mem_centerRing Z.R₁ (Z.R₁.x_mem i).1))

theorem monomialCoords_eq_apply_chartCoordPreimage {Z : GaussExtension Y} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} {C' : ValuationChart (normValuation Ω) ϑ.fieldRange}
    (hr : C'.r = Z.R₁.r) (hX : ∀ i, IsTransportOf Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) (i : Fin C'.r) :
    C'.x i = ϑ (chartCoordPreimage Z (Fin.cast hr i)) := by
  obtain ⟨f, hf1, hf2⟩ := hX i
  have : f = chartCoordPreimage Z (Fin.cast hr i) := Z.Qb.toRingHom.injective (by
    show Z.Qb f = Z.Qb (chartCoordPreimage Z (Fin.cast hr i)); rw [hf1, extendedPoint_chartCoordPreimage])
  rw [← hf2, this]

theorem prod_monomialCoords_zpow_eq_apply {Z : GaussExtension Y} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} {C' : ValuationChart (normValuation Ω) ϑ.fieldRange}
    (hr : C'.r = Z.R₁.r) (hX : ∀ i, IsTransportOf Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) (a : Fin Z.R₁.r → ℤ) :
    ∏ i, C'.x i ^ a (Fin.cast hr i) = ϑ (∏ l, chartCoordPreimage Z l ^ a l) := by
  rw [map_prod]
  simp_rw [map_zpow₀, monomialCoords_eq_apply_chartCoordPreimage hr hX]
  exact Fintype.prod_equiv (finCongr hr) _ _ (fun i => rfl)

theorem prod_monomialCoords_eq_apply {Z : GaussExtension Y} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} {C' : ValuationChart (normValuation Ω) ϑ.fieldRange}
    (hr : C'.r = Z.R₁.r) (hX : ∀ i, IsTransportOf Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) :
    ∏ i, C'.x i = ϑ (∏ l, chartCoordPreimage Z l) := by
  rw [map_prod]
  simp_rw [monomialCoords_eq_apply_chartCoordPreimage hr hX]
  exact Fintype.prod_equiv (finCongr hr) _ _ (fun i => rfl)

theorem extendedPoint_prod_chartCoordPreimage_zpow (Z : GaussExtension Y) (a : Fin Z.R₁.r → ℤ) : Z.Qb (∏ l, chartCoordPreimage Z l ^ a l) = ∏ l, Z.R₁.x l ^ a l := by
  rw [map_prod]; simp_rw [map_zpow₀, extendedPoint_chartCoordPreimage]

theorem extendedPoint_prod_chartCoordPreimage (Z : GaussExtension Y) : Z.Qb (∏ l, chartCoordPreimage Z l) = ∏ l, Z.R₁.x l := by
  rw [map_prod]; simp_rw [extendedPoint_chartCoordPreimage]

theorem chartCoordPreimage_ne_zero (Z : GaussExtension Y) (l : Fin Z.R₁.r) : chartCoordPreimage Z l ≠ 0 := by
  intro h
  have := extendedPoint_chartCoordPreimage Z l
  rw [h, map_zero] at this
  exact Z.R₁.valIndep.1 l this.symm

theorem exists_preservesNormsOn_isMultipleOfFullMonomial {Z : GaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀) {ι : Type*} [Fintype ι]
    (F : ι → adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hF : ∀ i, Z.R₁.IsMultipleOfFullMonomial (Z.Qb (F i))) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ ϑ, PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange,
      IsImageCenterChart Z H₀ ϑ C' → HasTransportedParams Z ϑ C' → ∀ i, ϑ (F i) / ∏ l, C'.x l ∈ C'.R := by
  obtain ⟨H, hH⟩ := exists_preservesNormsOn_family_mem_centerRing hG (fun i => F i / ∏ l, chartCoordPreimage Z l) (fun i => by
    rw [map_div₀, extendedPoint_prod_chartCoordPreimage]; exact hF i)
  refine ⟨H, fun ϑ hK C' hR ⟨hr, hX⟩ i => ?_⟩
  have := (hH ϑ hK C' hR i).1
  rw [map_div₀] at this
  rw [prod_monomialCoords_eq_apply hr hX]; exact this

theorem exists_preservesNormsOn_isMonomial {Z : GaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀) {ι : Type*} [Fintype ι]
    (F : ι → adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hF : ∀ i, Z.R₁.IsMonomial (Z.Qb (F i))) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ ϑ, PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange,
      IsImageCenterChart Z H₀ ϑ C' → HasTransportedParams Z ϑ C' → ∀ i, ∃ (ε : Ω) (e : Fin C'.r → ℤ), ε ∈ C'.R ∧ ‖ε‖ = 1 ∧
        ϑ (F i) = ε * ∏ l, C'.x l ^ e l := by
  choose e he h1 a ha using hF
  obtain ⟨H, hH⟩ := exists_preservesNormsOn_family_mem_centerRing hG (fun i => F i / ∏ l, chartCoordPreimage Z l ^ a i l) (fun i => by
    rw [map_div₀, extendedPoint_prod_chartCoordPreimage_zpow, ha i]
    have hne : ∏ l, Z.R₁.x l ^ a i l ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (Z.R₁.valIndep.1 l))
    rw [mul_div_cancel_right₀ _ hne]; exact he i)
  refine ⟨H, fun ϑ hK C' hR ⟨hr, hX⟩ i => ?_⟩
  obtain ⟨hm, hn⟩ := hH ϑ hK C' hR i
  refine ⟨ϑ (F i / ∏ l, chartCoordPreimage Z l ^ a i l), fun l => a i (Fin.cast hr l), hm, ?_, ?_⟩
  · rw [hn, map_div₀, extendedPoint_prod_chartCoordPreimage_zpow, ha i]
    have hne : ∏ l, Z.R₁.x l ^ a i l ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (Z.R₁.valIndep.1 l))
    rw [mul_div_cancel_right₀ _ hne]
    have := h1 i; rw [normValuation_eq_nnnorm] at this
    rw [← coe_nnnorm, this]; rfl
  · rw [prod_monomialCoords_zpow_eq_apply hr hX, ← map_mul, div_mul_cancel₀]
    exact Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (chartCoordPreimage_ne_zero Z l))

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
