import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PointChartFourOfVec
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
namespace MemHenselizationPushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem mem_of_mem_ring {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) : f ∈ L := by
  obtain ⟨B, hB, hR⟩ := C.aff
  rw [← SetLike.mem_coe, hR] at hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf
  exact div_mem ((hB.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩)
    ((hB.2.2 h).2 ⟨h, hh, 1, one_mem _, (div_one h).symm⟩)

theorem inv_mem_ring_of_norm_eq_one {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) (h1 : ‖f‖ = 1) :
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

noncomputable def chartCoordPreimage (Z : LaterGaussExtension Y) (i : Fin Z.R₁.r) : adjoinParams (adjoinParams K ![Y.u]) Z.b :=
  Classical.choose (AlgHom.mem_fieldRange.1 (mem_of_mem_ring Z.R₁ (Z.R₁.x_mem i).1))

theorem extensionEmbedding_chartCoordPreimage (Z : LaterGaussExtension Y) (i : Fin Z.R₁.r) : Z.Qb (chartCoordPreimage Z i) = Z.R₁.x i :=
  Classical.choose_spec (AlgHom.mem_fieldRange.1 (mem_of_mem_ring Z.R₁ (Z.R₁.x_mem i).1))

theorem boundaryCoord_eq_map_chartCoordPreimage {Z : LaterGaussExtension Y} {ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω} {C' : ValuationChart (normValuation Ω) ϑ.fieldRange}
    (hr : C'.r = Z.R₁.r) (hX : ∀ i, SpecializationTransports Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) (i : Fin C'.r) :
    C'.x i = ϑ (chartCoordPreimage Z (Fin.cast hr i)) := by
  obtain ⟨f, hf1, hf2⟩ := hX i
  have : f = chartCoordPreimage Z (Fin.cast hr i) := Z.Qb.toRingHom.injective (by
    show Z.Qb f = Z.Qb (chartCoordPreimage Z (Fin.cast hr i)); rw [hf1, extensionEmbedding_chartCoordPreimage])
  rw [← hf2, this]

theorem prod_boundaryCoord_zpow_eq_map {Z : LaterGaussExtension Y} {ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω} {C' : ValuationChart (normValuation Ω) ϑ.fieldRange}
    (hr : C'.r = Z.R₁.r) (hX : ∀ i, SpecializationTransports Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) (a : Fin Z.R₁.r → ℤ) :
    ∏ i, C'.x i ^ a (Fin.cast hr i) = ϑ (∏ l, chartCoordPreimage Z l ^ a l) := by
  rw [map_prod]
  simp_rw [map_zpow₀, boundaryCoord_eq_map_chartCoordPreimage hr hX]
  exact Fintype.prod_equiv (finCongr hr) _ _ (fun i => rfl)

theorem extensionEmbedding_prod_zpow_chartCoordPreimage (Z : LaterGaussExtension Y) (a : Fin Z.R₁.r → ℤ) : Z.Qb (∏ l, chartCoordPreimage Z l ^ a l) = ∏ l, Z.R₁.x l ^ a l := by
  rw [map_prod]; simp_rw [map_zpow₀, extensionEmbedding_chartCoordPreimage]

theorem chartCoordPreimage_ne_zero (Z : LaterGaussExtension Y) (l : Fin Z.R₁.r) : chartCoordPreimage Z l ≠ 0 := by
  intro h
  have := extensionEmbedding_chartCoordPreimage Z l
  rw [h, map_zero] at this
  exact Z.R₁.valIndep.1 l this.symm

theorem exists_finset_isGroundMaximalIdealMultiple_map {Z : LaterGaussExtension Y} {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)} (hG : GeneratesChartRing Z H₀) {ι : Type*} [Fintype ι]
    (F : ι → adjoinParams (adjoinParams K ![Y.u]) Z.b) (hF : ∀ i, Z.R₁.IsGroundMaximalIdealMultiple (Z.Qb (F i))) :
    ∃ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b), ∀ ϑ, PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange,
      ChartRingEqLocalizationOfImage Z H₀ ϑ C' → BoundaryCoordEqImage Z ϑ C' → ∀ i, C'.IsGroundMaximalIdealMultiple (ϑ (F i)) := by
  choose ϖ hϖ g hg he using hF
  obtain ⟨H, hH⟩ := exists_finset_map_mem_ring_and_norm_eq_of_family hG (fun i => F i * (algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) (ϖ i))⁻¹) (fun i => by
    rw [map_mul, map_inv₀, AlgHom.commutes, he i]
    by_cases h0 : algebraMap k Ω (ϖ i) = 0
    · rw [h0, zero_mul, zero_mul]; exact zero_mem _
    · rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]; exact hg i)
  refine ⟨H, fun ϑ hK C' hR _ i => ⟨ϖ i, hϖ i, _, (hH ϑ hK C' hR i).1, ?_⟩⟩
  rw [map_mul, map_inv₀, AlgHom.commutes]
  by_cases h0 : algebraMap k Ω (ϖ i) = 0
  · have hF0 : F i = 0 := Z.Qb.toRingHom.injective (by
      show Z.Qb (F i) = Z.Qb 0; rw [he i, h0, zero_mul, map_zero])
    rw [hF0, map_zero, zero_mul, mul_zero]
  · rw [mul_comm (ϑ (F i)), ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

theorem exists_finset_isMonomial_map {Z : LaterGaussExtension Y} {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)} (hG : GeneratesChartRing Z H₀) {ι : Type*} [Fintype ι]
    (F : ι → adjoinParams (adjoinParams K ![Y.u]) Z.b) (hF : ∀ i, Z.R₁.IsMonomial (Z.Qb (F i))) :
    ∃ H : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b), ∀ ϑ, PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange,
      ChartRingEqLocalizationOfImage Z H₀ ϑ C' → BoundaryCoordEqImage Z ϑ C' → ∀ i, ∃ (γ : k) (ε : Ω) (e : Fin C'.r → ℤ), γ ≠ 0 ∧ ε ∈ C'.R ∧ ‖ε‖ = 1 ∧
        ϑ (F i) = algebraMap k Ω γ * ε * ∏ l, C'.x l ^ e l := by
  choose γ hγ e he h1 a ha using hF
  have hne : ∀ i, algebraMap k Ω (γ i) * ∏ l, Z.R₁.x l ^ a i l ≠ 0 := fun i =>
    mul_ne_zero ((map_ne_zero _).2 (hγ i))
      (Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (Z.R₁.valIndep.1 l)))
  have hq : ∀ i, Z.Qb (F i / (algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) (γ i) * ∏ l, chartCoordPreimage Z l ^ a i l)) = e i := fun i => by
    rw [map_div₀, map_mul, AlgHom.commutes, extensionEmbedding_prod_zpow_chartCoordPreimage, ha i, mul_right_comm, mul_div_cancel_left₀ _ (hne i)]
  obtain ⟨H, hH⟩ := exists_finset_map_mem_ring_and_norm_eq_of_family hG
    (fun i => F i / (algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) (γ i) * ∏ l, chartCoordPreimage Z l ^ a i l)) (fun i => by
      rw [hq i]; exact he i)
  refine ⟨H, fun ϑ hK C' hR ⟨hr, hX⟩ i => ?_⟩
  obtain ⟨hm, hn⟩ := hH ϑ hK C' hR i
  refine ⟨γ i, ϑ (F i / (algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) (γ i) * ∏ l, chartCoordPreimage Z l ^ a i l)),
    fun l => a i (Fin.cast hr l), hγ i, hm, ?_, ?_⟩
  · rw [hn, hq i]
    have := h1 i; rw [normValuation_apply] at this
    rw [← coe_nnnorm, this]; rfl
  · have hγL : algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) (γ i) ≠ 0 := (map_ne_zero _).2 (hγ i)
    have hPL : ∏ l, chartCoordPreimage Z l ^ a i l ≠ 0 := Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (chartCoordPreimage_ne_zero Z l))
    have e0 : F i = algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) (γ i) *
        (F i / (algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) (γ i) * ∏ l, chartCoordPreimage Z l ^ a i l)) * ∏ l, chartCoordPreimage Z l ^ a i l := by
      field_simp
    rw [prod_boundaryCoord_zpow_eq_map hr hX, ← AlgHom.commutes ϑ (γ i), ← map_mul, ← map_mul, ← e0]

end MemHenselizationPushedChart
end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
