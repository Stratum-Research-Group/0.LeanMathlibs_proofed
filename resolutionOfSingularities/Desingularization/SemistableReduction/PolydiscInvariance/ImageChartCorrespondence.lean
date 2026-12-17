import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.LocalUniformizationDefs
import Desingularization.AlgebraicIndependence.EssFiniteTypeIntermediateField
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.MonomialCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

section
variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

theorem normValuation_eq_one_iff {x : Ω} : normValuation Ω x = 1 ↔ ‖x‖ = 1 := by
  show ‖x‖₊ = 1 ↔ _
  rw [← NNReal.coe_inj]; simp

theorem normValuation_le_one_iff {x : Ω} : normValuation Ω x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  show ‖x‖₊ ≤ 1 ↔ _
  rw [← NNReal.coe_le_coe]; simp

theorem normValuation_lt_one_iff {x : Ω} : normValuation Ω x < 1 ↔ ‖x‖ < 1 := by
  show ‖x‖₊ < 1 ↔ _
  rw [← NNReal.coe_lt_coe]; simp

theorem isUnitIn_ring_iff (C : LogCoordinateSystem η) {g : K} : Desingularization.LogRegularModels.IsUnitIn C.R g ↔ g ∈ C.R ∧ η.v g = 1 := by
  constructor
  · intro h
    exact ⟨h.1, le_antisymm (C.cen.2 g h.1).1 (not_lt.1 fun hl => ((C.cen.2 g h.1).2.1 hl) h)⟩
  · rintro ⟨hg, h1⟩
    by_contra hn
    have := (C.cen.2 g hg).2.2 hn
    linarith

theorem prod_monomialCoord_zpow_ne_zero (C : LogCoordinateSystem η) (a : Fin C.r → ℤ) : ∏ i, C.x i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.x_ne i)

variable {C : LogCoordinateSystem η} {C' : MonomialChart (normValuation Ω) L}

theorem apply_mem_localRing_iff (hR : (C'.R : Set Ω) = P '' (C.R : Set K)) {f : K} : P f ∈ C'.R ↔ f ∈ C.R := by
  constructor
  · intro h
    have : P f ∈ (C'.R : Set Ω) := h
    rw [hR] at this
    obtain ⟨g, hg, hgf⟩ := this
    rwa [← P.toRingHom.injective hgf]
  · intro h
    have : P f ∈ (C'.R : Set Ω) := by rw [hR]; exact ⟨f, h, rfl⟩
    exact this

theorem prod_monomialCoordinates_zpow_eq_map {hr : C'.r = C.r} (hx : ∀ i, C'.x i = P (C.x (Fin.cast hr i))) (a' : Fin C'.r → ℤ) :
    ∏ i, C'.x i ^ a' i = P (∏ j, C.x j ^ a' (Fin.cast hr.symm j)) := by
  rw [map_prod]
  simp only [map_zpow₀, hx]
  exact Fintype.prod_equiv (finCongr hr) _ _ (fun i => by simp)

theorem map_prod_monomialCoord_zpow_eq {hr : C'.r = C.r} (hx : ∀ i, C'.x i = P (C.x (Fin.cast hr i))) (a : Fin C.r → ℤ) :
    P (∏ j, C.x j ^ a j) = ∏ i, C'.x i ^ a (Fin.cast hr i) := by
  rw [prod_monomialCoordinates_zpow_eq_map hx]
  simp

theorem prod_monomialCoordinates_eq_map {hr : C'.r = C.r} (hx : ∀ i, C'.x i = P (C.x (Fin.cast hr i))) :
    ∏ i, C'.x i = P (∏ j, C.x j) := by
  rw [map_prod]
  simp only [hx]
  exact Fintype.prod_equiv (finCongr hr) _ _ (fun i => by simp)

theorem isMonomial_iff (hP : IsIsometricEmbedding η P) (hrel : IsImageChart P C C') (f : K) : C.IsMonomial f ↔ C'.IsMonomial (P f) := by
  obtain ⟨hR, hr, -, -, hx, -, -⟩ := hrel
  constructor
  · rintro ⟨a, hu⟩
    obtain ⟨hm, h1⟩ := (isUnitIn_ring_iff C).1 hu
    refine ⟨P (f / ∏ i, C.x i ^ a i), (apply_mem_localRing_iff hR).2 hm, ?_, fun i => a (Fin.cast hr i), ?_⟩
    · rw [normValuation_eq_one_iff, hP.2, h1]
    · rw [← map_prod_monomialCoord_zpow_eq hx, ← map_mul, div_mul_cancel₀ _ (prod_monomialCoord_zpow_ne_zero C a)]
  · rintro ⟨e, he, he1, a', hf⟩
    have he' : e ∈ (C'.R : Set Ω) := he
    rw [hR] at he'
    obtain ⟨e₀, he₀, rfl⟩ := he'
    refine ⟨fun j => a' (Fin.cast hr.symm j), ?_⟩
    rw [prod_monomialCoordinates_zpow_eq_map hx, ← map_mul] at hf
    have hf' := P.toRingHom.injective hf
    have : f / ∏ j, C.x j ^ a' (Fin.cast hr.symm j) = e₀ := by
      rw [hf', mul_div_cancel_right₀ _ (prod_monomialCoord_zpow_ne_zero C _)]
    rw [this, isUnitIn_ring_iff]
    refine ⟨he₀, ?_⟩
    rw [← hP.2, ← normValuation_eq_one_iff]
    exact he1

end

section
variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} {C : LogCoordinateSystem η} {C' : MonomialChart (normValuation Ω) L}

theorem isAdaptedMonomial_iff (hP : IsIsometricEmbedding η P) (hrel : IsImageChart P C C') (f : K) : C.IsAdaptedMonomial f ↔ C'.IsAdaptedMonomial (P f) := by
  have hmon := isMonomial_iff hP hrel f
  obtain ⟨hR, hr, -, -, hx, -, -⟩ := hrel
  unfold LogCoordinateSystem.IsAdaptedMonomial MonomialChart.IsAdaptedMonomial MonomialChart.IsMultipleOfFullMonomial
  rw [hmon, normValuation_le_one_iff, normValuation_lt_one_iff, hP.2, prod_monomialCoordinates_eq_map hx, ← map_div₀, apply_mem_localRing_iff hR, apply_mem_localRing_iff hR]

theorem hasMonomialDenominators_iff (hP : IsIsometricEmbedding η P) (hrel : IsImageChart P C C') (A : Subalgebra k K) :
    C.HasMonomialDenominators A ↔ C'.HasMonomialDenominatorsOver (A.map P) := by
  have hR := hrel.1
  unfold LogCoordinateSystem.HasMonomialDenominators MonomialChart.HasMonomialDenominatorsOver
  constructor
  · rintro ⟨hA, hd⟩
    refine ⟨?_, ?_⟩
    · rintro z hz
      obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hz
      exact (apply_mem_localRing_iff hR).2 (hA ha)
    · intro z hz
      have hz' : z ∈ (C'.R : Set Ω) := hz
      rw [hR] at hz'
      obtain ⟨f, hf, rfl⟩ := hz'
      obtain ⟨b, hb, hbm, hfb⟩ := hd f hf
      refine ⟨P b, Subalgebra.mem_map.2 ⟨b, hb, rfl⟩, (isMonomial_iff hP hrel b).1 hbm, ?_⟩
      rw [← map_mul]
      exact Subalgebra.mem_map.2 ⟨_, hfb, rfl⟩
  · rintro ⟨hA, hd⟩
    refine ⟨fun a ha => (apply_mem_localRing_iff hR).1 (hA (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)), ?_⟩
    intro f hf
    obtain ⟨z, hz, hzm, hfz⟩ := hd (P f) ((apply_mem_localRing_iff hR).2 hf)
    obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 hz
    refine ⟨b, hb, (isMonomial_iff hP hrel b).2 hzm, ?_⟩
    rw [← map_mul] at hfz
    obtain ⟨c, hc, hcf⟩ := Subalgebra.mem_map.1 hfz
    rwa [← P.toRingHom.injective hcf]

end
end Desingularization.SemistableReduction.CubeTranslations.MonomialCoordinates

namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem imageChartCorrespondence : ImageChartCorrespondence k := by
  intro K _ _ Ω _ _ _ _ η P L C C' hP _ hrel
  exact ⟨MonomialCoordinates.isMonomial_iff hP hrel, MonomialCoordinates.isAdaptedMonomial_iff hP hrel, MonomialCoordinates.hasMonomialDenominators_iff hP hrel⟩

theorem pointIsValuation : PointIsValuation k := by
  intro K _ _ η hR
  have hmem : ∀ x, x ∈ η.R := fun x => hR ▸ Algebra.mem_top
  refine ⟨{ toFun := fun f => (η.v f).toNNReal
            map_zero' := ?_, map_one' := ?_, map_mul' := ?_, map_add_le_max' := ?_ },
    fun f => Real.coe_toNNReal _ (η.nonneg f), ?_⟩
  · show (η.v 0).toNNReal = 0
    rw [(η.supp 0 (hmem 0)).2 (fun h => h.2.1 rfl)]; simp
  · show (η.v 1).toNNReal = 1
    rw [η.one]; simp
  · intro x y
    show (η.v (x * y)).toNNReal = (η.v x).toNNReal * (η.v y).toNNReal
    rw [η.mul x (hmem x) y (hmem y), Real.toNNReal_mul (η.nonneg x)]
  · intro x y
    show (η.v (x + y)).toNNReal ≤ max (η.v x).toNNReal (η.v y).toNNReal
    exact (Real.toNNReal_le_toNNReal (η.add x (hmem x) y (hmem y))).trans
      (Monotone.map_max (fun _ _ h => Real.toNNReal_le_toNNReal h)).le
  · intro c hc
    show (η.v (algebraMap k K c)).toNNReal = 1
    have h1 := η.triv c
    have h2 := η.triv c⁻¹
    have hm : η.v (algebraMap k K c) * η.v (algebraMap k K c⁻¹) = 1 := by
      rw [← η.mul _ (hmem _) _ (hmem _), ← map_mul, mul_inv_cancel₀ hc, map_one, η.one]
    have h0 := η.nonneg (algebraMap k K c)
    have h0' := η.nonneg (algebraMap k K c⁻¹)
    have : η.v (algebraMap k K c) = 1 := le_antisymm h1 (by nlinarith)
    rw [this]; simp

theorem intermediateFieldEssFiniteType : IntermediateFieldEssFiniteType k := by
  intro K _ _ hK K₀
  have := hK
  exact IntermediateField.essFiniteType_iff.2 (Desingularization.LocalCoordinates.AdjoinRepresentation.intermediateField_fg_of_essFiniteType K₀)

end Desingularization.SemistableReduction.CubeTranslations
