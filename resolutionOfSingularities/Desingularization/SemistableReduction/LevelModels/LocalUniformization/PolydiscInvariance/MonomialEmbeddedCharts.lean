import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IsometricEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NormOfAlgebraMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FGOfEssFiniteType
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundaryMonomials
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

section
variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : SeminormPoint vk K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

theorem normValuation_eq_one_iff {x : Ω} : normValuation Ω x = 1 ↔ ‖x‖ = 1 := by
  show ‖x‖₊ = 1 ↔ _
  rw [← NNReal.coe_inj]; simp

theorem normValuation_le_one_iff {x : Ω} : normValuation Ω x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  show ‖x‖₊ ≤ 1 ↔ _
  rw [← NNReal.coe_le_coe]; simp

theorem normValuation_lt_one_iff {x : Ω} : normValuation Ω x < 1 ↔ ‖x‖ < 1 := by
  show ‖x‖₊ < 1 ↔ _
  rw [← NNReal.coe_lt_coe]; simp

theorem isUnitIn_iff (C : FramedSemistableRing η) {g : K} : IsUnitIn C.R g ↔ g ∈ C.R ∧ η.v g = 1 := by
  constructor
  · intro h
    exact ⟨h.1, le_antisymm (C.cen.2 g h.1).1 (not_lt.1 fun hl => ((C.cen.2 g h.1).2.1 hl) h)⟩
  · rintro ⟨hg, h1⟩
    by_contra hn
    have := (C.cen.2 g hg).2.2 hn
    linarith

theorem prod_boundaryCoord_zpow_ne_zero (C : FramedSemistableRing η) (a : Fin C.r → ℤ) : ∏ i, C.x i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.x_ne i)

theorem prod_frameCoord_zpow_eq_one (C : FramedSemistableRing η) (hs0 : C.s = 0) (b : Fin C.s → ℤ) : ∏ j, C.x' j ^ b j = 1 := by
  haveI : IsEmpty (Fin C.s) := by rw [hs0]; infer_instance
  exact Fintype.prod_empty _

theorem mem_span_iff_eq_mul_of_valuation_lt_one (C : FramedSemistableRing η) {f : K} : f ∈ span C.R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K c} ↔
    ∃ ϖ : k, vk ϖ < 1 ∧ ∃ g ∈ C.R, f = algebraMap k K ϖ * g := by
  constructor
  · intro hf
    change f ∈ Submodule.span C.R _ at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨c, hc, 1, C.R.one_mem, (mul_one _).symm⟩
    | zero => exact ⟨0, by simp, 0, C.R.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, g, hg, rfl⟩ := hx
      obtain ⟨c', hc', g', hg', rfl⟩ := hy
      rcases le_total (vk c') (vk c) with h | h
      · by_cases h0 : c = 0
        · have h1 : c' = 0 := by
            rw [h0, map_zero] at h; exact (Valuation.zero_iff vk).1 (le_antisymm h zero_le)
          exact ⟨0, by simp, 0, C.R.zero_mem, by simp [h0, h1]⟩
        · have hq : vk (c' / c) ≤ 1 := by
            rw [map_div₀]; exact div_le_one_of_le₀ h zero_le
          have hc0 : algebraMap k K c ≠ 0 := (map_ne_zero _).2 h0
          refine ⟨c, hc, g + algebraMap k K (c' / c) * g', C.R.add_mem hg
            (C.R.mul_mem (C.R.algebraMap_mem (⟨c' / c, (Valuation.mem_integer_iff _ _).2 hq⟩ : vk.integer)) hg'), ?_⟩
          rw [map_div₀]; field_simp; try ring
      · by_cases h0 : c' = 0
        · have h1 : c = 0 := by
            rw [h0, map_zero] at h; exact (Valuation.zero_iff vk).1 (le_antisymm h zero_le)
          exact ⟨0, by simp, 0, C.R.zero_mem, by simp [h0, h1]⟩
        · have hq : vk (c / c') ≤ 1 := by
            rw [map_div₀]; exact div_le_one_of_le₀ h zero_le
          have hc0 : algebraMap k K c' ≠ 0 := (map_ne_zero _).2 h0
          refine ⟨c', hc', algebraMap k K (c / c') * g + g', C.R.add_mem
            (C.R.mul_mem (C.R.algebraMap_mem (⟨c / c', (Valuation.mem_integer_iff _ _).2 hq⟩ : vk.integer)) hg) hg', ?_⟩
          rw [map_div₀]; field_simp; try ring
    | smul r x _ hx =>
      obtain ⟨c, hc, g, hg, rfl⟩ := hx
      refine ⟨c, hc, r * g, C.R.mul_mem r.2 hg, ?_⟩
      rw [Subalgebra.smul_def]; ring
  · rintro ⟨ϖ, hϖ, g, hg, rfl⟩
    have h := Submodule.smul_mem (Submodule.span C.R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K c}) (⟨g, hg⟩ : C.R)
      (Submodule.subset_span ⟨ϖ, hϖ, rfl⟩)
    change _ ∈ Submodule.span C.R _
    rw [Subalgebra.smul_def, smul_eq_mul] at h
    rwa [mul_comm] at h

variable {C : FramedSemistableRing η} {C' : ValuationChart (normValuation Ω) L}

theorem apply_mem_ring_iff (hR : (C'.R : Set Ω) = P '' (C.R : Set K)) {f : K} : P f ∈ C'.R ↔ f ∈ C.R := by
  constructor
  · intro h
    have : P f ∈ (C'.R : Set Ω) := h
    rw [hR] at this
    obtain ⟨g, hg, hgf⟩ := this
    rwa [← P.toRingHom.injective hgf]
  · intro h
    have : P f ∈ (C'.R : Set Ω) := by rw [hR]; exact ⟨f, h, rfl⟩
    exact this

theorem prod_boundaryCoord_zpow_eq_map {hr : C'.r = C.r} (hx : ∀ i, C'.x i = P (C.x (Fin.cast hr i))) (a' : Fin C'.r → ℤ) :
    ∏ i, C'.x i ^ a' i = P (∏ j, C.x j ^ a' (Fin.cast hr.symm j)) := by
  rw [map_prod]
  simp only [map_zpow₀, hx]
  exact Fintype.prod_equiv (finCongr hr) _ _ (fun i => by simp)

theorem map_prod_boundaryCoord_zpow {hr : C'.r = C.r} (hx : ∀ i, C'.x i = P (C.x (Fin.cast hr i))) (a : Fin C.r → ℤ) :
    P (∏ j, C.x j ^ a j) = ∏ i, C'.x i ^ a (Fin.cast hr i) := by
  rw [prod_boundaryCoord_zpow_eq_map hx]
  simp

theorem isMonomial_iff (hP : IsIsometricEmbedding η P) (hrel : IsImageChart P C C') (hs0 : C.s = 0) (f : K) : C.IsMonomial f ↔ C'.IsMonomial (P f) := by
  obtain ⟨hR, hr, -, -, hx, -, -⟩ := hrel
  constructor
  · rintro ⟨γ, a, b, hγ, hu⟩
    rw [prod_frameCoord_zpow_eq_one C hs0 b, mul_one] at hu
    obtain ⟨hm, h1⟩ := (isUnitIn_iff C).1 hu
    have hX := prod_boundaryCoord_zpow_ne_zero C a
    have hγ' : algebraMap k K γ ≠ 0 := (map_ne_zero _).2 hγ
    refine ⟨γ, hγ, P (f / (algebraMap k K γ * ∏ i, C.x i ^ a i)), (apply_mem_ring_iff hR).2 hm, ?_, fun i => a (Fin.cast hr i), ?_⟩
    · rw [normValuation_eq_one_iff, hP.2.1, h1]
    · rw [← map_prod_boundaryCoord_zpow hx, ← P.commutes, ← map_mul, ← map_mul]
      congr 1
      rw [mul_comm (algebraMap k K γ) (f / (algebraMap k K γ * ∏ i, C.x i ^ a i)), mul_assoc,
        div_mul_cancel₀ _ (mul_ne_zero hγ' hX)]
  · rintro ⟨γ, hγ, e, he, he1, a', hf⟩
    have he' : e ∈ (C'.R : Set Ω) := he
    rw [hR] at he'
    obtain ⟨e₀, he₀, rfl⟩ := he'
    refine ⟨γ, fun j => a' (Fin.cast hr.symm j), fun _ => 0, hγ, ?_⟩
    rw [prod_boundaryCoord_zpow_eq_map hx, ← P.commutes, ← map_mul, ← map_mul] at hf
    have hf' := P.toRingHom.injective hf
    have hX := prod_boundaryCoord_zpow_ne_zero C (fun j => a' (Fin.cast hr.symm j))
    have hγ' : algebraMap k K γ ≠ 0 := (map_ne_zero _).2 hγ
    have : f / (algebraMap k K γ * (∏ j, C.x j ^ a' (Fin.cast hr.symm j)) * ∏ j, C.x' j ^ (fun _ => (0 : ℤ)) j) = e₀ := by
      simp only [zpow_zero, Finset.prod_const_one, mul_one]
      rw [hf', mul_comm (algebraMap k K γ) e₀, mul_assoc, mul_div_assoc, div_self (mul_ne_zero hγ' hX), mul_one]
    rw [this, isUnitIn_iff]
    refine ⟨he₀, ?_⟩
    rw [← hP.2.1, ← normValuation_eq_one_iff]
    exact he1

end

section
variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : SeminormPoint vk K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} {C : FramedSemistableRing η} {C' : ValuationChart (normValuation Ω) L}

theorem isAdaptedMonomial_iff (hP : IsIsometricEmbedding η P) (hrel : IsImageChart P C C') (hcomp : ∀ c : k, ‖algebraMap k Ω c‖ = vk c)
    (hs0 : C.s = 0) (f : K) : C.IsAdaptedMonomial f ↔ C'.IsAdaptedMonomial (P f) := by
  have hmon := isMonomial_iff hP hrel hs0 f
  obtain ⟨hR, hr, -, -, hx, -, -⟩ := hrel
  unfold FramedSemistableRing.IsAdaptedMonomial ValuationChart.IsAdaptedMonomial ValuationChart.IsGroundMaximalIdealMultiple
  rw [hmon, normValuation_le_one_iff, normValuation_lt_one_iff, hP.2.1, apply_mem_ring_iff hR]
  refine and_congr_right fun _ => and_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [mem_span_iff_eq_mul_of_valuation_lt_one]
  constructor
  · rintro ⟨ϖ, hϖ, g, hg, rfl⟩
    refine ⟨ϖ, ?_, P g, (apply_mem_ring_iff hR).2 hg, by rw [map_mul, P.commutes]⟩
    rw [normValuation_lt_one_iff, hcomp]; exact_mod_cast hϖ
  · rintro ⟨ϖ, hϖ, z, hz, hfz⟩
    have hz' : z ∈ (C'.R : Set Ω) := hz
    rw [hR] at hz'
    obtain ⟨g, hg, rfl⟩ := hz'
    refine ⟨ϖ, ?_, g, hg, P.toRingHom.injective ?_⟩
    · rw [normValuation_lt_one_iff, hcomp] at hϖ; exact_mod_cast hϖ
    · show P f = P (algebraMap k K ϖ * g)
      rw [map_mul, P.commutes]; exact hfz

theorem mem_adjoin_image_iff (hcomp : ∀ c : k, ‖algebraMap k Ω c‖ = vk c) (A : Subalgebra vk.integer K) {z : Ω} :
    z ∈ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (P '' (A : Set K)) ↔ ∃ a ∈ A, P a = z := by
  constructor
  · intro hz
    let B : Subalgebra (groundValuationRing k (normValuation Ω)) Ω :=
      { carrier := P '' (A : Set K)
        mul_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, A.mul_mem ha hb, map_mul P a b⟩
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, A.add_mem ha hb, map_add P a b⟩
        algebraMap_mem' := fun c => by
          have h1 : normValuation Ω (algebraMap k Ω (c : k)) ≤ 1 := c.2
          have h2 : ‖algebraMap k Ω (c : k)‖ ≤ 1 := normValuation_le_one_iff.1 h1
          rw [hcomp] at h2
          have h3 : vk (c : k) ≤ 1 := by exact_mod_cast h2
          exact ⟨algebraMap k K (c : k), A.algebraMap_mem (⟨(c : k), (Valuation.mem_integer_iff _ _).2 h3⟩ : vk.integer),
            P.commutes _⟩ }
    exact (Algebra.adjoin_le (fun y hy => hy) : Algebra.adjoin (groundValuationRing k (normValuation Ω)) (P '' (A : Set K)) ≤ B) hz
  · rintro ⟨a, ha, rfl⟩
    exact Algebra.subset_adjoin ⟨a, ha, rfl⟩

theorem hasMonomialDenominators_iff (hP : IsIsometricEmbedding η P) (hrel : IsImageChart P C C') (hcomp : ∀ c : k, ‖algebraMap k Ω c‖ = vk c)
    (hs0 : C.s = 0) (A : Subalgebra vk.integer K) :
    C.HasMonomialDenominators A ↔ C'.HasMonomialDenominatorsOver (Algebra.adjoin (groundValuationRing k (normValuation Ω)) (P '' (A : Set K))) := by
  have hR := hrel.1
  have hmem := fun z => mem_adjoin_image_iff (P := P) hcomp A (z := z)
  unfold FramedSemistableRing.HasMonomialDenominators ValuationChart.HasMonomialDenominatorsOver
  constructor
  · rintro ⟨hA, hd⟩
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := (hmem z).1 hz
      exact (apply_mem_ring_iff hR).2 (hA ha)
    · intro z hz
      have hz' : z ∈ (C'.R : Set Ω) := hz
      rw [hR] at hz'
      obtain ⟨f, hf, rfl⟩ := hz'
      obtain ⟨b, hb, hbm, hfb⟩ := hd f hf
      refine ⟨P b, (hmem _).2 ⟨b, hb, rfl⟩, (isMonomial_iff hP hrel hs0 b).1 hbm, ?_⟩
      rw [← map_mul]
      exact (hmem _).2 ⟨_, hfb, rfl⟩
  · rintro ⟨hA, hd⟩
    refine ⟨fun a ha => (apply_mem_ring_iff hR).1 (hA ((hmem _).2 ⟨a, ha, rfl⟩)), ?_⟩
    intro f hf
    obtain ⟨z, hz, hzm, hfz⟩ := hd (P f) ((apply_mem_ring_iff hR).2 hf)
    obtain ⟨b, hb, rfl⟩ := (hmem z).1 hz
    refine ⟨b, hb, (isMonomial_iff hP hrel hs0 b).2 hzm, ?_⟩
    rw [← map_mul] at hfz
    obtain ⟨c, hc, hcf⟩ := (hmem _).1 hfz
    rwa [← P.toRingHom.injective hcf]

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundaryMonomials

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem embeddedChartCorrespondence : EmbeddedChartCorrespondence vk := by
  intro K _ _ Ω _ _ _ _ η P L C C' hP _ hs0 hrel
  exact ⟨BoundaryMonomials.isMonomial_iff hP hrel hs0, BoundaryMonomials.isAdaptedMonomial_iff hP hrel (IsIsometricEmbedding.norm_algebraMap hP) hs0, BoundaryMonomials.hasMonomialDenominators_iff hP hrel (IsIsometricEmbedding.norm_algebraMap hP) hs0⟩

theorem pointWithTopRingIsValuation : PointWithTopRingIsValuation vk := by
  intro K _ _ η hR hk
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
    exact (Real.toNNReal_le_toNNReal (η.add x (hmem x) y (hmem y))).trans (Monotone.map_max (fun _ _ h => Real.toNNReal_le_toNNReal h)).le
  · intro c
    show (η.v (algebraMap k K c)).toNNReal = vk c
    rw [hk c]; simp

theorem intermediateFieldEssFiniteType : (IntermediateFieldEssFiniteType (k := k)) := by
  intro K _ _ hK K₀
  have := hK
  exact IntermediateField.essFiniteType_iff.2 (BoundaryMonomials.fg_of_essFiniteType K₀)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
