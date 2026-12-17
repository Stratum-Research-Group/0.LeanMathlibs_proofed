import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.UniversalReductionProperties
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.FractionLattice
open IntermediateField
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

section
variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]

theorem compare_eq (N : ℕ) (z : tiltIntegers p w) : comparison p (untiltField p w) N (inclusionMap p w z) = (Tilting.pthRoot N z : Ω) := by
  rw [comparison, root_eq, TiltOfAlgebraicClosure.pthRoot_algebraMap, untiltField_algebraMap]; rfl

variable {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w}

theorem level_eq (hmem : ∀ i, untilt p w (τb i) ∈ L) (N : ℕ) :
    level p (untiltField p w) L (fun i => inclusionMap p w (τb i)) N = ValuationTower.level L τb N := by
  have h1 : ∀ N, level p (untiltField p w) L (fun i => inclusionMap p w (τb i)) N = L ⊔ adjoin k (Set.range (tauPow τb N)) := fun N => by
    have : (fun i => comparison p (untiltField p w) N (inclusionMap p w (τb i))) = tauPow τb N := funext fun i => compare_eq N (τb i)
    rw [level, this]
  rw [h1]
  induction N with
  | zero =>
    change L ⊔ adjoin k (Set.range (tauPow τb 0)) = L
    rw [sup_eq_left, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hmem i
  | succ N ih =>
    change L ⊔ adjoin k (Set.range (tauPow τb (N + 1))) = ValuationTower.level L τb N ⊔ adjoin k (Set.range (tauPow τb (N + 1)))
    rw [← ih, sup_assoc]
    congr 1
    symm
    rw [sup_eq_right, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← ValuationTower.generatorAt_succ_pow τb N i]
    exact pow_mem (subset_adjoin k (Set.range (tauPow τb (N + 1))) (Set.mem_range_self i)) p

theorem mem_flatValuationRing_iff (hmem : ∀ i, untilt p w (τb i) ∈ L) (z : tiltIntegers p w) :
    inclusionMap p w z ∈ IsFlatOverValuationRing p w (tiltFieldValuation p w) (untiltField p w) L (fun i => inclusionMap p w (τb i)) ↔ z ∈ valuationBound L τb := by
  constructor
  · rintro ⟨-, h⟩ N
    obtain ⟨a, ha, h'⟩ := h N
    rw [level_eq hmem] at ha
    rw [compare_eq] at h'
    exact ⟨a, ha, sq_le_iff.1 h'⟩
  · intro h
    refine ⟨by rw [fracValuation_algebraMap]; exact tiltValuation_le_one z, fun N => ?_⟩
    obtain ⟨a, ha, h'⟩ := h N
    exact ⟨a, by rw [level_eq hmem]; exact ha, by rw [compare_eq]; exact sq_le_iff.2 h'⟩

theorem mem_lattice_iff (h1 : ValuationRingData L τb) (z : tiltIntegers p w) : inclusionMap p w z ∈ lattice L τb ↔ z ∈ valuationBound L τb := by
  refine ⟨fun h => ?_, inclusion_mem_lattice⟩
  obtain ⟨a, ha, b, hb, hb0, hz⟩ := (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower.mem_lattice_iff _).1 h
  have hb' : tiltValuation p w b ≠ 0 := fun h => hb0 (tiltValuation_eq_zero.1 h)
  have hle : tiltFieldValuation p w (inclusionMap p w z) ≤ 1 := by rw [fracValuation_algebraMap]; exact tiltValuation_le_one z
  rw [hz, map_div₀, fracValuation_algebraMap, fracValuation_algebraMap, div_le_one₀ (pos_iff_ne_zero.2 hb')] at hle
  obtain ⟨u, hu, rfl⟩ := h1.valring a ha b hb hle
  rw [map_mul, mul_div_cancel_left₀ _ (inclusion_ne_zero hb0)] at hz
  rw [Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower.inclusion_injective hz]; exact hu

theorem exists_tiltDatum (hmem : ∀ i, untilt p w (τb i) ∈ L) {E : ℝ≥0} (h1 : ValuationRingData L τb) (h2 : DerivationBasis L τb E) :
    TiltingDatum p w (tiltFieldValuation p w) (untiltField p w) E L (fun i => inclusionMap p w (τb i)) (lattice L τb) where
  ring := by
    intro z hz
    obtain ⟨z', rfl⟩ := integers_fracValuation.exists_of_le_one hz
    exact (mem_lattice_iff h1 z').trans (mem_flatValuationRing_iff hmem z').symm
  closed := by
    intro z hz
    obtain ⟨y₀, hy₀, h0⟩ := hz 1 one_pos
    obtain ⟨z₁, hz₁⟩ := integers_fracValuation.exists_of_le_one h0.le
    have hmemV : z₁ ∈ valuationBound L τb := by
      refine h1.closed z₁ fun ε hε => ?_
      obtain ⟨y, hy, hyε⟩ := hz (min ε 1) (lt_min hε one_pos)
      have hle : tiltFieldValuation p w (y - y₀) ≤ 1 := by
        have : y - y₀ = (z - y₀) - (z - y) := by ring
        rw [this]
        exact (Valuation.map_sub _ _ _).trans (max_le h0.le (hyε.le.trans (min_le_right _ _)))
      obtain ⟨y', hy'⟩ := integers_fracValuation.exists_of_le_one hle
      have hy'V : y' ∈ valuationBound L τb := (mem_lattice_iff h1 y').1 (by
        change algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) y' ∈ lattice L τb
        rw [hy']; exact sub_mem hy hy₀)
      refine ⟨y', hy'V, ?_⟩
      rw [← fracValuation_algebraMap, map_sub, hz₁, hy']
      have : z - y₀ - (y - y₀) = z - y := by ring
      rw [this]
      exact hyε.trans_le (min_le_left _ _)
    have : z = y₀ + inclusionMap p w z₁ := by
      change z = y₀ + algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) z₁
      rw [hz₁]; ring
    rw [this]
    exact add_mem hy₀ (inclusion_mem_lattice hmemV)
  onto := by
    intro N a ha h1a
    rw [level_eq hmem] at ha
    obtain ⟨z, hz, h⟩ := h1.onto N a ha h1a
    exact ⟨inclusionMap p w z, (mem_flatValuationRing_iff hmem z).2 hz, by rw [compare_eq]; exact sq_le_iff.2 h⟩
  der := h2.der
  pbasis := by
    intro z hz
    obtain ⟨c, hc, h⟩ := h2.gen z hz
    refine ⟨c, hc, ?_⟩
    rw [h]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [monomialBound, map_prod, map_pow]

end

theorem semistableReduction_of_derivationBasis : SemistableReductionOfDerivationBasis.{u} := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmem h1 h2 => exists_tiltDatum hmem h1 h2

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications
