import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.ValuedFunctionFields
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.IndependentExtensionRing
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.FractionLattice
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.AdjoinFieldSpan
open IntermediateField
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]

noncomputable def transcendenceBasisMap {n : ℕ} (τb : Fin n → tiltIntegers p w) (M : ℕ) (i : Fin n) : tiltMaximalIdeal p w := inclusionMap p w (tiltPthRoot M (τb i))

noncomputable def fieldMap (k : Type u) [Field k] [Algebra k Ω] {n : ℕ} (τb : Fin n → tiltIntegers p w) (M : ℕ) :
    IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w) := adjoin (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (Set.range (transcendenceBasisMap τb M))

noncomputable def baseEmbedding (k : Type u) [Field k] [Algebra k Ω] {n : ℕ} (τb : Fin n → tiltIntegers p w) :
    IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w) := ⨆ M, fieldMap k τb M

variable {n : ℕ} {τb : Fin n → tiltIntegers p w}

theorem truncatedMonic_mem_baseExtension (M : ℕ) (i : Fin n) : transcendenceBasisMap τb M i ∈ baseEmbedding k τb :=
  (le_iSup (fun M => fieldMap k τb M) M) (subset_adjoin _ _ ⟨i, rfl⟩)

theorem root_of_truncatedMonic (N M : ℕ) (i : Fin n) : TiltOfAlgebraicClosure.root p N (transcendenceBasisMap τb M i) = transcendenceBasisMap τb (N + M) i := by
  unfold transcendenceBasisMap
  rw [TiltOfAlgebraicClosure.pthRoot_algebraMap, rootComponent_rootComponent]

theorem aeval_minpoly_root_eq_zero (N M : ℕ) {z : tiltMaximalIdeal p w} (hz : z ∈ fieldMap k τb M) : TiltOfAlgebraicClosure.root p N z ∈ fieldMap k τb (N + M) := by
  induction hz using adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [root_of_truncatedMonic]
    exact subset_adjoin _ _ ⟨i, rfl⟩
  | algebraMap c =>
    have : TiltOfAlgebraicClosure.root p N (algebraMap (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w) c) ∈ TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k :=
      TiltOfAlgebraicClosure.MemTiltSubring.pthRoot c.2 N
    exact (fieldMap k τb (N + M)).algebraMap_mem ⟨_, this⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem minpoly_mono : Monotone (fieldMap k τb) := by
  refine monotone_nat_of_le_succ fun M => ?_
  refine adjoin_le_iff.2 ?_
  rintro _ ⟨i, rfl⟩
  have : transcendenceBasisMap τb M i = transcendenceBasisMap τb (M + 1) i ^ p := by
    unfold transcendenceBasisMap
    rw [← map_pow, rootComponent_succ_pow]
  rw [this]
  show transcendenceBasisMap τb (M + 1) i ^ p ∈ fieldMap k τb (M + 1)
  exact pow_mem (subset_adjoin (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (Set.range (transcendenceBasisMap τb (M + 1))) (Set.mem_range_self i)) p

theorem mem_baseExtension_iff {z : tiltMaximalIdeal p w} : z ∈ baseEmbedding k τb ↔ ∃ M, z ∈ fieldMap k τb M := by
  unfold baseEmbedding
  have hd : Directed (· ≤ ·) (fieldMap k τb) := minpoly_mono.directed_le
  rw [← SetLike.mem_coe, coe_iSup_of_directed hd]
  simp

theorem root_mem_baseExtension (N : ℕ) {z : tiltMaximalIdeal p w} (hz : z ∈ baseEmbedding k τb) : TiltOfAlgebraicClosure.root p N z ∈ baseEmbedding k τb := by
  obtain ⟨M, hM⟩ := mem_baseExtension_iff.1 hz
  exact mem_baseExtension_iff.2 ⟨N + M, aeval_minpoly_root_eq_zero N M hM⟩

theorem coe_root_eq (N : ℕ) (z : tiltIntegers p w) : (pthRoot N z : Ω) = untiltField p w (inclusionMap p w (tiltPthRoot N z)) := by
  rw [untiltField_algebraMap]; rfl

theorem exists_approx_in_limitValuationRing [IsAlgClosed k] {y : tiltIntegers p w} (hy : y ∈ limitValuation (baseField k τb) τb) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ z ∈ baseEmbedding k τb, tiltFieldValuation p w (inclusionMap p w y - z) < ε := by
  obtain ⟨pb, hpb, hsh⟩ := TiltOfAlgebraicClosure.exists_sharp_eq_of_mem_tilt (p := p) (w := w) (p : k)
  rw [map_natCast] at hsh
  have hTiltMemBaseEmbedding : ∀ z ∈ TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k, z ∈ (baseEmbedding k τb).toSubfield := fun z hz => (baseEmbedding k τb).algebraMap_mem ⟨z, hz⟩
  obtain ⟨B, hB1, hB2⟩ := exists_isValueIndependent_isResidueAlgIndependent (TiltOfAlgebraicClosure.isTilt p w) MixedCharValuedField.wp_lt MixedCharValuedField.wp_ne (EE := (baseEmbedding k τb).toSubfield)
    (fun N z hz => root_mem_baseExtension N hz) (hTiltMemBaseEmbedding pb hpb) hsh
  let B' : IntermediateField k Ω := B.toIntermediateField fun c => by
    obtain ⟨z, hz, h⟩ := TiltOfAlgebraicClosure.exists_sharp_eq_of_mem_tilt (p := p) (w := w) c
    rw [← h]; exact hB1 z (hTiltMemBaseEmbedding z hz)
  have htau : ∀ N i, tauPow τb N i ∈ B' := by
    intro N i
    show (pthRoot N (τb i) : Ω) ∈ B
    rw [coe_root_eq]
    exact hB1 _ (truncatedMonic_mem_baseExtension N i)
  have hlev : ∀ M, level (baseField k τb) τb M ≤ B' := by
    intro M
    induction M with
    | zero =>
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      exact htau 0 i
    | succ M ih =>
      refine sup_le ih (adjoin_le_iff.2 ?_)
      rintro _ ⟨i, rfl⟩
      exact htau (M + 1) i
  obtain ⟨N, hN⟩ := exists_sqrtNormP_pow_lt (p := p) (w := w) hε
  obtain ⟨a, ha, h1⟩ := hy N
  have ha1 : w a ≤ 1 := valuation_le_one_of_half (norm_root_le_one N y) h1
  obtain ⟨z, hz, hz1, h2⟩ := hB2 a ((iSup_le hlev : (⨆ M, level (baseField k τb) τb M) ≤ B') ha) ha1
  obtain ⟨z₀, rfl⟩ := integers_fracValuation.exists_of_le_one hz1
  refine ⟨inclusionMap p w (z₀ ^ p ^ N), by rw [map_pow]; exact pow_mem hz _, ?_⟩
  rw [← map_sub, fracValuation_algebraMap]
  refine lt_of_le_of_lt ((norm_root_sub_le_iff N y (z₀ ^ p ^ N)).1 ?_) hN
  have h3 : (pthRoot N (z₀ ^ p ^ N) : Ω) = TiltOfAlgebraicClosure.sharp p w (algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) z₀) := by
    rw [root_pow_apply, root_pow, TiltOfAlgebraicClosure.sharpMap_apply, untiltField_algebraMap]; rfl
  rw [h3]
  have : (pthRoot N y : Ω) - TiltOfAlgebraicClosure.sharp p w (algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) z₀) =
      ((pthRoot N y : Ω) - a) + (a - TiltOfAlgebraicClosure.sharp p w (algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) z₀)) := by ring
  rw [this]
  exact (w.map_add _ _).trans (max_le h1 (h2.trans norm_p_le_sqrtNormP))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
