import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FormEtaleAndValuationExtension
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExtendedMaximalIdeal
import Mathlib.RingTheory.Valuation.LocalSubring
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {F : Type u} [Field F] [Algebra kk F]

theorem isLocalRing_of_add_mem_nonUnits (S : Subalgebra kk F)
    (hadd : ∀ a ∈ Desingularization.LogRegularModels.nonUnits S, ∀ b ∈ Desingularization.LogRegularModels.nonUnits S, a + b ∈ Desingularization.LogRegularModels.nonUnits S) : IsLocalRing S := by
  have hnu : ∀ a : S, ¬ IsUnit a → (a : F) ∈ Desingularization.LogRegularModels.nonUnits S := fun a ha =>
    ⟨a.2, fun ⟨_, h0, hi⟩ => ha (IsUnit.of_mul_eq_one (⟨_, hi⟩ : S) (Subtype.ext (by simp [h0])))⟩
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  have hab := hadd _ (hnu a ha) _ (hnu b hb)
  intro hu
  obtain ⟨w, hw⟩ := hu
  have h1 : ((a : F) + b) * ((↑w⁻¹ : S) : F) = 1 := by
    have := congrArg Subtype.val w.mul_inv
    rw [hw] at this
    simpa using this
  refine hab.2 ⟨hab.1, fun h0 => ?_, ?_⟩
  · rw [h0, zero_mul] at h1; exact zero_ne_one h1
  · rw [inv_eq_of_mul_eq_one_right h1]; exact (↑w⁻¹ : S).2

theorem exists_valuationRing_dominates (O : Subalgebra kk F) [IsLocalRing O] :
    ∃ V : Subalgebra kk F, (∀ z : F, z ∈ V ∨ z⁻¹ ∈ V) ∧ Desingularization.LogRegularModels.Dominates V O := by
  let L : LocalSubring F := @LocalSubring.mk F _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨B, hB⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hle' : ∀ z : F, z ∈ O → z ∈ B := fun z hz => hle hz
  let V : Subalgebra kk F := { B.toSubring with algebraMap_mem' := fun c => hle' _ (O.algebraMap_mem c) }
  refine ⟨V, fun z => B.mem_or_inv_mem z, fun z hz => hle' z hz, ?_⟩
  rintro f ⟨hfO, hfn⟩
  refine ⟨hle' f hfO, ?_⟩
  rintro ⟨-, hf0, hfi⟩
  apply hfn
  refine ⟨hfO, hf0, ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfO⟩) := by
    exact IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  obtain ⟨w, hw⟩ := hloc.map_nonunit _ hu
  have h1 : f * ((↑w⁻¹ : L.toSubring) : F) = 1 := by
    have := congrArg Subtype.val w.mul_inv
    rw [hw] at this
    simpa using this
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (↑w⁻¹ : L.toSubring).2
end

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.isVertical_of_dominates (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (S' : Subalgebra kk L.formField)
    (hpis : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S') (hd : Desingularization.LogRegularModels.Dominates S' (L.comapSubalgebra R)) : IsVertical g R := by
  refine ⟨R.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer), fun ⟨_, _, hi⟩ => ?_⟩
  obtain ⟨y, _, hy1, hπ⟩ := L.unif g.π (L.le g.π_mem) g.π_lt
  have hy0 : y ≠ 0 := by rintro rfl; exact g.π_ne (by simpa using hπ)
  have hy0' : algebraMap g.Eb K y ≠ 0 := (map_ne_zero _).2 hy0
  have hϖ0 : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
  have hpis0 : L.formUniformizer ≠ 0 := fun h0 => hϖ0 (by rw [← L.embedding_formUniformizer_eq_uniformizer, h0, map_zero])
  have heq : (algebraMap g.Eb K L.ϖ)⁻¹ = algebraMap g.Eb K y * (algebraMap g.Eb K g.π)⁻¹ := by
    rw [hπ, map_mul, mul_inv, mul_left_comm, mul_inv_cancel₀ hy0', mul_one]
  have hmem : L.incl L.formUniformizer⁻¹ ∈ R := by
    rw [map_inv₀, L.embedding_formUniformizer_eq_uniformizer, heq]
    exact R.mul_mem (R.algebraMap_mem (⟨y, hy1⟩ : g.vE.integer)) hi
  exact hpis.2 ⟨hpis.1, hpis0, hd.1 (show L.formUniformizer⁻¹ ∈ L.comapSubalgebra R from hmem)⟩
end

theorem dominatedPointUnique : DominatedPointUnique.{u} := by
  intro kk _ g K _ _ L X s S' hpis hadd R₁ hR₁ R₂ hR₂ hd₁ hd₂
  have := isLocalRing_of_add_mem_nonUnits S' hadd
  obtain ⟨O, hO, hdom⟩ := exists_valuationRing_dominates S'
  have hdn : L.comapSubalgebra R₁ = L.comapSubalgebra R₂ := s.var.2 _ (s.sub R₁ hR₁) _ (s.sub R₂ hR₂) O hO
    ⟨hd₁.1.trans hdom.1, hd₁.2.trans hdom.2⟩ ⟨hd₂.1.trans hdom.1, hd₂.2.trans hdom.2⟩
  calc R₁ = L.baseChangeLocalization (L.comapSubalgebra R₁) := s.lev R₁ hR₁ (L.isVertical_of_dominates R₁ S' hpis hd₁)
    _ = L.baseChangeLocalization (L.comapSubalgebra R₂) := by rw [hdn]
    _ = R₂ := (s.lev R₂ hR₂ (L.isVertical_of_dominates R₂ S' hpis hd₂)).symm

end Desingularization.SemistableReduction.LevelSubrings
