import Mathlib
import Foliation.Statement.RestatedComparisonBasic
import Foliation.Statement.RestatedComparisonGoodness
import Foliation.Statement.RestatedComparisonFacts

universe u

namespace Foliation.Statement.Restated

open IsLocalRing

section Rings
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem localizationAt_eq_localizationIn (S : Subalgebra k E) (M : Ideal S) (hM : M ≠ ⊤) :
    RationalCharts.localizationAt S M = localizationIn S M := by
  have h1 : (1 : S) ∉ M := fun h => hM ((Ideal.eq_top_iff_one M).2 h)
  apply le_antisymm
  · rw [RationalCharts.localizationAt, Algebra.adjoin_le_iff]
    rintro _ ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2))
      (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))
  · rw [localizationIn, Algebra.adjoin_le_iff]
    rintro _ (ha | ⟨b, hb, rfl⟩)
    · exact Algebra.subset_adjoin ⟨⟨_, ha⟩, 1, h1, by simp⟩
    · exact Algebra.subset_adjoin ⟨1, b, hb, by simp⟩

theorem dataLocalRing_eq {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (D : RationalCharts.UniformizationData k Ω E)
    (hp : D.supportPrime.IsPrime) : D.localRing = localizationIn D.A D.supportPrime :=
  localizationAt_eq_localizationIn D.A D.supportPrime hp.ne_top

theorem fractionFieldIn_eq (K : IntermediateField k E) (O : Subalgebra k E) (hOK : (O : Set E) ⊆ K)
    (hfrac : ∀ x ∈ K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) : fractionFieldIn O = K := by
  apply le_antisymm
  · rw [fractionFieldIn, IntermediateField.adjoin_le_iff]; exact hOK
  · intro x hx
    obtain ⟨a, ha, b, hb, _, rfl⟩ := hfrac x hx
    exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin _ _ ha)
      (IntermediateField.subset_adjoin _ _ hb)

theorem kummerField_eq (K : IntermediateField k E) (O : Subalgebra k E) (hO : fractionFieldIn O = K)
    {r' : ℕ} (n : Fin r' → E) (m : ℕ) : RationalCharts.kummerExtension K n m = kummerField O n m := by
  rw [RationalCharts.kummerExtension, kummerField, IntermediateField.restrictScalars_adjoin, hO, Set.union_assoc]

theorem onor_eq_normalizationIn (K : IntermediateField k E) (O : Subalgebra k E) (hO : fractionFieldIn O = K)
    {r' : ℕ} (n : Fin r' → E) (m : ℕ) :
    RationalCharts.kummerNormalization K O n m = normalizationIn O (kummerField O n m) := by
  rw [RationalCharts.kummerNormalization, normalizationIn, kummerField_eq K O hO]

end Rings

section TT
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem extendedFoliation_eq_span_extendedFoliation (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) :
    RationalCharts.extendedFoliation K F = Submodule.span E (extendedFoliation K F) := rfl

theorem foliationOverFractionField_le_extendedFoliation (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E) :
    ∀ θ ∈ foliationOverFractionField K F O, θ ∈ RationalCharts.extendedFoliation K F := by
  intro θ hθ
  have h : Submodule.span (fractionFieldIn O) (extendedFoliation K F) ≤
      (Submodule.span E (extendedFoliation K F)).restrictScalars (fractionFieldIn O) :=
    Submodule.span_le_restrictScalars _ _ _
  exact h hθ

theorem logarithmicFields_le_tTO (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E) {ι : Type*}
    (x : ι → O) : logarithmicFields K F O (fun i => (x i : E)) ≤ RationalCharts.logFoliationOn K F O x := by
  rintro X ⟨D, ⟨hD1, hD2, hD3⟩, hX⟩
  refine Submodule.mem_inf.2 ⟨fun i => ?_, ⟨D, foliationOverFractionField_le_extendedFoliation K F O D hD1, fun s => (hX s).symm⟩⟩
  obtain ⟨y, hy, h⟩ := hD3 i
  rw [Ideal.mem_span_singleton']
  refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
  simp [hX, h, mul_comm]

theorem tTO_le_logarithmicFields (hB3 : FractionSpanOfStable.{u}) [CharZero k] (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (O : Subalgebra k E) {ι : Type*} (x : ι → O) (halg : Algebra.IsAlgebraic K E) (hF : F.FG)
    (hK : ∀ z ∈ K, z ∈ fractionFieldIn O) :
    RationalCharts.logFoliationOn K F O x ≤ logarithmicFields K F O (fun i => (x i : E)) := by
  intro X hX
  obtain ⟨hlog, θ, hθ, hθX⟩ := Submodule.mem_inf.1 hX
  have hθO : ∀ s ∈ O, θ s ∈ O := fun s hs => by rw [hθX ⟨s, hs⟩]; exact (X ⟨s, hs⟩).2
  refine ⟨θ, ⟨hB3 k E K F O halg hF hK θ hθ hθO, hθO, fun i => ?_⟩, fun s => (hθX s).symm⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hlog i)
  refine ⟨c, c.2, ?_⟩
  rw [hθX (x i), ← hc]; simp [mul_comm]

theorem tTO_eq_logarithmicFields (hB3 : FractionSpanOfStable.{u}) [CharZero k] (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (O : Subalgebra k E) {ι : Type*} (x : ι → O) (halg : Algebra.IsAlgebraic K E) (hF : F.FG)
    (hK : ∀ z ∈ K, z ∈ fractionFieldIn O) :
    logarithmicFields K F O (fun i => (x i : E)) = RationalCharts.logFoliationOn K F O x :=
  le_antisymm (logarithmicFields_le_tTO K F O x) (tTO_le_logarithmicFields hB3 K F O x halg hF hK)

theorem bracket_smul_left (c : E) (θ η : Derivation k E E) :
    ⁅c • θ, η⁆ = c • ⁅θ, η⁆ - (η c) • θ := by
  ext a
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.sub_apply,
    Derivation.leibniz]
  ring

theorem bracket_smul_right (c : E) (θ η : Derivation k E E) :
    ⁅θ, c • η⁆ = c • ⁅θ, η⁆ + (θ c) • η := by
  ext a
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.add_apply,
    Derivation.leibniz]
  ring

theorem extendedFoliation_bracket_mem (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (hinv : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) :
    ∀ θ ∈ RationalCharts.extendedFoliation K F, ∀ η ∈ RationalCharts.extendedFoliation K F, ⁅θ, η⁆ ∈ RationalCharts.extendedFoliation K F := by
  have base : ∀ θ ∈ extendedFoliation K F, ∀ η ∈ extendedFoliation K F, ⁅θ, η⁆ ∈ RationalCharts.extendedFoliation K F := by
    rintro θ ⟨D, hD, hθ⟩ η ⟨D', hD', hη⟩
    apply Submodule.subset_span
    refine ⟨⁅D, D'⁆, hinv D hD D' hD', fun a => ?_⟩
    rw [Derivation.commutator_apply, Derivation.commutator_apply, hη, hθ, hθ, hη]
    simp
  have step1 : ∀ θ ∈ extendedFoliation K F, ∀ η ∈ RationalCharts.extendedFoliation K F, ⁅θ, η⁆ ∈ RationalCharts.extendedFoliation K F := by
    intro θ hθ η hη
    induction hη using Submodule.span_induction with
    | mem η h => exact base θ hθ η h
    | zero => simp
    | add η η' _ _ h1 h2 => rw [lie_add]; exact Submodule.add_mem _ h1 h2
    | smul c η hη' h =>
      rw [bracket_smul_right]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hη')
  intro θ hθ η hη
  induction hθ using Submodule.span_induction with
  | mem θ h => exact step1 θ h η hη
  | zero => simp
  | add θ θ' _ _ h1 h2 => rw [add_lie]; exact Submodule.add_mem _ h1 h2
  | smul c θ hθ' h =>
    rw [bracket_smul_left]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hθ')

theorem tTO_bracket_mem (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (hinv : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F) (O : Subalgebra k E) {ι : Type*} (x : ι → O) :
    ∀ X ∈ RationalCharts.logFoliationOn K F O x, ∀ Y ∈ RationalCharts.logFoliationOn K F O x, ⁅X, Y⁆ ∈ RationalCharts.logFoliationOn K F O x := by
  intro X hX Y hY
  obtain ⟨hlX, θ, hθ, hθX⟩ := Submodule.mem_inf.1 hX
  obtain ⟨hlY, η, hη, hηY⟩ := Submodule.mem_inf.1 hY
  refine Submodule.mem_inf.2 ⟨fun i => ?_, ⟨⁅θ, η⁆, extendedFoliation_bracket_mem K F hinv θ hθ η hη, fun s => ?_⟩⟩
  · obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hlX i)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hlY i)
    rw [Derivation.commutator_apply, ← ha, ← hb, Derivation.leibniz, Derivation.leibniz, ← ha, ← hb]
    rw [Ideal.mem_span_singleton']
    refine ⟨X b + b * a - Y a - a * b, ?_⟩
    simp only [smul_eq_mul]; ring
  · rw [Derivation.commutator_apply, Derivation.commutator_apply, hθX, hηY]
    have h1 : θ ((Y s : O) : E) = ((X (Y s) : O) : E) := hθX (Y s)
    have h2 : η ((X s : O) : E) = ((Y (X s) : O) : E) := hηY (X s)
    rw [h1, h2]; simp

end TT

section GG
variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem restated_isFreeStronglyGood_of_isFreeStronglyGood (hB3 : FractionSpanOfStable.{u}) (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (O : Subalgebra k E) {ι : Type*} (x : ι → O) (halg : Algebra.IsAlgebraic K E) (hF : F.FG)
    (hK : ∀ z ∈ K, z ∈ fractionFieldIn O) :
    RationalCharts.IsFreeStronglyGoodAt K F O x → IsFreeStronglyGood K F O (fun i => (x i : E)) := by
  rintro ⟨hl, hfree, -, hsg⟩
  refine ⟨hl, ?_⟩
  rw [tTO_eq_logarithmicFields hB3 K F O x halg hF hK]
  exact ⟨hfree, isStronglyGood_of_restated_isStronglyGood _ hsg⟩

theorem isFreeStronglyGood_of_restated_isFreeStronglyGood (hB3 : FractionSpanOfStable.{u}) (hB4 : FreeRankBound.{u}) (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (hinv : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F)
    (O : Subalgebra k E) {ι : Type} (x : ι → O) (halg : Algebra.IsAlgebraic K E) (hF : F.FG)
    (hK : ∀ z ∈ K, z ∈ fractionFieldIn O) (hnoeth : IsNoetherianRing O) :
    IsFreeStronglyGood K F O (fun i => (x i : E)) → RationalCharts.IsFreeStronglyGoodAt K F O x := by
  rintro ⟨hl, hfree, hsg⟩
  rw [tTO_eq_logarithmicFields hB3 K F O x halg hF hK] at hfree hsg
  have hfin := hB4 k E K F O x halg hF hfree
  exact ⟨hl, hfree, hfin, restated_isStronglyGood_of_isStronglyGood _ (Module.Finite.iff_fg.1 hfin) (tTO_bracket_mem K F hinv O x) hsg⟩

end GG

end Foliation.Statement.Restated
