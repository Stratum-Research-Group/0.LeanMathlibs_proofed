import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.GroundFieldChangePropositions
open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange IntermediateField

universe u

namespace ResidueTranscendenceDegree

section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F] [CharP F p]

variable (p F) in
abbrev frobeniusFieldRange : Subfield F := (frobenius F p).fieldRange

theorem linearIndependent_pMonomial {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → F} (ht : IsPIndependent p t) :
    LinearIndependent (frobeniusFieldRange p F) (pMonomial p t) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg I
  have hc : ∀ J, ∃ a : F, frobenius F p a = (g J : F) := fun J => RingHom.mem_fieldRange.1 (g J).2
  choose a ha using hc
  have h0 : ∑ J, pMonomial p t J * a J ^ p = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, ← ha J, frobenius_def, mul_comm]
  have := ht a h0 I
  apply Subtype.ext
  rw [← ha I, this, map_zero]; rfl

theorem top_le_span_pMonomial {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → F} (ht : IsPBasis p t) :
    ⊤ ≤ Submodule.span (frobeniusFieldRange p F) (Set.range (pMonomial p t)) := by
  rintro f -
  obtain ⟨a, ha, -⟩ := ht f
  rw [ha]
  refine Submodule.sum_mem _ fun I _ => ?_
  have : pMonomial p t I * a I ^ p =
      (⟨a I ^ p, RingHom.mem_fieldRange.2 ⟨a I, by rw [frobenius_def]⟩⟩ : frobeniusFieldRange p F) • pMonomial p t I := by
    rw [Subfield.smul_def, smul_eq_mul, mul_comm]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)

theorem isPIndependent_of_isPBasis {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → F} (ht : IsPBasis p t) :
    IsPIndependent p t := by
  intro a ha I
  obtain ⟨b, -, hb⟩ := ht 0
  have h1 := hb a ha.symm
  have h2 := hb 0 (by simp [zero_pow hp.out.ne_zero])
  exact congrFun (h1.trans h2.symm) I

theorem isPBasis_of_span_pMonomial_eq_top {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → F} (ht : IsPIndependent p t)
    (hs : Submodule.span (frobeniusFieldRange p F) (Set.range (pMonomial p t)) = ⊤) : IsPBasis p t := by
  intro f
  have hf : f ∈ Submodule.span (frobeniusFieldRange p F) (Set.range (pMonomial p t)) := hs ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.1 hf
  have hc' : ∀ J, ∃ a : F, frobenius F p a = (c J : F) := fun J => RingHom.mem_fieldRange.1 (c J).2
  choose a ha using hc'
  have hfa : f = ∑ I, pMonomial p t I * a I ^ p := by
    rw [← hc]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, ← ha J, frobenius_def, mul_comm]
  refine ⟨a, hfa, fun b hb => ?_⟩
  have hz : ∑ I, pMonomial p t I * (b I - a I) ^ p = 0 := by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [← hb, ← hfa, sub_self]
  funext I
  exact sub_eq_zero.1 (ht _ hz I)

theorem card_le_and_isPBasis_of_isPIndependent {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {τ : Fin n → F} (hτ : IsPBasis p τ)
    {T : ι → F} (hT : IsPIndependent p T) : Fintype.card ι ≤ n ∧ (Fintype.card ι = n → IsPBasis p T) := by
  let hb := Module.Basis.mk (linearIndependent_pMonomial (isPIndependent_of_isPBasis hτ)) (top_le_span_pMonomial hτ)
  have : FiniteDimensional (frobeniusFieldRange p F) F := Module.Finite.of_basis hb
  have hfr : Module.finrank (frobeniusFieldRange p F) F = p ^ n := by
    rw [Module.finrank_eq_card_basis hb]; simp
  have hli := linearIndependent_pMonomial hT
  have hcard := hli.fintype_card_le_finrank
  rw [hfr] at hcard
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  refine ⟨(pow_le_pow_iff_right₀ hp.out.one_lt).1 hcard, fun hk => isPBasis_of_span_pMonomial_eq_top hT ?_⟩
  exact hli.span_eq_top_of_card_eq_finrank' (by rw [hfr]; simp [hk])

end

section

theorem trdeg_adjoin_insert_le_of_isIntegral {Ω : Type u} [Field Ω] (κ' : Subfield Ω) {m : ℕ} (t₀ : Fin m → Ω) (y : Ω)
    (hy : IsIntegral (adjoin κ' (Set.range t₀)) y) :
    Algebra.trdeg κ' (adjoin κ' (insert y (Set.range t₀))) ≤ m := by
  set K0 := adjoin κ' (Set.range t₀) with hK0
  have h1 : (adjoin K0 {y}).restrictScalars κ' = adjoin κ' (insert y (Set.range t₀)) := by
    rw [adjoin_adjoin_left, Set.union_singleton]
  have h2 : Algebra.trdeg κ' (adjoin κ' (insert y (Set.range t₀))) = Algebra.trdeg κ' (adjoin K0 {y}) := by
    rw [← h1]; rfl
  have : FaithfulSMul κ' K0 := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap κ' K0).injective
  have : FaithfulSMul K0 (adjoin K0 {y}) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap K0 (adjoin K0 {y})).injective
  have h3 : Algebra.trdeg κ' K0 + Algebra.trdeg K0 (adjoin K0 {y}) = Algebra.trdeg κ' (adjoin K0 {y}) :=
    trdeg_add_eq κ' K0
  have h4 : Algebra.trdeg K0 (adjoin K0 {y}) = 0 := by
    have := isAlgebraic_adjoin_simple hy
    exact trdeg_eq_zero_iff.2 inferInstance
  let t' : Fin m → K0 := fun i => ⟨t₀ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hE : adjoin κ' (Set.range t') = ⊤ := by
    apply IntermediateField.map_injective K0.val
    rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, ← Set.range_comp]
    exact hK0.symm
  have : Algebra.IsAlgebraic (adjoin κ' (Set.range t')) K0 := ⟨fun x => by
    have hx : x ∈ adjoin κ' (Set.range t') := hE ▸ trivial
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : adjoin κ' (Set.range t'))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin κ' (Set.range t')) K0 := isAlgebraic_adjoin_iff_top.1 inferInstance
  have h5 : Algebra.trdeg κ' K0 ≤ m := by
    refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk κ' (Set.range t')).trans ?_
    have := Cardinal.mk_range_le_lift (f := t')
    simpa [Cardinal.lift_uzero] using this
  rw [h2, ← h3, h4, add_zero]
  exact h5

end

end ResidueTranscendenceDegree

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.ResidueTranscendenceDegree

variable (p : ℕ) [Fact p.Prime]

theorem isPBasisOfPIndepCardEq : IsPBasisOfPIndepCardEq.{u} p := by
  intro hFg _ Ω _ _ κ' e m t₀ y he hy ι _ _ T hT hcard
  have hfg : (adjoin κ' (insert y (Set.range t₀))).FG :=
    IntermediateField.fg_adjoin_of_finite ((Set.finite_range t₀).insert y)
  have hess : Algebra.EssFiniteType κ' (adjoin κ' (insert y (Set.range t₀))) :=
    IntermediateField.essFiniteType_iff.2 hfg
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 κ' (adjoin κ' (insert y (Set.range t₀))))
  obtain ⟨τ, hτ⟩ := hFg κ' (adjoin κ' (insert y (Set.range t₀))) e d he hd
  obtain ⟨hle, heq⟩ := card_le_and_isPBasis_of_isPIndependent hτ hT
  have hdm : d ≤ m := by
    have := trdeg_adjoin_insert_le_of_isIntegral κ' t₀ y hy
    rw [hd] at this; exact_mod_cast this
  refine ⟨heq (by omega), by rw [hd]; congr 1; omega, hess⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange
