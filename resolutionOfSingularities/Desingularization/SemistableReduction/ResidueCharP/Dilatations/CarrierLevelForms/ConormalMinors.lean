import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.IdealDefinedOverForm
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.FormSpace
open Desingularization.SemistableReduction.LevelSubrings
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}

theorem isUnitIn_residueImage {Q : Subalgebra vk.integer K} (hQξ : Q ≤ ξ) {f : ξ} (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn Q (f : K)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage ρ Q) (ρ f) := by
  have h5 : ρ f * ρ ⟨(f : K)⁻¹, hQξ hu.2.2⟩ = 1 := by
    rw [← map_mul]
    have : f * (⟨(f : K)⁻¹, hQξ hu.2.2⟩ : ξ) = 1 := Subtype.ext (mul_inv_cancel₀ hu.2.1)
    rw [this, map_one]
  exact ⟨⟨f, hu.1, rfl⟩, left_ne_zero_of_mul_eq_one h5, ⟨⟨(f : K)⁻¹, hQξ hu.2.2⟩, hu.2.2, eq_inv_of_mul_eq_one_right h5⟩⟩

theorem isUnitIn_of_isUnitIn_residueImage (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ) {Q : Subalgebra vk.integer K} (hQξ : Q ≤ ξ) (hQl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra Q) {f : ξ} (hf : (f : K) ∈ Q)
    (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.residueImage ρ Q) (ρ f)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn Q (f : K) := by
  obtain ⟨-, hne, h, hhQ, hh⟩ := hu
  have hhQ' : (h : K) ∈ Q := hhQ
  have hh' : ρ h = (ρ f)⁻¹ := hh
  have h1 : ρ (f * h - 1) = 0 := by rw [map_sub, map_mul, map_one, hh', mul_inv_cancel₀ hne, sub_self]
  have h2 : ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ ((f : K) * h - 1) := (hρ.2 _).1 h1
  have h3 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn Q ((f : K) * h) := by
    rcases hQl _ (Q.mul_mem hf hhQ') with h3 | h3
    · exact h3
    · exfalso; apply h2
      refine ⟨ξ.sub_mem (ξ.mul_mem f.2 h.2) ξ.one_mem, ?_, ?_⟩
      · intro h0; apply h3.2.1; rw [← neg_sub, h0, neg_zero]
      · have : ((f : K) * h - 1)⁻¹ = -(1 - (f : K) * h)⁻¹ := by rw [← neg_sub, inv_neg]
        rw [this]; exact ξ.neg_mem (hQξ h3.2.2)
  refine ⟨hf, left_ne_zero_of_mul h3.2.1, ?_⟩
  have : (f : K)⁻¹ = h * ((f : K) * h)⁻¹ := by
    rw [mul_inv, mul_comm (f : K)⁻¹, ← mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul h3.2.1), one_mul]
  rw [this]; exact Q.mul_mem hhQ' h3.2.2

theorem pullback_eq_span_of_dominates [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk) {W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K} (hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K)
    {T S₀ : Subalgebra vk.integer K} (hS₀ : S₀ ∈ W) (hloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra T) (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates T S₀) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback W J T = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span T (J S₀) := by
  show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span T _ = _
  congr 1
  ext x
  constructor
  · rintro ⟨S₁, h1, h2, h3⟩
    rw [hV.dom_eq hW h1 hS₀ hloc h2 hd] at h3
    exact h3
  · exact fun h => ⟨_, hS₀, hd, h⟩

theorem minorsIdeal_eq_mulInvSpan_conormalMinors {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K} {c : ℕ} (y : Fin c → K) {S₀ : Subalgebra vk.integer K'} {Q : Subalgebra vk.integer K}
    (hb : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LiesOver X ρ S₀ Q) (huniq : ∀ Q', Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LiesOver X ρ S₀ Q' → Q' = Q) :
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.minorsIdeal X ρ y S₀ = Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan S₀ (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.conormalMinors ρ y (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ Q)) := by
  show Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan S₀ _ = _
  congr 1
  ext δ
  constructor
  · rintro ⟨Q', hQ', h⟩
    rw [huniq Q' hQ'] at h; exact h
  · exact fun h => ⟨_, hb, h⟩
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem model_eq_formSpace {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) : s.𝒳 = L.formSpace X := by
  ext S
  constructor
  · intro h
    obtain ⟨R, hR, rfl⟩ := s.loc S h
    exact ⟨R, hR, rfl⟩
  · rintro ⟨R, hR, rfl⟩; exact s.sub R hR

theorem isUnitIn_uniformizerForm_of_not_isVertical {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : ¬ IsVertical g R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) L.uniformizerForm := by
  have hπ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π) := by
    by_contra h
    exact hv ⟨R.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer), h⟩
  obtain ⟨y, -, hy1, hy⟩ := L.unif g.π L.pim g.π_lt
  refine (isUnitIn_restrictSubalgebra_iff L R _).2 ?_
  have e : L.incl L.uniformizerForm = algebraMap g.Eb K L.ϖ := L.compat L.subfieldUniformizer
  rw [e]
  have hne : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
  refine ⟨R.algebraMap_mem (⟨L.ϖ, L.lt.le⟩ : g.vE.integer), hne, ?_⟩
  have : (algebraMap g.Eb K L.ϖ)⁻¹ = algebraMap g.Eb K y * (algebraMap g.Eb K g.π)⁻¹ := by
    rw [hy, map_mul, mul_inv, mul_comm (algebraMap g.Eb K L.ϖ)⁻¹, ← mul_assoc, mul_inv_cancel₀, one_mul]
    intro h0
    apply hπ.2.1
    rw [hy, map_mul, h0, mul_zero]
  rw [this]
  exact R.mul_mem (R.algebraMap_mem (⟨y, hy1⟩ : g.vE.integer)) hπ.2.2
end
end Desingularization.SemistableReduction.LevelIdeals.FormSpace
