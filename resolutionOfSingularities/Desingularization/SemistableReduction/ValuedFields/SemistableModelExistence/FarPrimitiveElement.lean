import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.TaylorExpansionConditions
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.FarRoot
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.FarPrimitiveElements.FarElement
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.FarPrimitiveElements.LinearCombination
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization
namespace FarPrimitiveElement

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_primitiveElement {E : Type u} [Field E] [Algebra k E] [Algebra E Ω] [IsScalarTower k E Ω]
    [IsAlgClosed Ω] [IsAlgClosed k] (u v : Ω) (ρ : ℝ≥0)
    (hu : IsSeparable E u) (hv : IsSeparable E v)
    (hyp : ∀ u' v' : Ω, (∀ P : MvPolynomial (Fin 2) E, MvPolynomial.aeval ![u, v] P = 0 →
        MvPolynomial.aeval ![u', v'] P = 0) → w (u' - u) < ρ → w (v' - v) < ρ → u' = u ∧ v' = v) :
    ∃ (lam : k), w (algebraMap k Ω lam) ≤ 1 ∧ ∃ (m : E[X]), aeval (u + algebraMap k Ω lam * v) m = 0 ∧
      aeval (u + algebraMap k Ω lam * v) (derivative m) ≠ 0 ∧
      (∀ b : Ω, aeval b m = 0 → b ≠ u + algebraMap k Ω lam * v →
        ρ ≤ w (b - (u + algebraMap k Ω lam * v))) ∧
      u ∈ adjoin E {u + algebraMap k Ω lam * v} ∧ v ∈ adjoin E {u + algebraMap k Ω lam * v} :=
  Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.FarPrimitiveElement.exists_far_of_exists_avoid u v ρ hu hv hyp

theorem mem_sup (F : IntermediateField k Ω) (c x : Ω) (h : x ∈ adjoin F {c}) :
    x ∈ F ⊔ k⟮c⟯ := by
  have hF : F ≤ F ⊔ k⟮c⟯ := le_sup_left
  have hle : adjoin F {c} ≤ extendScalars hF := by
    rw [adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact (le_sup_right : k⟮c⟯ ≤ F ⊔ k⟮c⟯) (mem_adjoin_simple_self k c)
  exact hle h

theorem eval_prod (F : IntermediateField k Ω) (a b : Ω) (P' : MvPolynomial (Fin 2) F) :
    MvPolynomial.eval ![a, b] (MvPolynomial.map (algebraMap F Ω) P') =
      MvPolynomial.aeval ![a, b] P' := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]

theorem exists_map (F : IntermediateField k Ω) (P : MvPolynomial (Fin 2) Ω)
    (hP : ∀ d, P.coeff d ∈ F) :
    ∃ P' : MvPolynomial (Fin 2) F, MvPolynomial.map (algebraMap F Ω) P' = P := by
  have h : P ∈ Set.range (MvPolynomial.map (σ := Fin 2) (algebraMap F Ω)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨_, hP d⟩, rfl⟩
  exact h

end FarPrimitiveElement

open Desingularization.SemistableReduction.RegularModels.ChartExpansion.FarPrimitiveElement in
theorem exists_primitive_element_far_from_conjugates {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} [IsAlgClosed Ω] (_hw : ValuedFieldExtensions.trivialValuation k Ω w) :
    HasFarPrimitiveElement k Ω w := by
  intro F u v ρ hgr hu hv _hu1 _hv1 _hρ hyp
  have : IsAlgClosed k := hgr.1
  have hyp' : ∀ u' v' : Ω, (∀ P : MvPolynomial (Fin 2) F, MvPolynomial.aeval ![u, v] P = 0 →
      MvPolynomial.aeval ![u', v'] P = 0) → w (u' - u) < ρ → w (v' - v) < ρ →
      u' = u ∧ v' = v := by
    intro u' v' hrel h1 h2
    refine hyp u' v' (fun P hP hz => ?_) h1 h2
    obtain ⟨P', rfl⟩ := exists_map F P hP
    rw [Desingularization.SemistableReduction.RegularModels.ChartExpansion.FarPrimitiveElement.eval_prod] at hz ⊢
    exact hrel P' hz
  obtain ⟨lam, hl1, m, h0, h1, h2, h3, h4⟩ := exists_primitiveElement (k := k) (E := F) u v ρ hu hv hyp'
  have hlO : lam ∈ valuationRing k w := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.FarPrimitiveElement.mem_Ioc lam hl1
  have hq := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.FarPrimitiveElement.aeval_linear (w := w) ⟨lam, hlO⟩ u v
  have hev : ∀ (g : F[X]) (b : Ω), (g.map (algebraMap F Ω)).eval b = aeval b g :=
    fun g b => eval_map_algebraMap g b
  refine ⟨MvPolynomial.X 0 + MvPolynomial.C ⟨lam, hlO⟩ * MvPolynomial.X 1, m.map (algebraMap F Ω), ?_⟩
  rw [hq]
  refine ⟨fun i => ?_, ?_, mem_sup F _ _ h3, mem_sup F _ _ h4⟩
  · rw [coeff_map]
    exact (m.coeff i).2
  · refine exists_far_root_of_roots w _ _ ρ (by rw [hev]; exact h0) (by rw [derivative_map, hev]; exact h1) ?_
    intro b hb hne
    refine h2 b ?_ hne
    rw [← hev]
    exact isRoot_of_mem_roots hb

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
