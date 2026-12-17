import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgebraicTransitivity
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgebraicClosureIdempotent
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

theorem exists_root_approximation {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : trivialValuation k Ω w) (hDerT : DerivationTranscendental k Ω w)
    (hSepCrit : SeparabilityCriterion k Ω) : LocalUniformization.LocalUniformizationOfClosure k Ω w := by
  intro Cf T T' hC hT' hlt
  set ρ := LocalUniformization.dist w T Cf with hρ
  set F : IntermediateField k Ω := Cf ⊔ k⟮T⟯ with hF
  set L : IntermediateField k Ω := Cf ⊔ k⟮T'⟯ with hL
  set E := HenselizationClosure.henselizationField w F with hE
  have hρpos : 0 < ρ := lt_of_le_of_lt zero_le hlt
  have hCL : Cf ≤ L := le_sup_left
  have hT'L : T' ∈ L := (le_sup_right : k⟮T'⟯ ≤ L) (mem_adjoin_simple_self k T')
  have hGenMemField : T ∈ F := (le_sup_right : k⟮T⟯ ≤ F) (mem_adjoin_simple_self k T)
  have hT'C : T' ∉ Cf := fun h => by
    have h1 := HenselizationClosure.dist_le w T Cf h
    rw [w.map_sub_swap] at h1
    exact absurd (h1.trans_lt hlt) (lt_irrefl _)
  obtain ⟨θ, hθ1, hθ2⟩ := exists_between ((div_lt_one hρpos).2 hlt)
  have hθρ : w (T' - T) < θ * ρ := (div_lt_iff₀ hρpos).1 hθ1
  have hθpos : 0 < θ := lt_of_le_of_lt zero_le hθ1
  have hθc : ∀ c ∈ Cf, w (T - T') ≤ θ * w (T - c) := fun c hc => by
    rw [w.map_sub_swap]
    exact hθρ.le.trans (by gcongr; exact HenselizationClosure.dist_le w T Cf hc)
  have happrox : ∀ h ∈ F, ∃ a ∈ L, w (h - a) ≤ θ * w h := by
    refine AlgebraicClosureApproximation.mem_of_isClosed Cf T (fun x => ∃ a ∈ L, w (x - a) ≤ θ * w x)
      (fun c hc => ⟨c, hCL hc, by simp⟩) ?_ ?_ ?_
    · rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
      exact ⟨a * b, L.mul_mem ha hb, AlgebraicClosureApproximation.approx_mul hθ2.le hx hy⟩
    · intro c hc
      refine ⟨T' - c, L.sub_mem hT'L (hCL hc), ?_⟩
      rw [show T - c - (T' - c) = T - T' by ring]
      exact hθc c hc
    · intro c hc
      refine ⟨(T' - c)⁻¹, L.inv_mem (L.sub_mem hT'L (hCL hc)), ?_⟩
      refine AlgebraicClosureApproximation.approx_inv hθ2 ?_
      rw [show T - c - (T' - c) = T - T' by ring]
      exact hθc c hc
  have hFE : ∀ x ∈ F, x ∈ E := fun x hx => HenselizationClosure.self_subset_henselization w F hx
  have hCE : Cf ≤ E := fun x hx => hFE x ((le_sup_left : Cf ≤ F) hx)
  have hT'E : T' ∈ E := hT'
  have hLE : L ≤ E := sup_le hCE (adjoin_simple_le_iff.2 hT'E)
  have hstep : ∀ g ∈ E, ∃ a ∈ L, w (g - a) ≤ θ * w g := by
    intro g hg
    rcases eq_or_ne g 0 with rfl | hg0
    · exact ⟨0, L.zero_mem, by simp⟩
    have hwg : 0 < w g := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hg0)
    obtain ⟨h, hh, hgh⟩ := ((HenselizationClosure.mem_henselization w F).1 hg).2 (θ * w g) (mul_pos hθpos hwg)
    have hwh : w h = w g := w.map_eq_of_sub_lt (by
      rw [w.map_sub_swap]; exact hgh.trans (mul_lt_of_lt_one_left hwg hθ2))
    obtain ⟨a, ha, hha⟩ := happrox h hh
    refine ⟨a, ha, ?_⟩
    rw [show g - a = (g - h) + (h - a) by ring]
    exact (w.map_add _ _).trans (max_le hgh.le (hwh ▸ hha))
  have hclos := AlgebraicClosureApproximation.algebraicClosure_algebraicClosure_eq L E hLE hθ2 hstep
  have hTE : T ∈ E := hFE T hGenMemField
  obtain ⟨D, hD0, hD1, -, hDb⟩ := hDerT Cf E T hC (HenselizationClosure.coe_henselizationField w F) hρpos
  have hDs : D ⟨T', hT'E⟩ ≠ 0 := by
    intro h0
    have hsub : D (⟨T', hT'E⟩ - ⟨T, hTE⟩) = -1 := by
      rw [map_sub, h0, hD1 ⟨T, hTE⟩ rfl]; ring
    have hb := hDb (⟨T', hT'E⟩ - ⟨T, hTE⟩)
    have hco : ((⟨T', hT'E⟩ - ⟨T, hTE⟩ : E) : Ω) = T' - T := rfl
    rw [hsub, hco, Valuation.map_neg, map_one, one_mul] at hb
    exact absurd (hb.trans_lt hlt) (lt_irrefl _)
  have hint : IsIntegral L T := AlgebraicClosureApproximation.isIntegral_exchange Cf hT'C hT'.1.isIntegral
  have hsep : IsSeparable L T := hSepCrit Cf E D ⟨T', hT'E⟩ ⟨T, hTE⟩ hC hCE hD0 hDs hint
  have hTL : T ∈ henselization w L := ⟨hsep, hclos T hTE⟩
  have h1 : henselization w F ⊆ henselization w L := by
    refine HenselizationClosure.henselization_subset w L (fun x hx => ?_)
    have hFL : F ≤ HenselizationClosure.henselizationField w L :=
      sup_le (fun y hy => HenselizationClosure.self_subset_henselization w L (hCL hy))
        (adjoin_simple_le_iff.2 hTL)
    exact hFL hx
  have h2 : henselization w L ⊆ henselization w F := HenselizationClosure.henselization_subset w F (fun x hx => hLE hx)
  exact Set.Subset.antisymm h2 h1

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
