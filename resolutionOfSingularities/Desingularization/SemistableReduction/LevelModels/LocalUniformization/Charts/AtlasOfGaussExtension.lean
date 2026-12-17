import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.BoundaryParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings

theorem atlasOfGaussExtension_of_chartRingsNormal (hN : ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [PerfectField k] [IsAlgClosed Ω]
    (w : Valuation Ω ℝ≥0), (Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((w).comap (algebraMap k Ω))) → ChartRingsNormal k Ω w) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.AtlasOfGaussExtension.{u} := by
  intro k Ω _ _ _ _ _ w K N a hV hE hG
  classical
  have hgd : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) := hV.2.1
  have hw : HenselianValuations.IsAdmissibleBase k Ω w := Or.inr hgd
  have ha : ∀ i, w (a i) = 1 := hG.1
  let 𝒜 : ValuationAtlas k (supAdjoinRange K a) (restrictValuation w (supAdjoinRange K a)) :=
    { ι := ValuationChart w K
      R := fun C => chartSubringAdjoin C a
      X := fun C => boundaryParameters C a
      le := fun C C' => C.IsRefinedBy C'
      le_refl := fun C => ValuationChart.IsRefinedBy.refl C
      le_trans := fun _ _ _ h h' => h.trans h'
      k_mem := fun C c hc => (chartRingAdjoin C a).algebraMap_mem (⟨c, hc⟩ : groundValuationRing k w)
      R_le := fun C f hf => (Valuation.mem_integer_iff _ _).2 (valuation_le_one_of_mem_chartRingAdjoin hw ha C _ hf)
      inv_mem := fun C f hf h1 => by
        change ((f⁻¹ : supAdjoinRange K a) : Ω) ∈ chartRingAdjoin C a
        rw [IntermediateField.coe_inv]
        exact inv_mem_centerSubalgebra hf h1
      normal := fun C => by
        haveI := isIntegrallyClosed_sup_adjoin_of_isGaussTuple C (hN k Ω w hgd K C) hG
        haveI : IsIntegrallyClosed (chartRingAdjoin C a) := centerSubalgebra_isIntegrallyClosed _
        exact IsIntegrallyClosed.of_equiv (show chartRingAdjoin C a ≃+* chartSubringAdjoin C a from
          { toFun := fun x => ⟨⟨x, mem_supAdjoinRange_of_mem_chartRingAdjoin C _ x.2⟩, x.2⟩
            invFun := fun x => ⟨((x : supAdjoinRange K a) : Ω), x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl })
      X_mem := fun C x hx => by
        obtain ⟨l, hl⟩ := (mem_boundaryParameters_iff C x).1 hx
        refine ⟨?_, fun h0 => C.boundaryCoord_ne_zero l ?_⟩
        · change (x : Ω) ∈ chartRingAdjoin C a
          rw [← hl]; exact ring_le_chartRingAdjoin C (C.x_mem l).1
        · rw [hl, h0]; rfl
      gens := fun C => by
        obtain ⟨S, hS, hgen⟩ := exists_finset_eq_div_of_mem_chartRingAdjoin (a := a) C
        let s : Finset (supAdjoinRange K a) := S.subtype (· ∈ supAdjoinRange K a)
        have himg : (supAdjoinRange K a).val '' (s : Set (supAdjoinRange K a)) = (S : Set Ω) := by
          ext z
          simp only [s, Set.mem_image, Finset.mem_coe, Finset.mem_subtype]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hz; exact ⟨⟨z, mem_supAdjoinRange_of_mem_chartRingAdjoin C _ (hS hz)⟩, hz, rfl⟩
        have hmap : ∀ g ∈ Algebra.adjoin (groundValuationRing k w) (S : Set Ω),
            ∃ g' ∈ Algebra.adjoin ((restrictValuation w (supAdjoinRange K a)).comap (algebraMap k (supAdjoinRange K a))).integer (s : Set (supAdjoinRange K a)),
            (g' : Ω) = g := by
          intro g hg
          induction hg using Algebra.adjoin_induction with
          | mem x hx =>
            exact ⟨⟨x, mem_supAdjoinRange_of_mem_chartRingAdjoin C _ (hS hx)⟩, Algebra.subset_adjoin (Finset.mem_subtype.2 hx), rfl⟩
          | algebraMap r =>
            exact ⟨algebraMap ((restrictValuation w (supAdjoinRange K a)).comap (algebraMap k (supAdjoinRange K a))).integer (supAdjoinRange K a) ⟨r.1, r.2⟩,
              Subalgebra.algebraMap_mem _ _, rfl⟩
          | add x y _ _ hx hy =>
            obtain ⟨x', hx', rfl⟩ := hx
            obtain ⟨y', hy', rfl⟩ := hy
            exact ⟨x' + y', add_mem hx' hy', rfl⟩
          | mul x y _ _ hx hy =>
            obtain ⟨x', hx', rfl⟩ := hx
            obtain ⟨y', hy', rfl⟩ := hy
            exact ⟨x' * y', mul_mem hx' hy', rfl⟩
        refine ⟨s, fun y hy => ?_, fun f hf => ?_⟩
        · exact hS (Finset.mem_subtype.1 hy)
        · obtain ⟨g, hg, h, hh, h1, hfgh⟩ := hgen _ hf
          obtain ⟨g', hg', rfl⟩ := hmap g hg
          obtain ⟨h', hh', rfl⟩ := hmap h hh
          refine ⟨g', hg', h', hh', h1, Subtype.ext ?_⟩
          rw [IntermediateField.coe_div]; exact hfgh
      le_R := fun C C' h f hf => chartRingAdjoin_mono h.ring_le hf
      le_X := fun C C' h x hx => by
        obtain ⟨l, hl⟩ := (mem_boundaryParameters_iff C x).1 hx
        obtain ⟨γ, hγ, e, he, he1, m, hm⟩ := (C'.isMonomial_iff).1 (h.2 l)
        exact ⟨γ, hγ, exists_eq_mul_prod_boundaryParameters_zpow C' x γ e (ring_le_chartRingAdjoin C' he) he1 m (by rw [← hl, hm])⟩
      den := fun C C' h f hf => by
        obtain ⟨b, hb, hfb, γ, hγ, u, hu, hu1, m, hbm⟩ := exists_mul_mem_chartRingAdjoin_of_isRefinedBy (a := a) h _ hf
        obtain ⟨u', hu', hu'1, c, hc⟩ := exists_eq_mul_prod_boundaryParameters_zpow C' ⟨b, mem_supAdjoinRange_of_mem_chartRingAdjoin C _ hb⟩ γ u hu hu1 m hbm
        exact ⟨⟨b, mem_supAdjoinRange_of_mem_chartRingAdjoin C _ hb⟩, hb, hfb, γ, hγ, u', hu', hu'1, c, hc⟩
      elu := fun C Ψ h0 => by
        obtain ⟨C', hle, hC'⟩ := exists_isRefinedBy_monomial_form_chartRingAdjoin hw hG hE C (Ψ.image Subtype.val) (by
          intro ψ hψ
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hψ
          refine ⟨y.2, fun h => h0 ?_⟩
          rwa [show y = 0 from Subtype.ext h] at hy)
        refine ⟨C', hle, fun ψ hψ => ?_⟩
        obtain ⟨h1, h2, γ, hγ, u, hu, hu1, m, hm⟩ := hC' _ (Finset.mem_image_of_mem _ hψ)
        refine ⟨h1, fun hlt => ?_, γ, hγ, exists_eq_mul_prod_boundaryParameters_zpow C' ψ γ u hu hu1 m hm⟩
        obtain ⟨ϖ, hϖ, g, hg, hψg⟩ := h2 hlt
        exact ⟨ϖ, hϖ, ⟨g, mem_supAdjoinRange_of_mem_chartRingAdjoin C' _ hg⟩, hg, Subtype.ext hψg⟩ }
  refine ⟨𝒜, Equiv.refl _, fun C f => Iff.rfl, fun C x => mem_boundaryParameters_iff C x, fun C C' => Iff.rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
