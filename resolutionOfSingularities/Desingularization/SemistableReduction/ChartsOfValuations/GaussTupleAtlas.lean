import Desingularization.SemistableReduction.ChartsOfValuations.GaussTupleAtlasBoundaryParameters
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.Charts.AdjoinChartSubalgebras

theorem existsAtlasAdjoinGaussTuple_of_chartsIntegrallyClosed (hN : ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [PerfectField k] [IsAlgClosed Ω]
    (w : Valuation Ω ℝ≥0), (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) → ChartsIntegrallyClosed k Ω w) :
    Desingularization.SemistableReduction.FormalFlows.ExistsAtlasAdjoinGaussTuple.{u} := by
  intro k Ω _ _ _ _ _ w K N a hV hE hG
  classical
  have hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1 := fun c hc => hV.2.1 c hc
  have ha : ∀ i, w (a i) = 1 := hG.1
  let 𝒜 : Atlas k (supAdjoinRange K a) (Desingularization.restrict w (supAdjoinRange K a)) :=
    { ι := MonomialChart w K
      R := fun C => adjoinChartSubring C a
      X := fun C => boundaryParameters C a
      le := fun C C' => C.IsDominatedBy C'
      le_refl := fun C => MonomialChart.IsDominatedBy.refl C
      le_trans := fun _ _ _ h h' => h.trans h'
      k_mem := fun C c => (adjoinChartSubalgebra C a).algebraMap_mem c
      R_le := fun C f hf => (Valuation.mem_integer_iff _ _).2 (valuation_le_one_of_mem_adjoinChartSubalgebra hw ha C _ hf)
      inv_mem := fun C f hf h1 => by
        change ((f⁻¹ : supAdjoinRange K a) : Ω) ∈ adjoinChartSubalgebra C a
        rw [IntermediateField.coe_inv]
        exact inv_mem_localizationAtCenterSubalgebra hf h1
      normal := fun C => by
        haveI := isIntegrallyClosed_localRing_sup_adjoin_range C (hN k Ω w hw K C) hG
        haveI : IsIntegrallyClosed (adjoinChartSubalgebra C a) := isIntegrallyClosed_localizationAtCenterSubalgebra _
        exact IsIntegrallyClosed.of_equiv (show adjoinChartSubalgebra C a ≃+* adjoinChartSubring C a from
          { toFun := fun x => ⟨⟨x, mem_supAdjoinRange_of_mem_adjoinChartSubalgebra C _ x.2⟩, x.2⟩
            invFun := fun x => ⟨((x : supAdjoinRange K a) : Ω), x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl })
      X_mem := fun C x hx => by
        obtain ⟨l, hl⟩ := (mem_boundaryParameters_iff C x).1 hx
        refine ⟨?_, fun h0 => C.monomialCoordinates_ne_zero l ?_⟩
        · change (x : Ω) ∈ adjoinChartSubalgebra C a
          rw [← hl]; exact localRing_le_adjoinChartSubalgebra C (C.x_mem l).1
        · rw [hl, h0]; rfl
      gens := fun C => by
        obtain ⟨S, hS, hgen⟩ := exists_finset_eq_div_of_mem_adjoinChartSubalgebra (a := a) C
        let s : Finset (supAdjoinRange K a) := S.subtype (· ∈ supAdjoinRange K a)
        have himg : (supAdjoinRange K a).val '' (s : Set (supAdjoinRange K a)) = (S : Set Ω) := by
          ext z
          simp only [s, Set.mem_image, Finset.mem_coe, Finset.mem_subtype]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hz; exact ⟨⟨z, mem_supAdjoinRange_of_mem_adjoinChartSubalgebra C _ (hS hz)⟩, hz, rfl⟩
        have hmap : ∀ g ∈ Algebra.adjoin k (S : Set Ω), ∃ g' ∈ Algebra.adjoin k (s : Set (supAdjoinRange K a)),
            (g' : Ω) = g := by
          intro g hg
          rw [← himg, ← AlgHom.map_adjoin] at hg
          obtain ⟨g', hg', rfl⟩ := Subalgebra.mem_map.1 hg
          exact ⟨g', hg', rfl⟩
        refine ⟨s, fun y hy => ?_, fun f hf => ?_⟩
        · exact hS (Finset.mem_subtype.1 hy)
        · obtain ⟨g, hg, h, hh, h1, hfgh⟩ := hgen _ hf
          obtain ⟨g', hg', rfl⟩ := hmap g hg
          obtain ⟨h', hh', rfl⟩ := hmap h hh
          refine ⟨g', hg', h', hh', h1, Subtype.ext ?_⟩
          rw [IntermediateField.coe_div]; exact hfgh
      le_R := fun C C' h f hf => adjoinChartSubalgebra_mono h.localRing_le hf
      le_X := fun C C' h x hx => by
        obtain ⟨l, hl⟩ := (mem_boundaryParameters_iff C x).1 hx
        obtain ⟨e, he, he1, m, hm⟩ := (C'.isMonomial_iff).1 (h.2 l)
        exact exists_eq_unit_mul_prod_boundaryParameters_zpow C' x e (localRing_le_adjoinChartSubalgebra C' he) he1 m (by rw [← hl, hm])
      den := fun C C' h f hf => by
        obtain ⟨b, hb, hfb, u, hu, hu1, m, hbm⟩ := exists_mul_mem_adjoinChartSubalgebra_of_isDominatedBy (a := a) h _ hf
        obtain ⟨u', hu', hu'1, c, hc⟩ := exists_eq_unit_mul_prod_boundaryParameters_zpow C' ⟨b, mem_supAdjoinRange_of_mem_adjoinChartSubalgebra C _ hb⟩ u hu hu1 m hbm
        exact ⟨⟨b, mem_supAdjoinRange_of_mem_adjoinChartSubalgebra C _ hb⟩, hb, hfb, u', hu', hu'1, c, hc⟩
      elu := fun C Ψ h0 => by
        obtain ⟨C', hle, hC'⟩ := exists_isDominatedBy_eq_unit_mul_laurentMonomial hw hG hE C (Ψ.image Subtype.val) (by
          intro ψ hψ
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hψ
          refine ⟨y.2, fun h => h0 ?_⟩
          rwa [show y = 0 from Subtype.ext h] at hy)
        refine ⟨C', hle, fun ψ hψ => ?_⟩
        obtain ⟨h1, u, hu, hu1, m, hm⟩ := hC' _ (Finset.mem_image_of_mem _ hψ)
        exact ⟨h1, exists_eq_unit_mul_prod_boundaryParameters_zpow C' ψ u hu hu1 m hm⟩ }
  refine ⟨𝒜, Equiv.refl _, fun C f => Iff.rfl, fun C x => mem_boundaryParameters_iff C x, fun C C' => Iff.rfl⟩

end Desingularization.SemistableReduction.Charts
