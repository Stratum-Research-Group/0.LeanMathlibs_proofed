import Desingularization.LogResolution.ValuationCharts.BoundaryParams
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalUniformizationCharts.ProductChart

theorem exists_mem_subringClosure_comap_of_mem_adjoin {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    (L : IntermediateField k Ω) (κg : Subfield Ω) (hκ : ∀ c ∈ κg, c ∈ L) (S : Finset Ω) (hS : ∀ z ∈ S, z ∈ L) (s : Finset L)
    (hs : ∀ y : L, (y : Ω) ∈ S → y ∈ s) :
    ∀ g ∈ Algebra.adjoin k ((κg : Set Ω) ∪ S), ∃ g' ∈ Subring.closure ((κg.comap (L.val : L →+* Ω) : Set L) ∪ ↑s),
      (g' : Ω) = g := by
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨⟨x, hκ x hx⟩, Subring.subset_closure (Or.inl hx), rfl⟩
    · exact ⟨⟨x, hS x hx⟩, Subring.subset_closure (Or.inr (hs ⟨x, hS x hx⟩ hx)), rfl⟩
  | algebraMap c =>
    exact ⟨algebraMap k L c, Subring.subset_closure (Or.inl ((bot_le : (⊥ : Subfield Ω) ≤ κg) (hk c))), rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨x' + y', add_mem hx' hy', rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨x' * y', mul_mem hx' hy', rfl⟩

theorem finite_frobenius_comap_of_finite {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (L : IntermediateField k Ω) [CharP L p] (κg : Subfield Ω) (hκ : ∀ c ∈ κg, c ∈ L) (hF : (frobenius κg p).Finite) :
    (frobenius (κg.comap (L.val : L →+* Ω)) p).Finite := by
  let e : κg.comap (L.val : L →+* Ω) ≃+* κg :=
    { toFun := fun x => ⟨((x : L) : Ω), x.2⟩
      invFun := fun x => ⟨⟨x, hκ x x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have h : frobenius (κg.comap (L.val : L →+* Ω)) p =
      e.symm.toRingHom.comp ((frobenius κg p).comp e.toRingHom) := by
    ext x
    simp [frobenius_def]
  rw [h]
  exact (RingHom.Finite.of_surjective _ e.symm.surjective).comp
    (hF.comp (RingHom.Finite.of_surjective _ e.surjective))

theorem exists_atlasOfCharts : Desingularization.LogResolution.PushedBall.ExistsAtlasOfCharts.{u} := by
  intro k Ω _ _ κg _ _ _ w K N a hV hE hT hG
  classical
  obtain ⟨p, hp, hc, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  have hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1 := LocalUniformizationCharts.valuation_algebraMap_eq_one p hk
  have hN : ChartIsIntegrallyClosed k Ω w := LocalUniformizationCharts.chartIntegrallyClosed_of_charP p hk
  have ha : ∀ i, w (a i) = 1 := hG.1
  haveI hcL : CharP (adjoinRange K a) p := (RingHom.charP_iff_charP (adjoinRange K a).val.toRingHom p).2 hc
  have hq : ringExpChar (adjoinRange K a) = p :=
    haveI : ExpChar (adjoinRange K a) p := ExpChar.prime hp.out
    ringExpChar.eq _ p
  have hGT : LocalUniformizationCharts.GaussExtensions.IsGaussTuple w K a := ⟨fun i h => by
      have := ha i
      rw [h] at this
      simp at this, fun P d => by
    have h1 := hG.2 P d
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h1
    simp only [ha, one_pow, Finset.prod_const_one, mul_one, MvPolynomial.aeval_def]
    exact h1⟩
  have hTL : LocalUniformizationCharts.IsThick w (adjoinRange K a) := (LocalUniformizationCharts.isThick_iff_isThick_adjoin_of_isGaussTuple p hk hV hGT).1 hT
  have hP : ∀ C : ValuationChart w K, ∃ C' : ValuationChart w (adjoinRange K a), C'.R = productChartSubalgebra C a := fun C => by
    obtain ⟨C', h, -⟩ := LocalUniformizationCharts.existsChartAdjoinGaussUnits (w := w) p hk K C N a ha (fun P d => by simpa using hG.2 P d)
    exact ⟨C', h⟩
  choose PC hPC using hP
  obtain ⟨A₀, hA₀⟩ := hV
  obtain ⟨C₀, hC₀, -⟩ := hE A₀ hA₀ ∅ (by simp)
  have hκL : ∀ c ∈ κg, c ∈ adjoinRange K a := fun c hc =>
    mem_adjoinRange_of_mem_productChartSubalgebra C₀ _ (centerRing_le_productChartSubalgebra C₀ ((exists_finset_generators_productChartSubalgebra (a := a) C₀ hC₀).1 c hc))
  have hTR : ∀ C : ValuationChart w K, ∃ t : Fin (Fintype.card (PC C₀).CoordinateIndex) → adjoinRange K a,
      Desingularization.LogResolution.ThickLocalUniformization.IsThickPBasisRing p (Desingularization.restrict w (adjoinRange K a)) (productChartSubring C a) t := fun C => by
    have h1 : (PC C).r + (PC C).c + (PC C).s = Fintype.card (PC C₀).CoordinateIndex := by
      obtain rfl := LocalUniformizationCharts.LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
      rw [← LocalUniformizationCharts.LogJacobian.card_coordinateIndex_eq (PC C) (PC C₀)]
      simp [ValuationChart.CoordinateIndex, add_assoc]
    have h2 := LocalUniformizationCharts.isThickPBasisRing_comap_chartRing p hk (PC C) hTL
    rw [hPC C] at h2
    rw [← h1]
    exact ⟨_, h2⟩
  choose tt htt using hTR
  let 𝒜 : ChartAtlas k (adjoinRange K a) (Desingularization.restrict w (adjoinRange K a)) :=
    { ι := {C : ValuationChart w K // C.IsCenterOfFiniteType κg}
      R := fun C => productChartSubring C.1 a
      X := fun C => boundaryParams C.1 a
      le := fun C C' => C.1.IsDominatedBy C'.1
      gr := κg.comap ((adjoinRange K a).val : adjoinRange K a →+* Ω)
      gr_mem := fun C c hc => centerRing_le_productChartSubalgebra C.1 ((exists_finset_generators_productChartSubalgebra (a := a) C.1 C.2).1 _ hc)
      gr_ffin := by
        rw [hq]
        exact ⟨inferInstance, finite_frobenius_comap_of_finite p _ κg hκL (LocalUniformizationCharts.frobenius_finite_of_isAffineModel hA₀)⟩
      gr_fgr := Desingularization.LogResolution.PushedBall.IsPresentedFunction.isFFiniteSubfield_of_expChar_frobenius_finite p (by
        rw [hq]
        exact ⟨inferInstance, finite_frobenius_comap_of_finite p _ κg hκL (LocalUniformizationCharts.frobenius_finite_of_isAffineModel hA₀)⟩)
      noetherian := fun C => (htt C.1).noeth
      D := Fintype.card (PC C₀).CoordinateIndex
      t := fun C => tt C.1
      t_mem := fun C => (htt C.1).mem
      pb := fun C => by
        rw [hq]
        exact ⟨fun b hb I => congrFun (((htt C.1).pb 0).unique (y₁ := b) (y₂ := fun _ => 0) hb.symm
          (by simp [zero_pow hp.out.ne_zero])) I, (htt C.1).span⟩
      thick := by
        rw [hq]
        exact (htt C₀).thick
      gensG := fun C => by
        obtain ⟨-, S, hS, hgen⟩ := exists_finset_generators_productChartSubalgebra (a := a) C.1 C.2
        have hmap := exists_mem_subringClosure_comap_of_mem_adjoin hk (adjoinRange K a) κg hκL S (fun z hz => mem_adjoinRange_of_mem_productChartSubalgebra C.1 _ (hS hz))
          (S.subtype (· ∈ adjoinRange K a)) (fun y hy => Finset.mem_subtype.2 hy)
        refine ⟨S.subtype (· ∈ adjoinRange K a), fun y hy => hS (Finset.mem_subtype.1 hy), fun f hf => ?_⟩
        obtain ⟨g, hg, h, hh, h1, hfgh⟩ := hgen _ hf
        obtain ⟨g', hg', rfl⟩ := hmap g hg
        obtain ⟨h', hh', rfl⟩ := hmap h hh
        refine ⟨g', hg', h', hh', h1, Subtype.ext ?_⟩
        rw [IntermediateField.coe_div]
        exact hfgh
      le_refl := fun C => ValuationChart.IsDominatedBy.refl C.1
      le_trans := fun _ _ _ h h' => h.trans h'
      k_mem := fun C c => (productChartSubalgebra C.1 a).algebraMap_mem c
      R_le := fun C f hf => (Valuation.mem_integer_iff _ _).2 (valuation_le_one_of_mem_productChartSubalgebra hw ha C.1 _ hf)
      inv_mem := fun C f hf h1 => by
        change ((f⁻¹ : adjoinRange K a) : Ω) ∈ productChartSubalgebra C.1 a
        rw [IntermediateField.coe_inv]
        exact inv_mem_centerSubalgebra hf h1
      normal := fun C => by
        haveI := isIntegrallyClosed_sup_adjoin_of_isGaussTuple C.1 (hN K C.1) hG
        haveI : IsIntegrallyClosed (productChartSubalgebra C.1 a) := isIntegrallyClosed_centerSubalgebra _
        exact IsIntegrallyClosed.of_equiv (show productChartSubalgebra C.1 a ≃+* productChartSubring C.1 a from
          { toFun := fun x => ⟨⟨x, mem_adjoinRange_of_mem_productChartSubalgebra C.1 _ x.2⟩, x.2⟩
            invFun := fun x => ⟨((x : adjoinRange K a) : Ω), x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl })
      X_mem := fun C x hx => by
        obtain ⟨l, hl⟩ := (mem_boundaryParams_iff C.1 x).1 hx
        refine ⟨?_, fun h0 => C.1.monomialCoords_ne_zero l ?_⟩
        · change (x : Ω) ∈ productChartSubalgebra C.1 a
          rw [← hl]
          exact centerRing_le_productChartSubalgebra C.1 (C.1.x_mem l).1
        · rw [hl, h0]
          rfl
      le_R := fun C C' h f hf => productChartSubalgebra_mono h.centerRing_le hf
      le_X := fun C C' h x hx => by
        obtain ⟨l, hl⟩ := (mem_boundaryParams_iff C.1 x).1 hx
        obtain ⟨e, he, he1, m, hm⟩ := (C'.1.isMonomial_iff).1 (h.2 l)
        exact exists_unit_mul_prod_boundaryParams_zpow C'.1 x e (centerRing_le_productChartSubalgebra C'.1 he) he1 m (by rw [← hl, hm])
      den := fun C C' h f hf => by
        obtain ⟨b, hb, hfb, u, hu, hu1, m, hbm⟩ := exists_monomial_denominator_of_isDominatedBy (a := a) h _ hf
        obtain ⟨u', hu', hu'1, c, hc⟩ := exists_unit_mul_prod_boundaryParams_zpow C'.1 ⟨b, mem_adjoinRange_of_mem_productChartSubalgebra C.1 _ hb⟩ u hu hu1 m hbm
        exact ⟨⟨b, mem_adjoinRange_of_mem_productChartSubalgebra C.1 _ hb⟩, hb, hfb, u', hu', hu'1, c, hc⟩
      elu := fun C Ψ h0 => by
        obtain ⟨C', hG', hle, hC'⟩ := exists_isDominatedBy_isMonomial_productChartSubalgebra hw hG hE C.1 C.2 (Ψ.image Subtype.val) (by
          intro ψ hψ
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hψ
          refine ⟨y.2, fun h => h0 ?_⟩
          rwa [show y = 0 from Subtype.ext h] at hy)
        refine ⟨⟨C', hG'⟩, hle, fun ψ hψ => ?_⟩
        obtain ⟨h1, u, hu, hu1, m, hm⟩ := hC' _ (Finset.mem_image_of_mem _ hψ)
        exact ⟨h1, exists_unit_mul_prod_boundaryParams_zpow C' ψ u hu hu1 m hm⟩ }
  exact ⟨𝒜, Equiv.refl _, fun C f => Iff.rfl, fun C x => mem_boundaryParams_iff C.1 x, fun C C' => Iff.rfl,
    fun c => Iff.rfl⟩

end Desingularization.LogResolution.LocalUniformizationCharts
