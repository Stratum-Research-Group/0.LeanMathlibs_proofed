import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.EssentiallyFiniteTypeCenter
open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.FrobeniusFiniteness Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.AffineModelMonomials

theorem hasLocalMonomialization_of_monomialChartUniformization {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hDG : ChartGroundedOfDenOverOrLE k Ω w)
    (κ : Subfield Ω) (K : IntermediateField k Ω) (L : IntermediateField κ Ω) (hLK : (L : Set Ω) = K) (hE : Desingularization.MonomialChartUniformization κ (Desingularization.restrict w L)) : HasLocalMonomialization κ w K := by
  classical
  intro A hAff Ψ hΨ
  have hm : ∀ f, f ∈ L ↔ f ∈ K := fun f => Set.ext_iff.1 hLK f
  have hAK : toGroundSubalgebra A hAff.ground_subset ≤ L.toSubalgebra := fun f hf => (hm f).2 (hAff.le_toSubalgebra hf)
  have := essFiniteType_of_isAffineModel hk hLK hAff
  set A' : Subalgebra κ L := (toGroundSubalgebra A hAff.ground_subset).comap L.val with hA'
  have hmapA : A'.map L.val = toGroundSubalgebra A hAff.ground_subset := map_comap_val_of_le hAK
  have hfg : A'.FG := Subalgebra.fg_of_fg_map A' L.val val_injective (by rw [hmapA]; exact toGroundSubalgebra_fg hk hAff)
  have hfr : IsFractionRing A' L := isFractionRing_of_forall_eq_div fun f => by
    obtain ⟨g, hg, h, hh, hf⟩ := (hAff.2.2 f).1 ((hm _).1 f.2)
    by_cases h0 : h = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, Subtype.ext (by simp [hf, h0])⟩
    · exact ⟨⟨g, hAK hg⟩, hg, ⟨h, hAK hh⟩, hh, fun h' => h0 (congrArg Subtype.val h'),
        Subtype.ext (by simp [hf])⟩
  have hle : ∀ f ∈ A', Desingularization.restrict w L f ≤ 1 := fun f hf => hAff.2.1 _ hf
  let Ψ' : Finset L := Ψ.subtype (· ∈ L)
  have h0 : (0 : L) ∉ Ψ' := by
    intro h; rw [Finset.mem_subtype] at h; exact (hΨ _ h).2 rfl
  obtain ⟨R', x, ⟨⟨c, y, hReg⟩, hxI, W₀, hW₀⟩, hAR, ⟨sD, b, hsA, hbA, hbM, hBle, hRB⟩, hΨR⟩ :=
    hE A' hfg hfr hle Ψ' h0
  set B' : Subalgebra κ L := A' ⊔ Algebra.adjoin κ ((fun a => a / b) '' (sD : Set L)) with hB'
  set B : Subalgebra κ Ω := B'.map L.val with hB
  have hBfg : B.FG := by
    refine Subalgebra.FG.map _ (hfg.sup ⟨sD.image (fun a => a / b), ?_⟩)
    rw [Finset.coe_image]
  have hBle1 : ∀ f ∈ B, w f ≤ 1 := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
    exact hBle g hg
  have hAB : toGroundSubalgebra A hAff.ground_subset ≤ B := by rw [← hmapA]; exact Subalgebra.map_mono le_sup_left
  have hAffB : IsAffineModel κ w K (ofGroundSubalgebra hk B) := by
    refine isAffineModel_ofGroundSubalgebra hk hAff hBfg hBle1 fun f => ⟨fun hf => ?_, ?_⟩
    · obtain ⟨g, hg, h, hh, e⟩ := (hAff.2.2 f).1 hf
      exact ⟨g, hAB hg, h, hAB hh, e⟩
    · rintro ⟨g, hg, h, hh, rfl⟩
      exact (hm _).1 (L.div_mem (map_val_le_toSubalgebra _ hg) (map_val_le_toSubalgebra _ hh))
  have hctr : centerSubalgebra w B = R'.map L.val := by
    ext f
    constructor
    · intro hf
      have hfK : f ∈ L := centerSubalgebra_le_toSubalgebra (map_val_le_toSubalgebra _) hf
      have := (exists_div_iff_mem_centerSubalgebra B' ⟨f, hfK⟩).2 hf
      exact coe_mem_map_val_iff.2 ((hRB ⟨f, hfK⟩).2 this)
    · intro hf
      obtain ⟨f', hf', rfl⟩ := Subalgebra.mem_map.1 hf
      exact (exists_div_iff_mem_centerSubalgebra B' f').1 ((hRB f').1 hf')
  obtain ⟨hRLR, -, -, hRle, hRmax, hspan, hdim⟩ := hReg
  let z : Fin (Desingularization.rationalRank (Desingularization.restrict w L) + c) → Ω := fun i => ((Fin.append x y i : R') : L)
  let x' : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → Ω := fun i => ((x i : R') : L)
  let y' : Fin c → Ω := fun j => ((y j : R') : L)
  have hz : ∀ i, z i ∈ centerSubalgebra w B ∧ w (z i) < 1 := by
    intro i
    rw [hctr]
    refine ⟨coe_mem_map_val_iff.2 (Fin.append x y i).2, (hRmax _).1 ?_⟩
    rw [← hspan]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hInIdz : ∀ f ∈ centerSubalgebra w B, w f < 1 → MemIdealSpan (centerSubalgebra w B) z f := by
    rw [hctr]
    intro f hf hf1
    obtain ⟨f', hf', rfl⟩ := Subalgebra.mem_map.1 hf
    have hmem : (⟨f', hf'⟩ : R') ∈ Ideal.span (Set.range (Fin.append x y)) := by
      rw [hspan]; exact (hRmax _).2 hf1
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
    refine ⟨fun i => ((a i : R') : L), fun i => coe_mem_map_val_iff.2 (a i).2, ?_⟩
    have := congrArg (fun g : R' => ((g : L) : Ω)) ha
    simp only [smul_eq_mul] at this
    change ((f' : L) : Ω) = _
    rw [← this]
    simp [z]
  have hdimB : ringKrullDim (centerSubalgebra w B) = (Desingularization.rationalRank (Desingularization.restrict w L) + c : ℕ) := by
    rw [hctr, ← ringKrullDim_eq_of_ringEquiv (Subalgebra.equivMapOfInjective R' L.val val_injective).toRingEquiv, hdim]
  have hint : ResidueIntegral w K (centerSubalgebra w (ofGroundSubalgebra hk B)) := by
    intro f hf h1
    obtain ⟨G, hG, hc, hv⟩ := ResidueIndependence.exists_monic_of_algebraicIndependentResidues (w := Desingularization.restrict w L) (restrict_algebraMap_eq_one_of_isAffineModel hAff) (R := R') (fun f hf => hRle ⟨f, hf⟩)
      (fun f hf h1 => by
        have : ((f : L) : Ω)⁻¹ ∈ centerSubalgebra w B := inv_mem_centerSubalgebra (by rw [hctr]; exact coe_mem_map_val_iff.2 hf) h1
        rw [hctr] at this
        exact coe_mem_map_val_iff.1 this) (fun l => (W₀ l).2) hW₀ (f := ⟨f, (hm f).2 hf⟩) h1
    refine ⟨G.map L.val.toRingHom, hG.map _, fun i => ?_, ?_⟩
    · rw [coeff_map]
      show _ ∈ centerSubalgebra w B
      rw [hctr]; exact coe_mem_map_val_iff.2 (hc i)
    · have e : (G.map L.val.toRingHom).eval f = ((G.eval ⟨f, (hm f).2 hf⟩ : L) : Ω) := by
        rw [eval_map]; exact (hom_eval₂ G (RingHom.id L) L.val.toRingHom ⟨f, (hm f).2 hf⟩).symm
      rw [e]; exact hv
  have hx' : ∀ i, x' i ∈ centerSubalgebra w B ∧ w (x' i) < 1 := fun i => by
    simpa [z, x'] using hz (Fin.castAdd c i)
  have hy' : ∀ j, y' j ∈ centerSubalgebra w B ∧ w (y' j) < 1 := fun j => by
    simpa [z, y'] using hz (Fin.natAdd _ j)
  have hInId : ∀ f ∈ centerSubalgebra w B, w f < 1 → MemIdealSpan (centerSubalgebra w B) (Sum.elim x' y') f := by
    intro f hf hf1
    obtain ⟨a, ha, rfl⟩ := hInIdz f hf hf1
    refine memIdealSpan_sum_elim.2 ⟨fun i => a (Fin.castAdd c i), fun j => a (Fin.natAdd _ j),
      fun i => ha _, fun j => ha _, ?_⟩
    rw [Fin.sum_univ_add]
    simp [z, x', y']
  obtain ⟨C0, -, hC0R, hC0xy⟩ := existsChartOfAffine_of_charP p hk κ K (ofGroundSubalgebra hk B) _ c x' y' hAffB hx' hy' hInId
    ((multiplicativelyIndependentValues_restrict_iff _).1 hxI) (rationalRank_restrict_eq_of_coe_eq hLK) hint hdimB
  have hmemR : ∀ f, f ∈ C0.R ↔ f ∈ R'.map L.val := fun f => by rw [hC0R, ← hctr]; rfl
  have hmono : ∀ ψ : L, Desingularization.IsUnitTimesMonomial R' x ψ → C0.IsMonomial (ψ : Ω) := by
    intro ψ h
    obtain ⟨e, he, he1, a, hψ⟩ := exists_eq_mul_prod_zpow_of_isUnitTimesMonomial hRle h
    refine hC0xy.isMonomial_iff.2 ⟨e, (hmemR e).2 he, he1, a, hψ⟩
  have hDen0 : C0.HasMonomialDenominators A := by
    refine ValuationChart.hasMonomialDenominators_of_eq_centerSubalgebra (C := C0) hC0R (by rw [hC0R]; exact fun f hf => le_centerSubalgebra (ofGroundSubalgebra hk B) (hAB hf)) ?_
    obtain ⟨D, hAD, hD⟩ := ValuationChart.exists_subalgebra_hasMonomialDenIn C0 A
    have hBD : B ≤ toGroundSubalgebra D (fun c hc => hAD (hAff.ground_subset c hc)) := by
      refine Subalgebra.map_le.2 (sup_le (fun f hf => hAD hf) (Algebra.adjoin_le ?_))
      rintro _ ⟨a, ha, rfl⟩
      change ((a / b : L) : Ω) ∈ D
      rw [hD, IntermediateField.coe_div]
      exact ValuationChart.HasMonomialDenIn.div (ValuationChart.HasMonomialDenIn.of_mem (C := C0) (hsA a ha)) (ValuationChart.HasMonomialDenIn.of_mem (C := C0) hbA) (hmono b hbM)
    exact fun g hg => (hD g).1 (hBD hg)
  have hΨm : ∀ ψ ∈ Ψ, C0.IsMonomial ψ := by
    intro ψ hψ
    exact hmono ⟨ψ, (hm _).2 (hΨ ψ hψ).1⟩ (hΨR _ (Finset.mem_subtype.2 hψ)).1
  obtain ⟨C', hLE, hSees, -⟩ := existsToricRefinement_of_charP p hk K C0 Ψ hΨm
  exact ⟨C', (hDG κ K C').1 A hAff (hDen0.of_isDominatedBy hLE), hDen0.of_isDominatedBy hLE, hSees⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
