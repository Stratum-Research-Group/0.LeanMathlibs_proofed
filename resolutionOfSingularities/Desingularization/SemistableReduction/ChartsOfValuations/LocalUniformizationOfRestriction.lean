import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.CenterLocalizationBasics
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.MonomialLocalization

theorem localUniformizationOfRestrict_of_abhyankarInequality {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hA : AbhyankarInequality k Ω w) (hS : ExistsSeparatingResidueBasis k Ω w) (hR : TrdegEqOfRegularParameters k Ω w) (hM : ChartExistsOfParameters k Ω w)
    (hT : ExistsToricRefinement k Ω w) : LocalUniformizationOfRestrict k Ω w := by
  classical
  intro K hK hE A hAff Ψ hΨ
  have hAK : A ≤ K.toSubalgebra := hAff.le_toSubalgebra
  set A' : Subalgebra k K := A.comap K.val with hA'
  have hmapA : A'.map K.val = A := map_comap_val_of_le hAK
  have hfg : A'.FG := Subalgebra.fg_of_fg_map A' K.val val_injective (by rw [hmapA]; exact hAff.1)
  have hfr : IsFractionRing A' K := isFractionRing_of_forall_eq_div fun f => by
    obtain ⟨g, hg, h, hh, hf⟩ := (hAff.2.2 f).1 f.2
    by_cases h0 : h = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, Subtype.ext (by simp [hf, h0])⟩
    · exact ⟨⟨g, hAK hg⟩, hg, ⟨h, hAK hh⟩, hh, fun h' => h0 (congrArg Subtype.val h'),
        Subtype.ext (by simp [hf])⟩
  have hle : ∀ f ∈ A', Desingularization.restrict w K f ≤ 1 := fun f hf => hAff.2.1 _ hf
  let Ψ' : Finset K := Ψ.subtype (· ∈ K)
  have h0 : (0 : K) ∉ Ψ' := by
    intro h; rw [Finset.mem_subtype] at h; exact (hΨ _ h).2 rfl
  obtain ⟨R', x, ⟨⟨c, y, hReg⟩, hxI, W₀, hW₀⟩, hAR, ⟨sD, b, hsA, hbA, hbM, hBle, hRB⟩, hΨR⟩ :=
    hE A' hfg hfr hle Ψ' h0
  set B' : Subalgebra k K := A' ⊔ Algebra.adjoin k ((fun a => a / b) '' (sD : Set K)) with hB'
  set B : Subalgebra k Ω := B'.map K.val with hB
  have hBfg : B.FG := by
    refine Subalgebra.FG.map _ (hfg.sup ⟨sD.image (fun a => a / b), ?_⟩)
    rw [Finset.coe_image]
  have hBle1 : ∀ f ∈ B, w f ≤ 1 := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
    exact hBle g hg
  have hAB : A ≤ B := by rw [← hmapA]; exact Subalgebra.map_mono le_sup_left
  have hAffB : IsAffineModel w K B := by
    refine ⟨hBfg, hBle1, fun f => ⟨fun hf => ?_, ?_⟩⟩
    · obtain ⟨g, hg, h, hh, e⟩ := (hAff.2.2 f).1 hf
      exact ⟨g, hAB hg, h, hAB hh, e⟩
    · rintro ⟨g, hg, h, hh, rfl⟩
      exact K.div_mem (map_val_le_toSubalgebra _ hg) (map_val_le_toSubalgebra _ hh)
  have hctr : localizationAtCenterSubalgebra w B = R'.map K.val := by
    ext f
    constructor
    · intro hf
      have hfK : f ∈ K := localizationAtCenterSubalgebra_le_intermediateField (map_val_le_toSubalgebra _) hf
      have := (exists_div_iff_mem_localizationAtCenterSubalgebra B' ⟨f, hfK⟩).2 hf
      exact coe_mem_map_val_iff.2 ((hRB ⟨f, hfK⟩).2 this)
    · intro hf
      obtain ⟨f', hf', rfl⟩ := Subalgebra.mem_map.1 hf
      exact (exists_div_iff_mem_localizationAtCenterSubalgebra B' f').1 ((hRB f').1 hf')
  obtain ⟨hRLR, -, -, hRle, hRmax, hspan, hdim⟩ := hReg
  let z : Fin (Desingularization.rationalRank (Desingularization.restrict w K) + c) → Ω := fun i => ((Fin.append x y i : R') : K)
  let x' : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → Ω := fun i => ((x i : R') : K)
  let y' : Fin c → Ω := fun j => ((y j : R') : K)
  obtain ⟨s, W, hWm, hWI, hWsep, hWmax⟩ := hS B hBfg hBle1
  have hz : ∀ i, z i ∈ localizationAtCenterSubalgebra w B ∧ w (z i) < 1 := by
    intro i
    rw [hctr]
    refine ⟨coe_mem_map_val_iff.2 (Fin.append x y i).2, (hRmax _).1 ?_⟩
    rw [← hspan]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hInIdz : ∀ f ∈ localizationAtCenterSubalgebra w B, w f < 1 → MemIdealSpan (localizationAtCenterSubalgebra w B) z f := by
    rw [hctr]
    intro f hf hf1
    obtain ⟨f', hf', rfl⟩ := Subalgebra.mem_map.1 hf
    have hmem : (⟨f', hf'⟩ : R') ∈ Ideal.span (Set.range (Fin.append x y)) := by
      rw [hspan]; exact (hRmax _).2 hf1
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
    refine ⟨fun i => ((a i : R') : K), fun i => coe_mem_map_val_iff.2 (a i).2, ?_⟩
    have := congrArg (fun g : R' => ((g : K) : Ω)) ha
    simp only [smul_eq_mul] at this
    change ((f' : K) : Ω) = _
    rw [← this]
    simp [z]
  have hdimB : ringKrullDim (localizationAtCenterSubalgebra w B) = (Fintype.card (Fin (Desingularization.rationalRank (Desingularization.restrict w K) + c)) : WithBot ℕ∞) := by
    rw [hctr, ← ringKrullDim_eq_of_ringEquiv
      (Subalgebra.equivMapOfInjective R' K.val val_injective).toRingEquiv, hdim, Fintype.card_fin]
  obtain ⟨-, hcard⟩ := hR K B hAffB (Fin (Desingularization.rationalRank (Desingularization.restrict w K) + c)) z s W hz hWm hWI hInIdz hWsep hdimB
  have hsle : s ≤ Desingularization.residueTrdeg k (Desingularization.restrict w K) :=
    le_resTrdeg_of_resIndep hw hA hK (fun i => localizationAtCenterSubalgebra_le_intermediateField (map_val_le_toSubalgebra _) (hWm i)) hWI
  have hsge : Desingularization.residueTrdeg k (Desingularization.restrict w K) ≤ s :=
    hWmax _ (fun i => ((W₀ i : R') : K)) (fun i => by rw [hctr]; exact coe_mem_map_val_iff.2 (W₀ i).2)
      ((resIndep_restr _).1 hW₀)
  rw [Fintype.card_fin] at hcard
  have hx' : ∀ i, x' i ∈ localizationAtCenterSubalgebra w B ∧ w (x' i) < 1 := fun i => by
    simpa [z, x'] using hz (Fin.castAdd c i)
  have hy' : ∀ j, y' j ∈ localizationAtCenterSubalgebra w B ∧ w (y' j) < 1 := fun j => by
    simpa [z, y'] using hz (Fin.natAdd _ j)
  have hInId : ∀ f ∈ localizationAtCenterSubalgebra w B, w f < 1 → MemIdealSpan (localizationAtCenterSubalgebra w B) (Sum.elim x' y') f := by
    intro f hf hf1
    obtain ⟨a, ha, rfl⟩ := hInIdz f hf hf1
    refine memIdealSpan_sum_elim_iff.2 ⟨fun i => a (Fin.castAdd c i), fun j => a (Fin.natAdd _ j),
      fun i => ha _, fun j => ha _, ?_⟩
    rw [Fin.sum_univ_add]
    simp [z, x', y']
  obtain ⟨C0, hC0R, hC0xy⟩ := hM K B _ c s x' y' W hAffB hx' hy' hWm hInId
    ((valIndep_restr _).1 hxI) hWI rfl (le_antisymm hsle hsge) hcard
  have hmono : ∀ ψ : K, Desingularization.IsUnitTimesMonomial R' x ψ → C0.IsMonomial (ψ : Ω) := by
    intro ψ h
    obtain ⟨e, he, he1, a, hψ⟩ := exists_unit_mul_prod_of_isMonomial hRle h
    refine hC0xy.isMonomial_iff.2 ⟨e, by rw [hC0R, hctr]; exact he, he1, a, hψ⟩
  have hDen0 : C0.HasMonomialDenominatorsOver A := by
    refine MonomialChart.hasMonomialDenominatorsOver_of_localRing_eq (C := C0) hC0R (by rw [hC0R]; exact hAB.trans (le_localizationAtCenterSubalgebra B)) ?_
    obtain ⟨D, hAD, hD⟩ := MonomialChart.exists_subalgebra_hasMonomialDenominator_iff C0 A
    have hBD : B ≤ D := by
      refine Subalgebra.map_le.2 (sup_le (fun f hf => hAD hf) (Algebra.adjoin_le ?_))
      rintro _ ⟨a, ha, rfl⟩
      change ((a / b : K) : Ω) ∈ D
      rw [hD, IntermediateField.coe_div]
      exact MonomialChart.HasMonomialDenominator.div (MonomialChart.HasMonomialDenominator.of_mem (C := C0) (hsA a ha))
        (MonomialChart.HasMonomialDenominator.of_mem (C := C0) hbA) (hmono b hbM)
    exact fun g hg => (hD g).1 (hBD hg)
  have hΨm : ∀ ψ ∈ Ψ, C0.IsMonomial ψ := by
    intro ψ hψ
    exact hmono ⟨ψ, (hΨ ψ hψ).1⟩ (hΨR _ (Finset.mem_subtype.2 hψ)).1
  obtain ⟨C', hLE, hSees, -⟩ := hT K C0 Ψ hΨm
  exact ⟨C', hDen0.of_isDominatedBy hLE, hSees⟩

end Desingularization.SemistableReduction.Charts
