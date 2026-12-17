import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EtaleChartDescent
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleOfRangeEq
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem etale_inclusion_of_etale_ranges {R F K : Type u} [CommRing R] [CommRing F] [Algebra R F] [CommRing K] (ι : F →+* K) (hι : Function.Injective ι)
    {P' Q' : Type u} [CommRing P'] [CommRing Q'] (h : P' →+* Q') (hh : h.Etale) (α : P' →+* K) (β : Q' →+* K)
    (hα : Function.Injective α) (hβ : Function.Injective β) (hc : β.comp h = α) (PA A2 : Subalgebra R F)
    (hPA : ∀ z : K, z ∈ Set.range α ↔ ∃ a ∈ PA, ι a = z) (hA : ∀ z : K, z ∈ Set.range β ↔ ∃ a ∈ A2, ι a = z) (hle : PA ≤ A2) :
    (Subalgebra.inclusion hle).toRingHom.Etale := by
  let γ₁ : PA →+* K := ι.comp PA.val.toRingHom
  let γ₂ : A2 →+* K := ι.comp A2.val.toRingHom
  have hγ₁ : Function.Injective γ₁ := hι.comp Subtype.val_injective
  have hγ₂ : Function.Injective γ₂ := hι.comp Subtype.val_injective
  obtain ⟨e₁, he₁⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_ringEquiv_of_range_eq α γ₁ hα hγ₁ fun z => by
    rw [hPA]
    exact ⟨fun ⟨a, ha, hz⟩ => ⟨⟨a, ha⟩, hz⟩, fun ⟨a, hz⟩ => ⟨a, a.2, hz⟩⟩
  obtain ⟨e₂, he₂⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_ringEquiv_of_range_eq β γ₂ hβ hγ₂ fun z => by
    rw [hA]
    exact ⟨fun ⟨a, ha, hz⟩ => ⟨⟨a, ha⟩, hz⟩, fun ⟨a, hz⟩ => ⟨a, a.2, hz⟩⟩
  have heq : (Subalgebra.inclusion hle).toRingHom = (e₂.toRingHom.comp h).comp e₁.symm.toRingHom := by
    ext a
    apply hι
    have h1 : γ₂ (e₂ (h (e₁.symm a))) = γ₁ a := by
      rw [he₂, ← RingHom.comp_apply, hc, ← he₁, RingEquiv.apply_symm_apply]
    exact h1.symm
  rw [heq]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e₁.symm.bijective)
    (RingHom.Etale.stableUnderComposition _ _ hh (RingHom.Etale.of_bijective e₂.bijective))

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_mul_uniformizer_pow_valuation_le_one (g : RankOneBase kk) (e : g.Eb) : ∃ n : ℕ, g.vE (e * g.π ^ n) ≤ 1 := by
  by_cases he : e = 0
  · exact ⟨0, by rw [he, zero_mul, map_zero]; exact zero_le_one⟩
  have hv : g.vE e ≠ 0 := (Valuation.ne_zero_iff g.vE).2 he
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 (inv_ne_zero hv)) g.π_lt
  refine ⟨n, ?_⟩
  rw [map_mul, map_pow]
  calc g.vE e * g.vE g.π ^ n ≤ g.vE e * (g.vE e)⁻¹ := mul_le_mul_right hn.le _
    _ = 1 := mul_inv_cancel₀ hv

theorem algebraMap_mem_subalgebra_of_inv_uniformizer_mem (D : Subalgebra g.vE.integer K) (h : (algebraMap g.Eb K g.π)⁻¹ ∈ D) (e : g.Eb) : algebraMap g.Eb K e ∈ D := by
  obtain ⟨n, hn⟩ := exists_mul_uniformizer_pow_valuation_le_one g e
  have h0 : algebraMap g.Eb K g.π ≠ 0 := by simpa using g.π_ne
  have : algebraMap g.Eb K e = algebraMap g.Eb K (e * g.π ^ n) * ((algebraMap g.Eb K g.π)⁻¹) ^ n := by
    rw [map_mul, map_pow, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n h0), mul_one]
  rw [this]
  exact mul_mem (D.algebraMap_mem (⟨_, hn⟩ : g.vE.integer)) (pow_mem h n)

variable (L : FunctionFieldForm g K) {c d : ℕ} (ys : Fin c → L.FormField) (Ws : Fin d → L.FormField)

theorem groundConstantForm_ne_zero : L.groundConstantForm ≠ 0 := by
  intro h
  have h1 : L.incl L.groundConstantForm = 0 := by rw [h, map_zero]
  rw [FunctionFieldFormOver.groundConstantForm, L.compat] at h1
  exact g.π_ne ((map_eq_zero (algebraMap g.Eb K)).1 h1)

theorem inclusion_groundConstantForm_inv : L.incl L.groundConstantForm⁻¹ = (algebraMap g.Eb K g.π)⁻¹ := by
  rw [map_inv₀, FunctionFieldFormOver.groundConstantForm, L.compat]
  rfl

theorem algebraMap_mem_levelAdjoinBaseField (e : L.E) : algebraMap L.E L.FormField e ∈ levelAdjoinBaseField L ys Ws :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨e, rfl⟩))

theorem groundConstantForm_inv_mem_levelAdjoinBaseField : L.groundConstantForm⁻¹ ∈ levelAdjoinBaseField L ys Ws := by
  rw [FunctionFieldFormOver.groundConstantForm, ← map_inv₀]
  exact algebraMap_mem_levelAdjoinBaseField L ys Ws _

theorem freeParameter_mem_levelAdjoinBaseField (i : Fin c) : ys i ∈ levelAdjoinBaseField L ys Ws := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem residueLift_mem_levelAdjoinBaseField (i : Fin d) : Ws i ∈ levelAdjoinBaseField L ys Ws := Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem inclusion_mem_adjoinBaseField {z : L.FormField} (hz : z ∈ levelAdjoinBaseField L ys Ws) : L.incl z ∈ adjoinBaseField g (L.incl ∘ ys) (L.incl ∘ Ws) := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨e, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · rw [L.compat]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  | algebraMap r =>
    have hr : algebraMap L.valuation.integer L.FormField r = algebraMap L.E L.FormField (r : L.E) := rfl
    rw [hr, L.compat]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, rfl⟩))
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

def inclLevelAdjoinBaseField : levelAdjoinBaseField L ys Ws →+* adjoinBaseField g (L.incl ∘ ys) (L.incl ∘ Ws) where
  toFun z := ⟨L.incl z, inclusion_mem_adjoinBaseField L ys Ws z.2⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem levelAdjoinBaseFieldMap_injective : Function.Injective (inclLevelAdjoinBaseField L ys Ws) := fun a b h =>
  Subtype.ext (L.incl.injective (congrArg Subtype.val h))

noncomputable def etaleChartGenerators (Ys : Finset L.FormField) : Finset L.FormField := by
  classical
  exact {L.groundConstantForm⁻¹} ∪ Finset.univ.image ys ∪ Finset.univ.image Ws ∪ Ys

theorem coe_levelChartGenerators (Ys : Finset L.FormField) :
    (etaleChartGenerators L ys Ws Ys : Set L.FormField) = {L.groundConstantForm⁻¹} ∪ Set.range ys ∪ Set.range Ws ∪ (Ys : Set L.FormField) := by
  classical
  simp only [etaleChartGenerators, Finset.coe_union, Finset.coe_singleton, Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem levelAdjoinBaseField_le_adjoin (Ys : Finset L.FormField) : levelAdjoinBaseField L ys Ws ≤ Algebra.adjoin L.valuation.integer (etaleChartGenerators L ys Ws Ys : Set L.FormField) := by
  rw [coe_levelChartGenerators]
  set A := Algebra.adjoin L.valuation.integer ({L.groundConstantForm⁻¹} ∪ Set.range ys ∪ Set.range Ws ∪ (Ys : Set L.FormField)) with hA
  have hπA : L.groundConstantForm⁻¹ ∈ A := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))
  refine Algebra.adjoin_le ?_
  rintro w ((⟨e, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · obtain ⟨n, hn⟩ := exists_mul_uniformizer_pow_valuation_le_one g (e : g.Eb)
    have ha : e * L.groundConstant ^ n ∈ L.valuation.integer := by
      show L.valuation (e * L.groundConstant ^ n) ≤ 1
      have h1 : L.valuation (e * L.groundConstant ^ n) = g.vE ((e : g.Eb) * g.π ^ n) := by
        rw [map_mul, map_pow, map_mul, map_pow]; rfl
      rw [h1]; exact hn
    have h2 : algebraMap L.E L.FormField e = algebraMap L.valuation.integer L.FormField ⟨_, ha⟩ * (L.groundConstantForm⁻¹) ^ n := by
      have h3 : algebraMap L.valuation.integer L.FormField ⟨_, ha⟩ = algebraMap L.E L.FormField e * L.groundConstantForm ^ n := by
        show algebraMap L.E L.FormField (e * L.groundConstant ^ n) = _
        rw [map_mul, map_pow]; rfl
      rw [h3, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n (groundConstantForm_ne_zero L)), mul_one]
    rw [h2]
    exact mul_mem (A.algebraMap_mem _) (pow_mem hπA n)
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem eq_adjoin_levelChartGenerators {B : Subalgebra g.vE.integer K} (hle : adjoinBaseField g (L.incl ∘ ys) (L.incl ∘ Ws) ≤ B) (Ys : Finset L.FormField) (Y : Set B)
    (hY1 : ∀ b ∈ Y, ∃ z ∈ Ys, L.incl z = b) (hY2 : ∀ z ∈ Ys, ∃ b ∈ Y, (b : K) = L.incl z)
    (hgen : Subring.closure (Set.range (Subalgebra.inclusion hle).toRingHom ∪ Y) = ⊤) :
    B = Algebra.adjoin g.vE.integer (L.incl '' (etaleChartGenerators L ys Ws Ys : Set L.FormField)) := by
  rw [coe_levelChartGenerators]
  set D := Algebra.adjoin g.vE.integer (L.incl '' ({L.groundConstantForm⁻¹} ∪ Set.range ys ∪ Set.range Ws ∪ (Ys : Set L.FormField))) with hD
  have hπD : (algebraMap g.Eb K g.π)⁻¹ ∈ D := by
    rw [← inclusion_groundConstantForm_inv L]; exact Algebra.subset_adjoin ⟨L.groundConstantForm⁻¹, Or.inl (Or.inl (Or.inl rfl)), rfl⟩
  have hPD : adjoinBaseField g (L.incl ∘ ys) (L.incl ∘ Ws) ≤ D := by
    refine Algebra.adjoin_le ?_
    rintro w ((⟨e, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact algebraMap_mem_subalgebra_of_inv_uniformizer_mem D hπD e
    · exact Algebra.subset_adjoin ⟨ys i, Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)), rfl⟩
    · exact Algebra.subset_adjoin ⟨Ws i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩
  apply le_antisymm
  · intro b hb
    have hb' : (⟨b, hb⟩ : B) ∈ Subring.closure (Set.range (Subalgebra.inclusion hle).toRingHom ∪ Y) := by rw [hgen]; trivial
    have key : ∀ b' : B, b' ∈ Subring.closure (Set.range (Subalgebra.inclusion hle).toRingHom ∪ Y) → (b' : K) ∈ D := by
      intro b' hb''
      induction hb'' using Subring.closure_induction with
      | mem w hw =>
        rcases hw with ⟨p, rfl⟩ | hw
        · exact hPD p.2
        · obtain ⟨z, hz, hzw⟩ := hY1 w hw
          rw [← hzw]; exact Algebra.subset_adjoin ⟨z, Or.inr hz, rfl⟩
      | zero => exact zero_mem _
      | one => exact one_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | neg a _ ha => exact neg_mem ha
      | mul a b _ _ ha hb => exact mul_mem ha hb
    exact key _ hb'
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨w, (((hw | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hw), rfl⟩
    · rw [Set.mem_singleton_iff.1 hw, inclusion_groundConstantForm_inv L, ← map_inv₀]
      exact hle (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, rfl⟩)))
    · exact hle (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
    · exact hle (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
    · obtain ⟨b, -, hb⟩ := hY2 w hw
      rw [← hb]; exact b.2
end

theorem etaleChartDescendsToLevel : EtaleChartDescendsToLevel.{u} := by
  classical
  intro kk _ g K _ _ L B c d ys Ws hB Sg Ys S Y hSg hS hY1 hY2 hgen H
  set A := Algebra.adjoin L.valuation.integer (etaleChartGenerators L ys Ws Ys : Set L.FormField) with hAdef
  have hPA : levelAdjoinBaseField L ys Ws ≤ A := levelAdjoinBaseField_le_adjoin L ys Ws Ys
  have hSr : S ⊆ Set.range (inclLevelAdjoinBaseField L ys Ws) := by
    intro p hp
    have hle : Subring.closure (L.incl '' ((Sg : Set L.FormField) ∪ Set.range ys ∪ Set.range Ws)) ≤
        Subring.map L.incl (levelAdjoinBaseField L ys Ws).toSubring := by
      rw [Subring.closure_le]
      rintro _ ⟨w, ((hw | ⟨i, rfl⟩) | ⟨i, rfl⟩), rfl⟩
      · obtain ⟨e, he, hze⟩ := hSg w hw
        have hw' : w = algebraMap L.E L.FormField ⟨e, he⟩ := L.incl.injective (hze.trans (L.compat ⟨e, he⟩).symm)
        exact ⟨w, by rw [hw']; exact algebraMap_mem_levelAdjoinBaseField L ys Ws _, rfl⟩
      · exact ⟨ys i, freeParameter_mem_levelAdjoinBaseField L ys Ws i, rfl⟩
      · exact ⟨Ws i, residueLift_mem_levelAdjoinBaseField L ys Ws i, rfl⟩
    obtain ⟨w, hw, hwp⟩ := Subring.mem_map.1 (hle (hS p hp))
    exact ⟨⟨w, hw⟩, Subtype.ext hwp⟩
  obtain ⟨B', _, t', φ, ht', hφt, hφinj, hYφ, hφcl⟩ := H _ (inclLevelAdjoinBaseField L ys Ws) (levelAdjoinBaseFieldMap_injective L ys Ws) hSr
  set β : B' →+* K := B.val.toRingHom.comp φ with hβ
  set α : levelAdjoinBaseField L ys Ws →+* K := L.incl.comp (levelAdjoinBaseField L ys Ws).val.toRingHom with hα
  have hβinj : Function.Injective β := Subtype.val_injective.comp hφinj
  have hαinj : Function.Injective α := L.incl.injective.comp Subtype.val_injective
  have hc : β.comp t' = α := by
    refine RingHom.ext fun p => ?_
    have := congrArg (fun f : levelAdjoinBaseField L ys Ws →+* B => ((f p : B) : K)) hφt
    exact this
  have hPr : ∀ w ∈ levelAdjoinBaseField L ys Ws, L.incl w ∈ Set.range β := fun w hw =>
    ⟨t' ⟨w, hw⟩, by rw [← RingHom.comp_apply, hc]; rfl⟩
  have hrange : ∀ z : K, z ∈ Set.range β ↔ ∃ a ∈ A, L.incl a = z := by
    intro z
    constructor
    · rintro ⟨w, rfl⟩
      have hcl : Subring.closure (Set.range ((Subalgebra.inclusion hB.le).toRingHom.comp (inclLevelAdjoinBaseField L ys Ws)) ∪ Y) ≤
          Subring.comap B.val.toRingHom (Subring.map L.incl A.toSubring) := by
        rw [Subring.closure_le]
        rintro b (⟨p, rfl⟩ | hb)
        · exact Subring.mem_map.2 ⟨p.1, hPA p.2, rfl⟩
        · obtain ⟨z, hz, hzb⟩ := hY1 b hb
          refine Subring.mem_map.2 ⟨z, Algebra.subset_adjoin ?_, hzb⟩
          rw [coe_levelChartGenerators]; exact Or.inr hz
      obtain ⟨a, ha, hab⟩ := Subring.mem_map.1 (hcl (hφcl w))
      exact ⟨a, ha, hab⟩
    · rintro ⟨a, ha, rfl⟩
      have hAle : A.toSubring ≤ Subring.comap L.incl β.range := by
        rw [hAdef, Algebra.adjoin_eq_ring_closure, Subring.closure_le]
        rintro w (⟨r, rfl⟩ | hw)
        · exact hPr _ ((levelAdjoinBaseField L ys Ws).algebraMap_mem r)
        · rw [coe_levelChartGenerators] at hw
          rcases hw with ((hw | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hw
          · rw [Set.mem_singleton_iff.1 hw]; exact hPr _ (groundConstantForm_inv_mem_levelAdjoinBaseField L ys Ws)
          · exact hPr _ (freeParameter_mem_levelAdjoinBaseField L ys Ws i)
          · exact hPr _ (residueLift_mem_levelAdjoinBaseField L ys Ws i)
          · obtain ⟨b, hb, hbw⟩ := hY2 w hw
            obtain ⟨u, hu⟩ := hYφ b hb
            exact ⟨u, by show ((φ u : B) : K) = L.incl w; rw [hu, hbw]⟩
      obtain ⟨u, hu⟩ := hAle ha
      exact ⟨u, hu⟩
  have het := etale_inclusion_of_etale_ranges L.incl L.incl.injective t' ht' α β hαinj hβinj hc (levelAdjoinBaseField L ys Ws) A
    (fun z => ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, hp⟩, fun ⟨a, ha, hz⟩ => ⟨⟨a, ha⟩, hz⟩⟩) hrange hPA
  exact ⟨etaleChartGenerators L ys Ws Ys, eq_adjoin_levelChartGenerators L ys Ws hB.le Ys Y hY1 hY2 hgen, hPA, het⟩

end Desingularization.SemistableReduction.LevelIdeals
