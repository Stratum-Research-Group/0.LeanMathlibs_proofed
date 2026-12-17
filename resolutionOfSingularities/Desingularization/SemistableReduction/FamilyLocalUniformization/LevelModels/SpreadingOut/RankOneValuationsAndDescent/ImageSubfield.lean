import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ComapLocalizationFraction
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NonunitsInLocalization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeSubalgebraRepresentation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ClosureEqTopSums
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FractionalColonDescent
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K ResField : Type u} [Field K] [Algebra g.Eb K] [Field ResField] [Algebra g.Eb ResField]
variable {A : Subalgebra g.vE.integer K} {p : Ideal A}

theorem inv_mem_localizationAt_of_apply_ne_zero (hp : p.IsPrime) (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField) (hρ : Function.Surjective ρ)
    (r : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (hr : ρ r ≠ 0) : (r : K)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := by
  by_contra hinv
  have hN : (r : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := ⟨r.2, fun hu => hinv hu.2.2⟩
  obtain ⟨r', hr'⟩ := hρ (ρ r)⁻¹
  have hu0 : ρ (1 - r' * r) = 0 := by
    rw [map_sub, map_one, map_mul, hr', inv_mul_cancel₀ hr, sub_self]
  by_cases hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ((1 - r' * r : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : K)
  · have h1 : ρ (1 - r' * r) * ρ ⟨_, hU.2.2⟩ = 1 := by
      rw [← map_mul, ← map_one ρ]
      congr 1
      exact Subtype.ext (mul_inv_cancel₀ hU.2.1)
    rw [hu0, zero_mul] at h1
    exact zero_ne_one h1
  · have h2 := Desingularization.SemistableReduction.LevelSubrings.add_mem_nonunitsIn_localizationAt hp (x := ((1 - r' * r : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : K))
      ⟨(1 - r' * r : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p).2, hU⟩ (Desingularization.SemistableReduction.LevelSubrings.mul_mem_nonunitsIn _ r'.2 hN)
    have h3 : ((1 - r' * r : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : K) + (r' : K) * (r : K) = 1 := by
      push_cast; ring
    rw [h3] at h2
    exact h2.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem apply_algebraMap_of_valuation_le_one (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField) (c : g.Eb) (hc : g.vE c ≤ 1)
    (h : algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : ρ ⟨algebraMap g.Eb K c, h⟩ = algebraMap g.Eb ResField c :=
  ρ.commutes (⟨c, hc⟩ : g.vE.integer)

theorem exists_algebraMap_mem_localizationAt_apply_eq (hp : p.IsPrime) (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField) (hρ : Function.Surjective ρ) (c : g.Eb) :
    ∃ h : algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p, ρ ⟨algebraMap g.Eb K c, h⟩ = algebraMap g.Eb ResField c := by
  by_cases hc : g.vE c ≤ 1
  · exact ⟨(Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p).algebraMap_mem (⟨c, hc⟩ : g.vE.integer), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.apply_algebraMap_of_valuation_le_one ρ c hc _⟩
  · have hc' : 1 < g.vE c := not_le.mp hc
    have hc0 : c ≠ 0 := fun h => by
      rw [h, map_zero] at hc'; exact absurd hc' (not_lt.mpr zero_le')
    have hi : g.vE c⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ hc'.le
    have hm : algebraMap g.Eb K c⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
      (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p).algebraMap_mem (⟨c⁻¹, hi⟩ : g.vE.integer)
    have hρi := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.apply_algebraMap_of_valuation_le_one ρ c⁻¹ hi hm
    have hne : ρ ⟨algebraMap g.Eb K c⁻¹, hm⟩ ≠ 0 := by
      rw [hρi]; exact (map_ne_zero _).mpr (inv_ne_zero hc0)
    have hinv := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_mem_localizationAt_of_apply_ne_zero hp ρ hρ ⟨_, hm⟩ hne
    have he : (algebraMap g.Eb K c⁻¹)⁻¹ = algebraMap g.Eb K c := by rw [map_inv₀, inv_inv]
    have hmem : algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := he ▸ hinv
    refine ⟨hmem, ?_⟩
    have h1 : ρ ⟨algebraMap g.Eb K c, hmem⟩ * ρ ⟨algebraMap g.Eb K c⁻¹, hm⟩ = 1 := by
      rw [← map_mul, ← map_one ρ]
      congr 1
      exact Subtype.ext (by
        show algebraMap g.Eb K c * algebraMap g.Eb K c⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hc0, map_one])
    rw [hρi, map_inv₀] at h1
    exact eq_of_mul_inv_eq_one h1

noncomputable def levelLocalizationHom (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField) : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) →+* ResField :=
  (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →+* ResField).comp (L.comapSubalgebraHom (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))

noncomputable def imageSubfield (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hp : p.IsPrime) (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField) (hρ : Function.Surjective ρ) :
    Subfield ResField :=
  { (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLocalizationHom L ρ).range with
    inv_mem' := by
      rintro _ ⟨y, rfl⟩
      by_cases h0 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLocalizationHom L ρ y = 0
      · rw [h0, inv_zero]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLocalizationHom L ρ).range.zero_mem
      · have hinv := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_mem_localizationAt_of_apply_ne_zero hp ρ hρ (L.comapSubalgebraHom _ y) h0
        have hy : (y : L.formField)⁻¹ ∈ L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
          show L.incl (y : L.formField)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
          rw [map_inv₀]; exact hinv
        refine ⟨⟨_, hy⟩, ?_⟩
        have hy0 : (y : L.formField) ≠ 0 := fun h => h0 (by rw [show y = 0 from Subtype.ext h, map_zero])
        have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLocalizationHom L ρ ⟨_, hy⟩ * Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLocalizationHom L ρ y = 1 := by
          rw [← map_mul, ← map_one (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLocalizationHom L ρ)]
          congr 1
          exact Subtype.ext (inv_mul_cancel₀ hy0)
        exact eq_inv_of_mul_eq_one_left h1 }

theorem algebraMap_mem_imageSubfield (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hp : p.IsPrime) (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField) (hρ : Function.Surjective ρ)
    (x : g.Eb) (hx : x ∈ L.E) : algebraMap g.Eb ResField x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ := by
  obtain ⟨y, hy⟩ := L.base x hx
  obtain ⟨h, hρx⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_algebraMap_mem_localizationAt_apply_eq hp ρ hρ x
  refine ⟨⟨y, show L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p by rw [hy]; exact h⟩, ?_⟩
  rw [← hρx]
  show ρ _ = ρ _
  congr 1
  exact Subtype.ext hy

theorem closure_imageSubfield_union_range_algebraMap_eq_top (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (hp : p.IsPrime) (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField)
    (hρ : Function.Surjective ρ) :
    Subfield.closure ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ : Set ResField) ∪ Set.range (algebraMap g.Eb ResField)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  set C := Subfield.closure ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ : Set ResField) ∪ Set.range (algebraMap g.Eb ResField)) with hC
  have hAR : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hA : ∀ (a : K) (ha : a ∈ A), ρ ⟨a, hAR ha⟩ ∈ C := by
    intro a ha
    have hle : A ≤ L.baseChangeSubalgebra (L.comapSubalgebra A) := le_of_eq hch
    obtain ⟨n, c, b, hcb, hrep⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sum_repr_of_mem_baseChangeSubalgebra L (L.comapSubalgebra A) a (hle ha)
    have hb : ∀ i, L.incl (b i) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun i => hAR (hcb i).2
    have hc : ∀ i, algebraMap g.Eb K (c i) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun i =>
      (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p).algebraMap_mem (⟨c i, (hcb i).1⟩ : g.vE.integer)
    have he : (⟨a, hAR ha⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) =
        ∑ i, (⟨_, hc i⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) * ⟨_, hb i⟩ :=
      Subtype.ext (by push_cast; exact hrep)
    rw [he, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.apply_algebraMap_of_valuation_le_one ρ (c i) (hcb i).1]
    exact mul_mem (Subfield.subset_closure (Or.inr ⟨c i, rfl⟩))
      (Subfield.subset_closure (Or.inl ⟨⟨b i, hb i⟩, rfl⟩))
  obtain ⟨r, rfl⟩ := hρ z
  obtain ⟨a, b, hb, hab⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt_of_isPrime hp r.2
  have hbi : ((b : K))⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
  have h1 : ρ r * ρ ⟨b, hAR b.2⟩ = ρ ⟨a, hAR a.2⟩ := by
    rw [← map_mul]; congr 1; exact Subtype.ext hab
  have h2 : ρ ⟨b, hAR b.2⟩ * ρ ⟨_, hbi⟩ = 1 := by
    rw [← map_mul, ← map_one ρ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hb0)
  have h3 : ρ ⟨b, hAR b.2⟩ ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have h4 : ρ r = ρ ⟨a, hAR a.2⟩ / ρ ⟨b, hAR b.2⟩ := by
    rw [← h1, mul_div_cancel_right₀ _ h3]
  rw [h4]
  exact div_mem (hA a a.2) (hA b b.2)

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
