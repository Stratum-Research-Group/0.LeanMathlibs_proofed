import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ImageSubfield
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExistsForm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartDefinedOverAdjoin
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K ResField : Type u} [Field K] [Algebra g.Eb K] [Field ResField] [Algebra g.Eb ResField]
variable {A : Subalgebra g.vE.integer K} {p : Ideal A}

theorem isChartDefinedOver_and_comapSubalgebra_eq_adjoin (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (σ : Finset K) (hσ : Algebra.adjoin g.vE.integer (σ : Set K) = A)
    (hL : ∀ x ∈ σ, ∃ y : L.formField, L.incl y = x) :
    Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A ∧ ∃ s : Finset L.formField, (∀ y ∈ s, L.incl y ∈ σ) ∧ L.comapSubalgebra A = Algebra.adjoin kk (L.subfieldIntegers ∪ (s : Set L.formField)) := by
  classical
  have hsub : (σ : Set K) ⊆ L.incl '' Set.univ := fun z hz => by
    obtain ⟨y, hy⟩ := hL z hz
    exact ⟨y, trivial, hy⟩
  obtain ⟨s, -, hs⟩ := Finset.subset_set_image_iff.mp hsub
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L s
  rw [← Finset.coe_image, hs, hσ] at h1
  exact ⟨h1.1, s, fun y hy => hs ▸ Finset.mem_image_of_mem _ hy, h1.2⟩

theorem imageSubfield_le_of_forall_mem (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (σ : Finset K) (hσ : Algebra.adjoin g.vE.integer (σ : Set K) = A)
    (hL : ∀ x ∈ σ, ∃ y : L.formField, L.incl y = x) (hp : p.IsPrime)
    (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField) (hρ : Function.Surjective ρ) (T : Subfield ResField)
    (hE : ∀ x ∈ L.E, algebraMap g.Eb ResField x ∈ T) (hT : ∀ a ∈ σ, ∀ h : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p, ρ ⟨a, h⟩ ∈ T) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.imageSubfield L hp ρ hρ ≤ T := by
  obtain ⟨hch, s, hsσ, hdn⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isChartDefinedOver_and_comapSubalgebra_eq_adjoin L σ hσ hL
  have hAR : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hA : ∀ y ∈ L.comapSubalgebra A, ∃ h : L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p, ρ ⟨L.incl y, h⟩ ∈ T := by
    intro y hy
    rw [hdn] at hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨x, hx, hx1, hyx⟩ | hy
      · have hm : algebraMap g.Eb K x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
          (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p).algebraMap_mem (⟨x, hx1⟩ : g.vE.integer)
        refine ⟨hyx ▸ hm, ?_⟩
        have : (⟨L.incl y, hyx ▸ hm⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ⟨algebraMap g.Eb K x, hm⟩ :=
          Subtype.ext hyx
        rw [this, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.apply_algebraMap_of_valuation_le_one ρ x hx1]
        exact hE x hx
      · have hm : L.incl y ∈ A := hσ ▸ Algebra.subset_adjoin (Finset.mem_coe.mpr (hsσ y hy))
        exact ⟨hAR hm, hT _ (hsσ y hy) _⟩
    | algebraMap c =>
      have hm : algebraMap g.Eb K (algebraMap kk g.Eb c) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
        (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p).algebraMap_mem (⟨_, g.valuation_algebraMap_le_one c⟩ : g.vE.integer)
      refine ⟨(L.compat c) ▸ hm, ?_⟩
      have : (⟨L.incl (algebraMap kk L.formField c), (L.compat c) ▸ hm⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ⟨_, hm⟩ :=
        Subtype.ext (L.compat c)
      rw [this, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.apply_algebraMap_of_valuation_le_one ρ _ (g.valuation_algebraMap_le_one c)]
      exact hE _ (L.E.algebraMap_mem c)
    | add x y _ _ hx hy =>
      obtain ⟨h1, h1'⟩ := hx
      obtain ⟨h2, h2'⟩ := hy
      have hm : L.incl (x + y) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := by rw [map_add]; exact add_mem h1 h2
      refine ⟨hm, ?_⟩
      have : (⟨L.incl (x + y), hm⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ⟨_, h1⟩ + ⟨_, h2⟩ :=
        Subtype.ext (map_add _ _ _)
      rw [this]
      change ρ.toRingHom (_ + _) ∈ T
      rw [RingHom.map_add]
      exact add_mem h1' h2'
    | mul x y _ _ hx hy =>
      obtain ⟨h1, h1'⟩ := hx
      obtain ⟨h2, h2'⟩ := hy
      have hm : L.incl (x * y) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := by rw [map_mul]; exact mul_mem h1 h2
      refine ⟨hm, ?_⟩
      have : (⟨L.incl (x * y), hm⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ⟨_, h1⟩ * ⟨_, h2⟩ :=
        Subtype.ext (map_mul _ _ _)
      rw [this, map_mul]; exact mul_mem h1' h2'
  rintro _ ⟨y, rfl⟩
  obtain ⟨a, d, had, ha, hd, hyd⟩ := L.exists_mul_eq_of_mem_comapSubalgebra_localizationAt A hch hp y.2
  obtain ⟨ha1, ha2⟩ := hA a ha
  obtain ⟨hd1, hd2⟩ := hA d had
  have hdi : (L.incl d)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := Algebra.subset_adjoin (Or.inr ⟨⟨_, had⟩, hd, rfl⟩)
  have hd0 : L.incl d ≠ 0 := fun h => hd (by
    rw [show (⟨L.incl d, had⟩ : A) = 0 from Subtype.ext h]; exact p.zero_mem)
  have h2 : ρ ⟨_, hd1⟩ * ρ ⟨_, hdi⟩ = 1 := by
    rw [← map_mul, ← map_one ρ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hd0)
  have h3 : ρ ⟨_, hd1⟩ ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLocalizationHom L ρ y * ρ ⟨_, hd1⟩ = ρ ⟨_, ha1⟩ := by
    show ρ (L.comapSubalgebraHom _ y) * _ = _
    rw [← map_mul]; congr 1
    exact Subtype.ext (by show L.incl (y : L.formField) * L.incl d = L.incl a; rw [← map_mul, hyd])
  have h4 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLocalizationHom L ρ y = ρ ⟨_, ha1⟩ / ρ ⟨_, hd1⟩ := by rw [← h1, mul_div_cancel_right₀ _ h3]
  show Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLocalizationHom L ρ y ∈ T
  rw [h4]
  exact div_mem ha2 hd2

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
