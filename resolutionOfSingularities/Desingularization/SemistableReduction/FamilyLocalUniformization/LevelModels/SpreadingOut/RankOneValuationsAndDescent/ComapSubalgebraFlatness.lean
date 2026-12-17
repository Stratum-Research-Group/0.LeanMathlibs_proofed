import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GoingDownHeightOne
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CoherenceAtChartsAndPoints
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleForm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem flat_comapSubalgebraHom_of_isChartDefinedOver (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) : (L.comapSubalgebraHom A).Flat := by
  letI a1 : Algebra (L.comapSubalgebra A) A := (L.comapSubalgebraHom A).toAlgebra
  show Module.Flat (L.comapSubalgebra A) A
  refine Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.flat_of_isLinearlyDisjointSquare (R := L.comapSubalgebra A) (A := A) (S := L.comapSubalgebra A) (B := A) Function.injective_id ?_
  intro s
  obtain ⟨m, e, u, he0, he, hind, hrep⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.exists_linearIndep_expansion_of_isChartDefinedOver L A hch s
  refine ⟨m, fun j => ⟨algebraMap g.Eb K (e j), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleDescent.algebraMap_mem_of_valuation_le_one A (he j)⟩, u, Subtype.ext (by simp [he0]), fun a ha => ?_,
    fun w hw j => ?_⟩
  · apply Subtype.ext
    rw [hrep a ha]
    have : ∀ z : Fin (m + 1) → A, ((∑ j, z j : A) : K) = ∑ j, (z j : K) := fun z => map_sum A.val z _
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = L.incl (u a j) * algebraMap g.Eb K (e j)
    rw [mul_comm]
  · have h1 := congrArg A.val hw
    rw [map_sum, map_zero] at h1
    exact Subtype.ext (Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm kk g K L (m + 1) e (fun j => (w j : L.formField)) hind h1 j)

theorem isLocalization_of_eq_localizationAt {Ks : Type u} [Field Ks] [Algebra kk Ks] (S T : Subalgebra kk Ks) (q : Ideal S) (hq : q.IsPrime)
    (hT : T = Desingularization.LogRegularModels.localizationAt S q) (h : S ≤ T) :
    @IsLocalization S _ q.primeCompl T _ (Subalgebra.inclusion h).toRingHom.toAlgebra := by
  subst hT
  exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationAtPrime_localizationAt hq h

theorem flat_comapSubalgebraHom_localizationAt (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (p : Ideal A) (hp : p.IsPrime) :
    (L.comapSubalgebraHom (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)).Flat := by
  have hle : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hle' : L.comapSubalgebra A ≤ L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := fun x hx => hle hx
  letI a1 : Algebra (L.comapSubalgebra A) A := (L.comapSubalgebraHom A).toAlgebra
  letI a2 : Algebra A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  letI a3 : Algebra (L.comapSubalgebra A) (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := (Subalgebra.inclusion hle').toRingHom.toAlgebra
  letI a4 : Algebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := (L.comapSubalgebraHom (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)).toAlgebra
  letI a5 : Algebra (L.comapSubalgebra A) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
    ((L.comapSubalgebraHom (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)).comp (Subalgebra.inclusion hle').toRingHom).toAlgebra
  have t1 : IsScalarTower (L.comapSubalgebra A) A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have t2 : IsScalarTower (L.comapSubalgebra A) (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have f1 : Module.Flat (L.comapSubalgebra A) A := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.flat_comapSubalgebraHom_of_isChartDefinedOver L A hch
  have l1 : IsLocalization p.primeCompl (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalizationAtPrime_localizationAt hp hle
  have f2 : Module.Flat A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := IsLocalization.flat _ p.primeCompl
  have f3 : Module.Flat (L.comapSubalgebra A) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := Module.Flat.trans (L.comapSubalgebra A) A _
  have l2 : IsLocalization (p.comap (L.comapSubalgebraHom A)).primeCompl (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.isLocalization_of_eq_localizationAt _ _ _ (Ideal.comap_isPrime (L.comapSubalgebraHom A) p) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hch hp) hle'
  show Module.Flat (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
  exact (Module.flat_iff_of_isLocalization (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (p.comap (L.comapSubalgebraHom A)).primeCompl _).mpr f3

theorem isNoetherianRing_comapSubalgebra_localizationAt (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : A.FG) (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (p : Ideal A) (hp : p.IsPrime) :
    IsNoetherianRing (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hch hp]
  exact Desingularization.SemistableReduction.LevelSubrings.isNoetherianRing_localizationAt _ _ (Ideal.comap_isPrime (L.comapSubalgebraHom A) p) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isNoetherianRing_comapSubalgebra L A hA hch)

theorem comapSubalgebraHom_injective (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Function.Injective (L.comapSubalgebraHom R) := by
  intro a b h
  exact Subtype.ext (L.incl.injective (congrArg Subtype.val h))

theorem isUnit_of_isUnit_comapSubalgebraHom (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (t : L.comapSubalgebra R) (h : IsUnit (L.comapSubalgebraHom R t)) : IsUnit t := by
  obtain ⟨h0, h1⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem R _).mp h
  refine (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ t).mpr ⟨fun h => h0 (by show L.incl (t : L.formField) = 0; rw [h, map_zero]), ?_⟩
  show L.incl (t : L.formField)⁻¹ ∈ R
  rw [map_inv₀]
  exact h1

theorem isFractionRing_comapSubalgebra_of_le (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A R : Subalgebra g.vE.integer K) (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (hAR : A ≤ R) :
    IsFractionRing (L.comapSubalgebra R) L.formField := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  have hb : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
  have hz : z ∈ L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A ⊥) := by
    show L.incl z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A ⊥
    obtain ⟨a, ha, b, hb', hb0, e⟩ := hA.2.1 (L.incl z)
    rw [e, div_eq_mul_inv]
    refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ha)) (Algebra.subset_adjoin (Or.inr ⟨⟨b, hb'⟩, ?_, rfl⟩))
    rw [Ideal.mem_bot]
    exact fun h => hb0 (congrArg Subtype.val h)
  obtain ⟨a, d, had, ha, hd, e⟩ := L.exists_mul_eq_of_mem_comapSubalgebra_localizationAt A hch hb hz
  have hd0 : d ≠ 0 := fun h => hd (by
    rw [Ideal.mem_bot]; exact Subtype.ext (by show L.incl d = 0; rw [h, map_zero]))
  refine ⟨⟨a, hAR ha⟩, ⟨d, hAR had⟩, ?_⟩
  show z = a / d
  rw [← e, mul_div_cancel_right₀ _ hd0]

theorem isIntegrallyClosed_comapSubalgebra_of_isNormal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal R) [IsFractionRing (L.comapSubalgebra R) L.formField] :
    IsIntegrallyClosed (L.comapSubalgebra R) := by
  rw [isIntegrallyClosed_iff L.formField]
  intro x hx
  have h : IsIntegral R (L.incl x) := hx.map_of_comp_eq (L.comapSubalgebraHom R) L.incl (by ext y; rfl)
  exact ⟨⟨x, hR _ h⟩, rfl⟩

theorem exists_functionFieldForm_isChartDefinedOver (A : Subalgebra g.vE.integer K) (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (s : Finset K) :
    ∃ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A ∧ ∀ x ∈ s, ∃ y : L.formField, L.incl y = x := by
  obtain ⟨L₀⟩ := Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.essFiniteTypeOfFGFractionField kk g K A hA.1 hA.2.1)
  obtain ⟨La, -, hcha, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ A hA.1 0
  obtain ⟨L, hLaL, hgen⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected La s
  exact ⟨L, (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K La L hLaL).1 A hcha, hgen⟩

noncomputable def levelAtLocalization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : A.FG) (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (p : Ideal A) (hp : p.IsPrime) :
    Desingularization.SemistableReduction.LevelSubrings.HeightOneLocalization.GoingDownNoetherianDomain (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
  letI a4 : Algebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := (L.comapSubalgebraHom (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)).toAlgebra
  haveI : Module.Flat (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.flat_comapSubalgebraHom_localizationAt L A hch p hp
  { T := L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
    noeth := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.isNoetherianRing_comapSubalgebra_localizationAt L A hA hch p hp
    instAlgebraBaseRing := a4
    gd := Algebra.HasGoingDown.of_flat
    inj := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization.comapSubalgebraHom_injective L _ }

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HeightOneLocalization
