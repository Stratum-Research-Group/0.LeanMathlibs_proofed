import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NoetherianGoingDownBase
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EtaleOverForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NoetherianLocalization
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocalizationRestrictSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HasFormMonotone
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HorizontalLocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormExistence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EssentialFiniteType
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.Noetherian
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.HeightOneLocalization

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem restrictSubalgebraHom_flat (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hch : IsChartDefinedOverForm L A) : (L.restrictSubalgebraHom A).Flat := by
  letI : CommRing A := A.toCommRing
  letI : CommRing (L.restrictSubalgebra A) := (L.restrictSubalgebra A).toCommRing
  letI a1 : Algebra (L.restrictSubalgebra A) A := (L.restrictSubalgebraHom A).toAlgebra
  let A₀ := L.restrictSubalgebra A
  let a00 : Algebra A₀ A₀ := Algebra.id A₀
  let aAA : Algebra A A := Algebra.id A
  let t0A : @IsScalarTower A₀ A₀ A a00.toSMul a1.toSMul a1.toSMul :=
    @IsScalarTower.of_algebraMap_eq A₀ A₀ A A₀.toCommSemiring A₀.toCommSemiring A.toSemiring
      a00 a1 a1 (fun _ => rfl)
  let tAA : @IsScalarTower A₀ A A a1.toSMul aAA.toSMul a1.toSMul :=
    @IsScalarTower.of_algebraMap_eq A₀ A A A₀.toCommSemiring A.toCommSemiring A.toSemiring
      a1 aAA a1 (fun _ => rfl)
  show Module.Flat A₀ A
  refine @EtaleDescent.flat_of_hasLinearlyDisjointSpans A₀ A A₀ A
    A₀.toCommRing A.toCommRing A₀.toCommRing A.toCommRing a1 a00 aAA a1 a1 tAA t0A
    Function.injective_id ?_
  intro s
  obtain ⟨m, e, u, he0, he, hind, hrep⟩ := EtaleDescent.exists_linearIndep_expansion_of_isChartDefinedOverForm L A hch s
  refine ⟨m, fun j => ⟨algebraMap g.Eb K (e j), EtaleDescent.algebraMap_mem_of_valuation_le_one A (he j)⟩, u, Subtype.ext (by simp [he0]), fun a ha => ?_,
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
    exact Subtype.ext (linearIndepOverFieldFormOfLevelField kk g K L (m + 1) e (fun j => (w j : L.FormField)) hind h1 j)

theorem isLocalization_of_eq_localizationAt {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field Ks] [Algebra k Ks]
    (S T : Subalgebra vk.integer Ks) (q : Ideal S) (hq : q.IsPrime)
    (hT : T = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt S q) (h : S ≤ T) :
    @IsLocalization S _ q.primeCompl T _ (Subalgebra.inclusion h).toRingHom.toAlgebra := by
  subst hT
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalizationAtPrime_localizationAt hq h

theorem restrictSubalgebraHom_localizationAt_flat (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hch : IsChartDefinedOverForm L A) (p : Ideal A) (hp : p.IsPrime) :
    (L.restrictSubalgebraHom (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)).Flat := by
  have hle : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hle' : L.restrictSubalgebra A ≤ L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := fun x hx => hle hx
  letI : CommRing A := A.toCommRing
  letI : CommRing (L.restrictSubalgebra A) := (L.restrictSubalgebra A).toCommRing
  letI a1 : Algebra (L.restrictSubalgebra A) A := (L.restrictSubalgebraHom A).toAlgebra
  letI a2 : Algebra A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  letI a3 : Algebra (L.restrictSubalgebra A) (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := (Subalgebra.inclusion hle').toRingHom.toAlgebra
  letI a4 : Algebra (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := (L.restrictSubalgebraHom (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)).toAlgebra
  letI a5 : Algebra (L.restrictSubalgebra A) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
    ((L.restrictSubalgebraHom (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)).comp (Subalgebra.inclusion hle').toRingHom).toAlgebra
  have t1 : IsScalarTower (L.restrictSubalgebra A) A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
  let A₀ := L.restrictSubalgebra A
  let B₀ := L.restrictSubalgebra B
  letI : CommRing B := B.toCommRing
  letI : CommRing B₀ := B₀.toCommRing
  letI t2 : @IsScalarTower A₀ B₀ B a3.toSMul a4.toSMul a5.toSMul :=
    @IsScalarTower.of_algebraMap_eq A₀ B₀ B _ _ _ a3 a4 a5 (fun _ => rfl)
  have f1 : Module.Flat (L.restrictSubalgebra A) A := restrictSubalgebraHom_flat L A hch
  have l1 : IsLocalization p.primeCompl (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalizationAtPrime_localizationAt hp hle
  have f2 : Module.Flat A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := IsLocalization.flat _ p.primeCompl
  have f3 : Module.Flat (L.restrictSubalgebra A) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := Module.Flat.trans (L.restrictSubalgebra A) A _
  have l2 : IsLocalization (p.comap (L.restrictSubalgebraHom A)).primeCompl (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :=
    isLocalization_of_eq_localizationAt _ _ _ (Ideal.comap_isPrime (L.restrictSubalgebraHom A) p) (restrictSubalgebra_localizationAt_eq L hch hp) hle'
  show Module.Flat (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
  exact (Module.flat_iff_of_isLocalization (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (p.comap (L.restrictSubalgebraHom A)).primeCompl _).mpr f3

theorem isNoetherianRing_restrictSubalgebra_localizationAt (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : A.FG) (hch : IsChartDefinedOverForm L A) (p : Ideal A) (hp : p.IsPrime) :
    IsNoetherianRing (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
  rw [restrictSubalgebra_localizationAt_eq L hch hp]
  exact isNoetherianRing_localizationAt _ _ (Ideal.comap_isPrime (L.restrictSubalgebraHom A) p) (isNoetherianRing_restrictSubalgebra L A hA hch)

theorem restrictSubalgebraHom_injective (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Function.Injective (L.restrictSubalgebraHom R) := by
  intro a b h
  exact Subtype.ext (L.incl.injective (congrArg Subtype.val h))

theorem isUnit_of_isUnit_restrictSubalgebraHom (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (t : L.restrictSubalgebra R) (h : IsUnit (L.restrictSubalgebraHom R t)) : IsUnit t := by
  obtain ⟨h0, h1⟩ := (subalgebra_isUnit_iff R _).mp h
  refine (subalgebra_isUnit_iff _ t).mpr ⟨fun h => h0 (by show L.incl (t : L.FormField) = 0; rw [h, map_zero]), ?_⟩
  show L.incl (t : L.FormField)⁻¹ ∈ R
  rw [map_inv₀]
  exact h1

theorem isFractionRing_restrictSubalgebra (L : FunctionFieldForm g K) (A R : Subalgebra g.vE.integer K) (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hch : IsChartDefinedOverForm L A) (hAR : A ≤ R) :
    IsFractionRing (L.restrictSubalgebra R) L.FormField := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  have hb : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
  have hz : z ∈ L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A ⊥) := by
    show L.incl z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A ⊥
    obtain ⟨a, ha, b, hb', hb0, e⟩ := hA.2.1 (L.incl z)
    rw [e, div_eq_mul_inv]
    refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ha)) (Algebra.subset_adjoin (Or.inr ⟨⟨b, hb'⟩, ?_, rfl⟩))
    rw [Ideal.mem_bot]
    exact fun h => hb0 (congrArg Subtype.val h)
  obtain ⟨a, d, had, ha, hd, e⟩ := L.exists_mul_eq_of_mem_restrictSubalgebra_localizationAt A hch hb hz
  have hd0 : d ≠ 0 := fun h => hd (by
    rw [Ideal.mem_bot]; exact Subtype.ext (by show L.incl d = 0; rw [h, map_zero]))
  refine ⟨⟨a, hAR ha⟩, ⟨d, hAR had⟩, ?_⟩
  show z = a / d
  rw [← e, mul_div_cancel_right₀ _ hd0]

theorem isIntegrallyClosed_restrictSubalgebra (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal R) [IsFractionRing (L.restrictSubalgebra R) L.FormField] :
    IsIntegrallyClosed (L.restrictSubalgebra R) := by
  rw [isIntegrallyClosed_iff L.FormField]
  intro x hx
  have h : IsIntegral R (L.incl x) := hx.map_of_comp_eq (L.restrictSubalgebraHom R) L.incl (by ext y; rfl)
  exact ⟨⟨x, hR _ h⟩, rfl⟩

theorem exists_isChartDefinedOverForm_of_finset (A : Subalgebra g.vE.integer K) (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (s : Finset K) :
    ∃ L : FunctionFieldForm g K, IsChartDefinedOverForm L A ∧ ∀ x ∈ s, ∃ y : L.FormField, L.incl y = x := by
  obtain ⟨L₀⟩ := fieldFormExists kk g K (essFiniteTypeOfFG kk g K A hA.1 hA.2.1)
  obtain ⟨La, -, hcha, -⟩ := exists_le_isChartDefinedOverForm_and_mem_range fieldFormsDirected L₀ A hA.1 0
  obtain ⟨L, hLaL, hgen⟩ := exists_le_forall_mem_finset_mem_range fieldFormsDirected La s
  exact ⟨L, (hasFormMonotone kk g K La L hLaL).1 A hcha, hgen⟩

noncomputable def levelBaseOfLocalization (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : A.FG) (hch : IsChartDefinedOverForm L A) (p : Ideal A) (hp : p.IsPrime) :
    NoetherianGoingDownBase (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
  letI a4 : Algebra (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := (L.restrictSubalgebraHom (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)).toAlgebra
  haveI : Module.Flat (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := restrictSubalgebraHom_localizationAt_flat L A hch p hp
  { T := L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
    noeth := isNoetherianRing_restrictSubalgebra_localizationAt L A hA hch p hp
    instAlgebraBase := a4
    gd := Algebra.HasGoingDown.of_flat
    inj := restrictSubalgebraHom_injective L _ }

end Desingularization.SemistableReduction.LevelIdeals.HeightOneLocalization
