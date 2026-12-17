import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BareResidueField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FractionWithNumerator
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FractionalColonDescent
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartIntegerSpan
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EquationalFlatness
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormOfResidueField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ImageSubfield
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NonunitsInLocalization
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.DefinedOverMonotone
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearDisjointSymm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ComapLocalizationFraction
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeSubalgebraRepresentation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FreeBasisExtension
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K ResField : Type u} [Field K] [Algebra g.Eb K] [Field ResField] [Algebra g.Eb ResField]
variable {A : Subalgebra g.vE.integer K} {p : Ideal A}

theorem comapSubalgebra_localizationAt_eq_localizationAt_comap (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (hp : p.IsPrime) :
    L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.LogRegularModels.localizationAt (L.comapSubalgebra A) (p.comap (L.comapSubalgebraHom A)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, d, had, ha, hd, hxd⟩ := L.exists_mul_eq_of_mem_comapSubalgebra_localizationAt A hch hp hx
    have hd0 : d ≠ 0 := fun h => hd (by
      rw [show (⟨L.incl d, had⟩ : A) = 0 from Subtype.ext (by show L.incl d = 0; rw [h, map_zero])]; exact p.zero_mem)
    have hx' : x = a * d⁻¹ := by rw [← hxd, mul_inv_cancel_right₀ hd0]
    rw [hx']
    exact mul_mem (Algebra.subset_adjoin (Or.inl ha))
      (Algebra.subset_adjoin (Or.inr ⟨(⟨d, had⟩ : L.comapSubalgebra A), hd, rfl⟩))
  · exact fun s hs => L.embedding_mem_localizationAt_of_mem hp hs

theorem exists_sum_nonunit_of_residue_eq_zero (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g ResField) (hLTE : LT.E = L.E) (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField)
    (hLTr : ∀ z : ResField, z ∈ Set.range LT.incl ↔ ∃ y : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), ρ (L.comapSubalgebraHom _ y) = z)
    (x : K) (hx : x ∈ L.baseChangeSubalgebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))) (hxR : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (h0 : ρ ⟨x, hxR⟩ = 0) :
    ∃ (m : ℕ) (e : Fin m → g.Eb) (z : Fin m → L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)), (∀ j, g.vE (e j) ≤ 1) ∧
      (∀ j, ρ (L.comapSubalgebraHom _ (z j)) = 0) ∧ x = ∑ j, algebraMap g.Eb K (e j) * L.incl (z j : L.formField) := by
  obtain ⟨n, c, b, hcb, hrep⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sum_repr_of_mem_baseChangeSubalgebra L (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) x hx
  obtain ⟨m, e, a, -, heb, hind, haE, hca⟩ := _root_.Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne kk g L.toDiscretelyValuedSubfield n c (fun i => (hcb i).1)
  choose a' ha' using fun i j => L.base (a i j) (haE i j).1
  have hexp := _root_.Desingularization.SemistableReduction.LevelSubrings.sum_algebraMap_mul_embedding_eq_of_coeff_eq_sum L c a a' ha' e hca b
  have hzm : ∀ j, ∑ i, a' i j * b i ∈ L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := fun j =>
    sum_mem fun i _ => mul_mem (_root_.Desingularization.SemistableReduction.LevelSubrings.subfieldIntegers_subset_comapSubalgebra L _ ⟨a i j, (haE i j).1, (haE i j).2, ha' i j⟩) (hcb i).2
  let z : Fin (m + 1) → L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := fun j => ⟨_, hzm j⟩
  have hxz : x = ∑ j, algebraMap g.Eb K (e j) * L.incl (z j : L.formField) := by rw [hrep, hexp]
  refine ⟨m + 1, e, z, heb, ?_, hxz⟩
  have hce : ∀ j, algebraMap g.Eb K (e j) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun j =>
    (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p).algebraMap_mem (⟨e j, heb j⟩ : g.vE.integer)
  have he : (⟨x, hxR⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ∑ j, (⟨_, hce j⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) * L.comapSubalgebraHom _ (z j) :=
    Subtype.ext (by push_cast; exact hxz)
  rw [he, map_sum] at h0
  choose yT hyT using fun j => (hLTr (ρ (L.comapSubalgebraHom _ (z j)))).mpr ⟨z j, rfl⟩
  have hsum : ∑ j, algebraMap g.Eb ResField (e j) * LT.incl (yT j) = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.apply_algebraMap_of_valuation_le_one ρ (e j) (heb j), hyT]
  have hindT : Desingularization.SemistableReduction.LevelSubrings.LinearIndepOverSubfield LT.toDiscretelyValuedSubfield e := fun a ha => hind a fun j => hLTE ▸ ha j
  intro j
  rw [← hyT j, _root_.Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm kk g ResField LT (m + 1) e yT hindT hsum j, map_zero]

theorem algebraMap_mem_baseChangeSubalgebra_of_forall_mem (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hc : ∀ c : g.Eb, algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (c : g.Eb) :
    algebraMap g.Eb K c ∈ L.baseChangeSubalgebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_of_isUnitIn_uniformizer _ ⟨L.algebraMap_mem_baseChangeSubalgebra _ g.π_lt.le, (map_ne_zero _).mpr g.π_ne, ?_⟩ c
  obtain ⟨y, hy⟩ := L.base g.π (L.le g.π_mem)
  have hm : y⁻¹ ∈ L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
    show L.incl y⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
    rw [map_inv₀, hy, ← map_inv₀]; exact hc _
  have := L.embedding_mem_baseChangeSubalgebra _ hm
  rwa [map_inv₀, hy] at this

theorem inv_mem_baseChangeSubalgebra_of_not_mem (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g ResField) (hLTE : LT.E = L.E) (hp : p.IsPrime)
    (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField) (hρ : Function.Surjective ρ)
    (hLTr : ∀ z : ResField, z ∈ Set.range LT.incl ↔ ∃ y : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), ρ (L.comapSubalgebraHom _ y) = z)
    (b : A) (hb : b ∉ p) : (b : K)⁻¹ ∈ L.baseChangeSubalgebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
  have hSR : L.baseChangeSubalgebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := L.baseChangeSubalgebra_comapSubalgebra_le _
  have hAR : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hc : ∀ c : g.Eb, algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun c => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_algebraMap_mem_localizationAt_apply_eq hp ρ hρ c).1
  have hAS : A ≤ L.baseChangeSubalgebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
    have h1 : A ≤ L.baseChangeSubalgebra (L.comapSubalgebra A) := le_of_eq hch
    refine h1.trans (Algebra.adjoin_mono (Set.image_mono fun y hy => ?_))
    exact hAR hy
  have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
  have hbi : ((b : K))⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hρb : ρ ⟨b, hAR b.2⟩ ≠ 0 := by
    have h2 : ρ ⟨b, hAR b.2⟩ * ρ ⟨_, hbi⟩ = 1 := by
      rw [← map_mul, ← map_one ρ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hb0)
    exact left_ne_zero_of_mul_eq_one h2
  obtain ⟨n, c, f, hgen⟩ := LT.gen (ρ ⟨b, hAR b.2⟩)⁻¹
  choose y hy using fun i => (hLTr (LT.incl (f i))).mp ⟨f i, rfl⟩
  set b' : K := ∑ i, algebraMap g.Eb K (c i) * L.incl (y i : L.formField) with hb'
  have hb'S : b' ∈ L.baseChangeSubalgebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :=
    sum_mem fun i _ => mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_baseChangeSubalgebra_of_forall_mem L hc (c i)) (L.embedding_mem_baseChangeSubalgebra _ (y i).2)
  have he : (⟨b', hSR hb'S⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ∑ i, (⟨_, hc (c i)⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) * L.comapSubalgebraHom _ (y i) :=
    Subtype.ext (by push_cast; rfl)
  have hρb' : ρ ⟨b', hSR hb'S⟩ = (ρ ⟨b, hAR b.2⟩)⁻¹ := by
    rw [he, map_sum, hgen]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_algebraMap_mem_localizationAt_apply_eq hp ρ hρ (c i)).2, hy]
  have hxS : (b : K) * b' - 1 ∈ L.baseChangeSubalgebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := sub_mem (mul_mem (hAS b.2) hb'S) (one_mem _)
  have hx0 : ρ ⟨(b : K) * b' - 1, hSR hxS⟩ = 0 := by
    have : (⟨(b : K) * b' - 1, hSR hxS⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ⟨b, hAR b.2⟩ * ⟨b', hSR hb'S⟩ - 1 := Subtype.ext rfl
    rw [this, map_sub, map_mul, map_one, hρb', mul_inv_cancel₀ hρb, sub_self]
  obtain ⟨m, e, z, he1, hz0, hxz⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sum_nonunit_of_residue_eq_zero L LT hLTE ρ hLTr _ hxS (hSR hxS) hx0
  have hzu : ∀ j, ¬ IsUnit (z j) := fun j hu => (hu.map (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLocalizationHom L ρ)).ne_zero (hz0 j)
  obtain ⟨v, hv, huv⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_mul_one_add_sum_eq_one L hp hc e he1 z hzu
  rw [← hxz] at huv
  have h1 : (b : K) * (b' * v) = 1 := by rw [← huv]; ring
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact mul_mem hb'S hv

end

theorem horizontalLocalizationEventuallyChart : _root_.Desingularization.SemistableReduction.LevelSubrings.HorizontalLocalizationEventuallyChart.{u} := by
  intro kk _ g K _ _ L₀ A p hFG hp hU
  obtain ⟨ResField, _, _, ρ, hρ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_surjective_algHom_field_of_isUnitIn_uniformizer hp hU
  obtain ⟨La, hLa0, hchA, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range _root_.Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ A hFG 0
  obtain ⟨L₁, hL₁a, hQ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_form_of_residueField kk g K ResField La A p hFG hp ρ hρ
  refine ⟨L₁, hLa0.trans hL₁a, fun L hL => ?_⟩
  have hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A := (_root_.Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K La L (hL₁a.trans hL)).1 A hchA
  obtain ⟨LT, hLTE, -, hLTr⟩ := hQ L hL
  have hAR : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hAS : A ≤ L.baseChangeSubalgebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
    have h1 : A ≤ L.baseChangeSubalgebra (L.comapSubalgebra A) := le_of_eq hch
    refine h1.trans (Algebra.adjoin_mono (Set.image_mono fun y hy => ?_))
    exact hAR hy
  refine ⟨le_antisymm ?_ (L.baseChangeSubalgebra_comapSubalgebra_le _), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hch hp⟩
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hAS hx
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.inv_mem_baseChangeSubalgebra_of_not_mem L hch LT hLTE hp ρ hρ hLTr b hb

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
