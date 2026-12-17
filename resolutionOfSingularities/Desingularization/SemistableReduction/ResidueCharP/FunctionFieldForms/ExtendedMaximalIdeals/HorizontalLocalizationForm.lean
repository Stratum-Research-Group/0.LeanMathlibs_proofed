import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.BareResidueField
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FractionNumerator
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K TargetResidueField : Type u} [Field K] [Algebra g.Eb K] [Field TargetResidueField] [Algebra g.Eb TargetResidueField]
variable {A : Subalgebra g.vE.integer K} {p : Ideal A}

theorem restrictSubalgebra_localizationAt_eq (L : FunctionFieldForm g K) (hch : IsChartDefinedOverForm L A) (hp : p.IsPrime) :
    L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, d, had, ha, hd, hxd⟩ := L.exists_mul_eq_of_mem_restrictSubalgebra_localizationAt A hch hp hx
    have hd0 : d ≠ 0 := fun h => hd (by
      rw [show (⟨L.incl d, had⟩ : A) = 0 from Subtype.ext (by show L.incl d = 0; rw [h, map_zero])]
      exact p.zero_mem)
    have hx' : x = a * d⁻¹ := by rw [← hxd, mul_inv_cancel_right₀ hd0]
    rw [hx']
    exact mul_mem (Algebra.subset_adjoin (Or.inl ha))
      (Algebra.subset_adjoin (Or.inr ⟨(⟨d, had⟩ : L.restrictSubalgebra A), hd, rfl⟩))
  · exact fun s hs => L.inclusion_mem_localizationAt_of_mem_localizationAt_restrict hp hs

theorem exists_sum_eq_of_residue_eq_zero (L : FunctionFieldForm g K) (LT : FunctionFieldForm g TargetResidueField) (hLTE : LT.E = L.E) (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] TargetResidueField)
    (hLTr : ∀ z : TargetResidueField, z ∈ Set.range LT.incl ↔ ∃ y : L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), ρ (L.restrictSubalgebraHom _ y) = z)
    (x : K) (hx : x ∈ L.baseChangeSubalgebra (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))) (hxR : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (h0 : ρ ⟨x, hxR⟩ = 0) :
    ∃ (m : ℕ) (e : Fin m → g.Eb) (z : Fin m → L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)), (∀ j, g.vE (e j) ≤ 1) ∧
      (∀ j, ρ (L.restrictSubalgebraHom _ (z j)) = 0) ∧ x = ∑ j, algebraMap g.Eb K (e j) * L.incl (z j : L.FormField) := by
  obtain ⟨n, c, b, hcb, hrep⟩ := exists_eq_sum_of_mem_baseChangeSubalgebra L (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) x hx
  obtain ⟨m, e, a, -, heb, hind, haE, hca⟩ := integersSplitOverLevelIntegers kk g L.toDiscreteSubfieldOver n c (fun i => (hcb i).1)
  choose a' ha' using fun i j => L.exists_inclusion_eq_algebraMap_of_mem_subfield (a i j) (haE i j).1
  have hexp := sum_algebraMap_mul_inclusion_eq_of_eq_sum_mul L c a a' ha' e hca b
  have hzm : ∀ j, ∑ i, a' i j * b i ∈ L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := fun j =>
    sum_mem fun i _ => mul_mem (integerImage_subset_coe_restrictSubalgebra L _ ⟨a i j, (haE i j).1, (haE i j).2, ha' i j⟩) (hcb i).2
  let z : Fin (m + 1) → L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := fun j => ⟨_, hzm j⟩
  have hxz : x = ∑ j, algebraMap g.Eb K (e j) * L.incl (z j : L.FormField) := by rw [hrep, hexp]
  refine ⟨m + 1, e, z, heb, ?_, hxz⟩
  have hce : ∀ j, algebraMap g.Eb K (e j) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun j =>
    (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p).algebraMap_mem (⟨e j, heb j⟩ : g.vE.integer)
  have he : (⟨x, hxR⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ∑ j, (⟨_, hce j⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) * L.restrictSubalgebraHom _ (z j) :=
    Subtype.ext (by push_cast; exact hxz)
  rw [he, map_sum] at h0
  choose yT hyT using fun j => (hLTr (ρ (L.restrictSubalgebraHom _ (z j)))).mpr ⟨z j, rfl⟩
  have hsum : ∑ j, algebraMap g.Eb TargetResidueField (e j) * LT.incl (yT j) = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_algebraMap_of_valuation_le_one ρ (e j) (heb j), hyT]
  have hindT : LinearIndepOverLevelField LT.toDiscreteSubfieldOver e := fun a ha => hind a fun j => hLTE ▸ ha j
  intro j
  rw [← hyT j, linearIndepOverFieldFormOfLevelField kk g TargetResidueField LT (m + 1) e yT hindT hsum j, map_zero]

theorem algebraMap_mem_baseChangeSubalgebra_restrict_localizationAt (L : FunctionFieldForm g K) (hc : ∀ c : g.Eb, algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (c : g.Eb) :
    algebraMap g.Eb K c ∈ L.baseChangeSubalgebra (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
  refine algebraMap_mem_subalgebra_of_isUnitIn_uniformizer _ ⟨L.algebraMap_mem_baseChangeSubalgebra _ g.π_lt.le, (map_ne_zero _).mpr g.π_ne, ?_⟩ c
  obtain ⟨y, hy⟩ := L.exists_inclusion_eq_algebraMap_of_mem_subfield g.π (L.le g.uniformizer_mem_discreteSubfield)
  have hm : y⁻¹ ∈ L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
    show L.incl y⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
    rw [map_inv₀, hy, ← map_inv₀]
    exact hc _
  have := L.inclusion_mem_baseChangeSubalgebra _ hm
  rwa [map_inv₀, hy] at this

theorem inv_mem_baseChangeSubalgebra_restrict_localizationAt (L : FunctionFieldForm g K) (hch : IsChartDefinedOverForm L A) (LT : FunctionFieldForm g TargetResidueField) (hLTE : LT.E = L.E) (hp : p.IsPrime)
    (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] TargetResidueField) (hρ : Function.Surjective ρ)
    (hLTr : ∀ z : TargetResidueField, z ∈ Set.range LT.incl ↔ ∃ y : L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), ρ (L.restrictSubalgebraHom _ y) = z)
    (b : A) (hb : b ∉ p) : (b : K)⁻¹ ∈ L.baseChangeSubalgebra (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
  have hSR : L.baseChangeSubalgebra (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := L.baseChangeSubalgebra_restrictSubalgebra_le _
  have hAR : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hc : ∀ c : g.Eb, algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun c => (exists_algebraMap_mem_localizationAt_map_eq hp ρ hρ c).1
  have hAS : A ≤ L.baseChangeSubalgebra (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
    have h1 : A ≤ L.baseChangeSubalgebra (L.restrictSubalgebra A) := le_of_eq hch
    refine h1.trans (Algebra.adjoin_mono (Set.image_mono fun y hy => ?_))
    exact hAR hy
  have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
  have hbi : ((b : K))⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hρb : ρ ⟨b, hAR b.2⟩ ≠ 0 := by
    have h2 : ρ ⟨b, hAR b.2⟩ * ρ ⟨_, hbi⟩ = 1 := by
      rw [← map_mul, ← map_one ρ]
      congr 1
      exact Subtype.ext (mul_inv_cancel₀ hb0)
    exact left_ne_zero_of_mul_eq_one h2
  obtain ⟨n, c, f, hgen⟩ := LT.gen (ρ ⟨b, hAR b.2⟩)⁻¹
  choose y hy using fun i => (hLTr (LT.incl (f i))).mp ⟨f i, rfl⟩
  set b' : K := ∑ i, algebraMap g.Eb K (c i) * L.incl (y i : L.FormField) with hb'
  have hb'S : b' ∈ L.baseChangeSubalgebra (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :=
    sum_mem fun i _ => mul_mem (algebraMap_mem_baseChangeSubalgebra_restrict_localizationAt L hc (c i)) (L.inclusion_mem_baseChangeSubalgebra _ (y i).2)
  have he : (⟨b', hSR hb'S⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ∑ i, (⟨_, hc (c i)⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) * L.restrictSubalgebraHom _ (y i) :=
    Subtype.ext (by push_cast; rfl)
  have hρb' : ρ ⟨b', hSR hb'S⟩ = (ρ ⟨b, hAR b.2⟩)⁻¹ := by
    rw [he, map_sum, hgen]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (exists_algebraMap_mem_localizationAt_map_eq hp ρ hρ (c i)).2, hy]
  have hxS : (b : K) * b' - 1 ∈ L.baseChangeSubalgebra (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :=
    sub_mem (mul_mem (hAS b.2) hb'S) (one_mem _)
  have hx0 : ρ ⟨(b : K) * b' - 1, hSR hxS⟩ = 0 := by
    have : (⟨(b : K) * b' - 1, hSR hxS⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ⟨b, hAR b.2⟩ * ⟨b', hSR hb'S⟩ - 1 :=
      Subtype.ext rfl
    rw [this, map_sub, map_mul, map_one, hρb', mul_inv_cancel₀ hρb, sub_self]
  obtain ⟨m, e, z, he1, hz0, hxz⟩ := exists_sum_eq_of_residue_eq_zero L LT hLTE ρ hLTr _ hxS (hSR hxS) hx0
  have hzu : ∀ j, ¬ IsUnit (z j) := fun j hu => (hu.map (levelToQuotientField L ρ)).ne_zero (hz0 j)
  obtain ⟨v, hv, huv⟩ := exists_inv_one_add_sum_mem_baseChangeSubalgebra L hp hc e he1 z hzu
  rw [← hxz] at huv
  have h1 : (b : K) * (b' * v) = 1 := by rw [← huv]; ring
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact mul_mem hb'S hv

end

theorem formOfHorizontalLocalization : FormOfHorizontalLocalization.{u} := by
  intro kk _ g K _ _ L₀ A p hFG hp hU
  obtain ⟨TargetResidueField, _, _, ρ, hρ⟩ := exists_surjective_residueField_of_isUnitIn_uniformizer hp hU
  obtain ⟨La, hLa0, hchA, -⟩ := exists_le_isChartDefinedOverForm_and_mem_range fieldFormsDirected L₀ A hFG 0
  obtain ⟨L₁, hL₁a, hQ⟩ := fieldFormOfResidueQuotient kk g K TargetResidueField La A p hFG hp ρ hρ
  refine ⟨L₁, hLa0.trans hL₁a, fun L hL => ?_⟩
  have hch : IsChartDefinedOverForm L A := (hasFormMonotone kk g K La L (hL₁a.trans hL)).1 A hchA
  obtain ⟨LT, hLTE, -, hLTr⟩ := hQ L hL
  have hAR : A ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hAS : A ≤ L.baseChangeSubalgebra (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
    have h1 : A ≤ L.baseChangeSubalgebra (L.restrictSubalgebra A) := le_of_eq hch
    refine h1.trans (Algebra.adjoin_mono (Set.image_mono fun y hy => ?_))
    exact hAR hy
  refine ⟨le_antisymm ?_ (L.baseChangeSubalgebra_restrictSubalgebra_le _), restrictSubalgebra_localizationAt_eq L hch hp⟩
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hAS hx
  · exact inv_mem_baseChangeSubalgebra_restrict_localizationAt L hch LT hLTE hp ρ hρ hLTr b hb

end Desingularization.SemistableReduction.LevelIdeals
