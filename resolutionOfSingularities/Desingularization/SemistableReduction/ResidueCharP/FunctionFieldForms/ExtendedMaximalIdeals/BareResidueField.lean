import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ResidueQuotientFieldForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HasFormMonotone
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.SumRefinement
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ExtendedMaximalIdeal
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem subalgebra_isUnit_iff {F₀ K' : Type*} [CommRing F₀] [Field K'] [Algebra F₀ K'] (R : Subalgebra F₀ K') (x : R) :
    IsUnit x ↔ (x : K') ≠ 0 ∧ (x : K')⁻¹ ∈ R := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
    have h1 : (x : K') * (y : K') = 1 := congrArg Subtype.val hy
    have h2 : (y : K') = (x : K')⁻¹ := eq_inv_of_mul_eq_one_right h1
    exact ⟨left_ne_zero_of_mul_eq_one h1, h2 ▸ y.2⟩
  · rintro ⟨h0, hi⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

def BareResidueField (R : Type u) [CommRing R] [IsLocalRing R] : Type u := IsLocalRing.ResidueField R

noncomputable instance instFieldBareResidueField (R : Type u) [CommRing R] [IsLocalRing R] : Field (BareResidueField R) :=
  inferInstanceAs (Field (IsLocalRing.ResidueField R))

noncomputable def bareResidue (R : Type u) [CommRing R] [IsLocalRing R] : R →+* BareResidueField R := IsLocalRing.residue R

theorem bareResidue_surjective (R : Type u) [CommRing R] [IsLocalRing R] : Function.Surjective (bareResidue R) :=
  IsLocalRing.residue_surjective

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable {A : Subalgebra g.vE.integer K} {p : Ideal A}

theorem isLocalRing_localizationAt (hp : p.IsPrime) : IsLocalRing (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  have ha' : (a : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
    ⟨a.2, fun hu => ha ((subalgebra_isUnit_iff _ a).mpr ⟨hu.2.1, hu.2.2⟩)⟩
  have hb' : (b : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
    ⟨b.2, fun hu => hb ((subalgebra_isUnit_iff _ b).mpr ⟨hu.2.1, hu.2.2⟩)⟩
  have h := add_mem_nonunitsIn_localizationAt_rankOneBase hp ha' hb'
  intro hu
  obtain ⟨h0, hi⟩ := (subalgebra_isUnit_iff _ (a + b)).mp hu
  exact h.2 ⟨h.1, h0, hi⟩

theorem isLocalRing_restrictSubalgebra_localizationAt (L : FunctionFieldForm g K) (hp : p.IsPrime) : IsLocalRing (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
  have key : ∀ a : L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), a ∈ nonunits _ →
      L.incl (a : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
    intro a ha
    refine ⟨a.2, fun hu => ha ((subalgebra_isUnit_iff _ a).mpr ⟨fun h0 => hu.2.1 (by rw [h0, map_zero]), ?_⟩)⟩
    show L.incl (a : L.FormField)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
    rw [map_inv₀]; exact hu.2.2
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  have h := add_mem_nonunitsIn_localizationAt_rankOneBase hp (key a ha) (key b hb)
  intro hu
  obtain ⟨h0, hi⟩ := (subalgebra_isUnit_iff _ (a + b)).mp hu
  refine h.2 ⟨h.1, ?_, ?_⟩
  · rw [← map_add]; exact (map_ne_zero L.incl).mpr h0
  · rw [← map_add, ← map_inv₀]; exact hi

theorem algebraMap_mem_subalgebra_of_isUnitIn_uniformizer (R : Subalgebra g.vE.integer K) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π)) (c : g.Eb) :
    algebraMap g.Eb K c ∈ R := by
  by_cases h0 : c = 0
  · rw [h0, map_zero]; exact R.zero_mem
  have hv0 : g.vE c ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (pos_iff_ne_zero.mpr hv0)) g.π_lt
  have hc : g.vE (c * g.π ^ n) ≤ 1 := by
    rw [map_mul, map_pow]
    calc g.vE c * g.vE g.π ^ n ≤ g.vE c * (g.vE c)⁻¹ := mul_le_mul_of_nonneg_left hn.le zero_le'
      _ = 1 := mul_inv_cancel₀ hv0
  have he : algebraMap g.Eb K c = algebraMap g.Eb K (c * g.π ^ n) * (algebraMap g.Eb K g.π)⁻¹ ^ n := by
    rw [map_mul, map_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hU.2.1, one_pow, mul_one]
  rw [he]
  exact R.mul_mem (R.algebraMap_mem (⟨_, hc⟩ : g.vE.integer)) (pow_mem hU.2.2 n)

theorem exists_surjective_residueField_of_isUnitIn_uniformizer (hp : p.IsPrime) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (algebraMap g.Eb K g.π)) :
    ∃ (TargetResidueField : Type u) (_ : Field TargetResidueField) (_ : Algebra g.Eb TargetResidueField) (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] TargetResidueField),
      Function.Surjective ρ := by
  haveI := isLocalRing_localizationAt hp
  let cR : g.Eb →+* Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
    (algebraMap g.Eb K).codRestrict (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (algebraMap_mem_subalgebra_of_isUnitIn_uniformizer _ hU)
  let iA : Algebra g.Eb (BareResidueField (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := ((bareResidue _).comp cR).toAlgebra
  exact ⟨BareResidueField (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), inferInstance, iA,
    { (bareResidue (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) with commutes' := fun c => rfl }, bareResidue_surjective _⟩

set_option maxHeartbeats 2000000 in
theorem exists_inv_one_add_sum_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (hp : p.IsPrime) (hc : ∀ c : g.Eb, algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
    {m : ℕ} (e : Fin m → g.Eb) (he : ∀ j, g.vE (e j) ≤ 1) (z : Fin m → L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))
    (hz : ∀ j, ¬ IsUnit (z j)) :
    ∃ v ∈ L.baseChangeSubalgebra (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)),
      (1 + ∑ j, algebraMap g.Eb K (e j) * L.incl (z j : L.FormField)) * v = 1 := by
  let R := L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
  letI : IsLocalRing R := isLocalRing_restrictSubalgebra_localizationAt (A := A) (p := p) L hp
  letI : CommRing R := R.toCommRing
  letI : Algebra R K :=
    (L.incl.comp R.val.toRingHom).toAlgebra
  letI : IsScalarTower R R K := IsScalarTower.left R
  have hsm : ∀ (r : L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (x : K), r • x = L.incl (r : L.FormField) * x := fun r x => by
    rw [Algebra.smul_def]; rfl
  let f₀ : g.E₀ →+* L.incl.fieldRange :=
    ((algebraMap g.Eb K).comp (algebraMap g.E₀ g.Eb)).codRestrict L.incl.fieldRange
      (fun x => by obtain ⟨y, hy⟩ := L.exists_inclusion_eq_algebraMap_of_mem_subfield x (L.le x.2); exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩)
  let f₁ : g.E₀ →+* L.FormField := (L.incl.rangeRestrictFieldEquiv.symm : L.incl.fieldRange →+* L.FormField).comp f₀
  have hf₁ : ∀ x : g.E₀, L.incl (f₁ x) = algebraMap g.Eb K x := fun x =>
    congrArg Subtype.val (L.incl.rangeRestrictFieldEquiv.apply_symm_apply (f₀ x))
  let ι₀ : g.E₀ →+* L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := f₁.codRestrict R
    (fun x => show L.incl (f₁ x) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p by rw [hf₁]; exact hc _)
  have hint : ∀ x ∈ Set.range (fun j => algebraMap g.Eb K (e j)),
      IsIntegral R x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨P, hPm, hP⟩ := (g.isAlgebraic_discreteSubfield (e j)).isIntegral
    refine ⟨P.map ι₀, hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap R K).comp ι₀ =
        (algebraMap g.Eb K).comp (algebraMap g.E₀ g.Eb) :=
      RingHom.ext fun x => hf₁ x
    rw [hcomp, ← Polynomial.hom_eval₂, hP, map_zero]
  set T : Subalgebra R K :=
    Algebra.adjoin R (Set.range fun j => algebraMap g.Eb K (e j)) with hT
  have hfg : (Subalgebra.toSubmodule T).FG := fg_adjoin_of_finite (Set.finite_range _) hint
  set mm : K := ∑ j, algebraMap g.Eb K (e j) * L.incl (z j : L.FormField) with hmm
  let mT : Submodule R K :=
    SMul.smul (M := Submodule R R) (α := Submodule R K) (IsLocalRing.maximalIdeal R) (Subalgebra.toSubmodule T)
  let μ : K →ₗ[R] K :=
    { toFun := fun x => (1 + mm) * x
      map_add' := mul_add _
      map_smul' := fun r x => by
        change (1 + mm) * (r • x) = r • ((1 + mm) * x)
        rw [hsm, hsm]
        ring }
  have hNN : Subalgebra.toSubmodule T ≤
      (Subalgebra.toSubmodule T).map μ ⊔
        mT := by
    intro x hx
    have hx' : x ∈ T := hx
    have h1 : (1 + mm) * x ∈
        (Subalgebra.toSubmodule T).map μ :=
      Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    have h2 : mm * x ∈ mT := by
      rw [hmm, Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      have h3 : algebraMap g.Eb K (e j) * L.incl (z j : L.FormField) * x = (z j) • (algebraMap g.Eb K (e j) * x) := by
        rw [hsm]; ring
      rw [h3]
      exact Submodule.smul_mem_smul (I := IsLocalRing.maximalIdeal R) (N := Subalgebra.toSubmodule T)
        ((IsLocalRing.mem_maximalIdeal _).mpr (hz j))
        (T.mul_mem (Algebra.subset_adjoin ⟨j, rfl⟩) hx')
    have h4 : x = (1 + mm) * x + -(mm * x) := by ring
    rw [h4]
    exact Submodule.add_mem_sup h1 (Submodule.neg_mem _ h2)
  have hle := Submodule.le_of_le_smul_of_le_jacobson_bot hfg (IsLocalRing.maximalIdeal_le_jacobson ⊥) hNN
  obtain ⟨v, hv, huv⟩ :=
    Submodule.mem_map.mp (hle (show (1 : K) ∈ Subalgebra.toSubmodule T from T.one_mem))
  refine ⟨v, ?_, huv⟩
  have hTS : ∀ v ∈ T, v ∈ L.baseChangeSubalgebra R := by
    intro v hv
    induction hv using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact L.algebraMap_mem_baseChangeSubalgebra _ (he j)
    | algebraMap r => exact L.inclusion_mem_baseChangeSubalgebra _ r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  exact hTS v hv

end
end Desingularization.SemistableReduction.LevelIdeals
