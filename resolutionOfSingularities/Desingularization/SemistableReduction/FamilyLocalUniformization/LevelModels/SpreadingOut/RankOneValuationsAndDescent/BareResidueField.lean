import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormOfResidueField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.DefinedOverMonotone
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EquationalFlatness
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExtendedMaximalIdeal
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NonunitsInLocalization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem isUnit_iff_ne_zero_and_inv_mem {F₀ K' : Type*} [CommRing F₀] [Field K'] [Algebra F₀ K'] (R : Subalgebra F₀ K') (x : R) :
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

noncomputable instance instFieldBareResidueField (R : Type u) [CommRing R] [IsLocalRing R] : Field (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BareResidueField R) :=
  inferInstanceAs (Field (IsLocalRing.ResidueField R))

noncomputable def bareResidue (R : Type u) [CommRing R] [IsLocalRing R] : R →+* Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BareResidueField R := IsLocalRing.residue R

theorem bareResidue_surjective (R : Type u) [CommRing R] [IsLocalRing R] : Function.Surjective (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.bareResidue R) :=
  IsLocalRing.residue_surjective

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable {A : Subalgebra g.vE.integer K} {p : Ideal A}

theorem isLocalRing_localizationAt (hp : p.IsPrime) : IsLocalRing (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  have ha' : (a : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
    ⟨a.2, fun hu => ha ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ a).mpr ⟨hu.2.1, hu.2.2⟩)⟩
  have hb' : (b : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
    ⟨b.2, fun hu => hb ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ b).mpr ⟨hu.2.1, hu.2.2⟩)⟩
  have h := _root_.Desingularization.SemistableReduction.LevelSubrings.add_mem_nonunitsIn_localizationAt hp ha' hb'
  intro hu
  obtain ⟨h0, hi⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ (a + b)).mp hu
  exact h.2 ⟨h.1, h0, hi⟩

theorem isLocalRing_comapSubalgebra_localizationAt (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hp : p.IsPrime) : IsLocalRing (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
  have key : ∀ a : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), a ∈ nonunits _ →
      L.incl (a : L.formField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
    intro a ha
    refine ⟨a.2, fun hu => ha ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ a).mpr ⟨fun h0 => hu.2.1 (by rw [h0, map_zero]), ?_⟩)⟩
    show L.incl (a : L.formField)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
    rw [map_inv₀]; exact hu.2.2
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  have h := _root_.Desingularization.SemistableReduction.LevelSubrings.add_mem_nonunitsIn_localizationAt hp (key a ha) (key b hb)
  intro hu
  obtain ⟨h0, hi⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ (a + b)).mp hu
  refine h.2 ⟨h.1, ?_, ?_⟩
  · rw [← map_add]; exact (map_ne_zero L.incl).mpr h0
  · rw [← map_add, ← map_inv₀]; exact hi

theorem algebraMap_mem_of_isUnitIn_uniformizer (R : Subalgebra g.vE.integer K) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π)) (c : g.Eb) :
    algebraMap g.Eb K c ∈ R := by
  by_cases h0 : c = 0
  · rw [h0, map_zero]; exact R.zero_mem
  have hv0 : g.vE c ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (pos_iff_ne_zero.mpr hv0)) g.π_lt
  have hc : g.vE (c * g.π ^ n) ≤ 1 := by
    rw [map_mul, map_pow]
    calc g.vE c * g.vE g.π ^ n ≤ g.vE c * (g.vE c)⁻¹ := mul_le_mul_of_nonneg_left hn.le zero_le'
      _ = 1 := mul_inv_cancel₀ hv0
  have he : algebraMap g.Eb K c =
      algebraMap g.Eb K (c * g.π ^ n) * (algebraMap g.Eb K g.π)⁻¹ ^ n := by
    rw [map_mul, map_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hU.2.1, one_pow, mul_one]
  rw [he]
  exact R.mul_mem (R.algebraMap_mem (⟨_, hc⟩ : g.vE.integer)) (pow_mem hU.2.2 n)

theorem exists_surjective_algHom_field_of_isUnitIn_uniformizer (hp : p.IsPrime) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (algebraMap g.Eb K g.π)) :
    ∃ (ResField : Type u) (_ : Field ResField) (_ : Algebra g.Eb ResField) (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] ResField),
      Function.Surjective ρ := by
  haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_localizationAt hp
  let cR : g.Eb →+* Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
    (algebraMap g.Eb K).codRestrict (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_of_isUnitIn_uniformizer _ hU)
  let iA : Algebra g.Eb (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BareResidueField (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.bareResidue _).comp cR).toAlgebra
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BareResidueField (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), inferInstance, iA,
    { (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.bareResidue (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) with commutes' := fun c => rfl }, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.bareResidue_surjective _⟩

theorem exists_mul_one_add_sum_eq_one (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hp : p.IsPrime) (hc : ∀ c : g.Eb, algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
    {m : ℕ} (e : Fin m → g.Eb) (he : ∀ j, g.vE (e j) ≤ 1) (z : Fin m → L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))
    (hz : ∀ j, ¬ IsUnit (z j)) :
    ∃ v ∈ L.baseChangeSubalgebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)),
      (1 + ∑ j, algebraMap g.Eb K (e j) * L.incl (z j : L.formField)) * v = 1 := by
  haveI := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_comapSubalgebra_localizationAt (A := A) (p := p) L hp
  letI : Algebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) K :=
    (L.incl.comp (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)).val.toRingHom).toAlgebra
  have hsm : ∀ (r : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (x : K), r • x = L.incl (r : L.formField) * x := fun r x => by
    rw [Algebra.smul_def]; rfl
  let f₀ : g.E₀ →+* L.incl.fieldRange :=
    ((algebraMap g.Eb K).comp (algebraMap g.E₀ g.Eb)).codRestrict L.incl.fieldRange
      (fun x => by obtain ⟨y, hy⟩ := L.base x (L.le x.2); exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩)
  let f₁ : g.E₀ →+* L.formField := (L.incl.rangeRestrictFieldEquiv.symm : L.incl.fieldRange →+* L.formField).comp f₀
  have hf₁ : ∀ x : g.E₀, L.incl (f₁ x) = algebraMap g.Eb K x := fun x =>
    congrArg Subtype.val (L.incl.rangeRestrictFieldEquiv.apply_symm_apply (f₀ x))
  let ι₀ : g.E₀ →+* L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := f₁.codRestrict (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p))
    (fun x => show L.incl (f₁ x) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p by rw [hf₁]; exact hc _)
  have hint : ∀ x ∈ Set.range (fun j => algebraMap g.Eb K (e j)),
      IsIntegral (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨P, hPm, hP⟩ := (g.algc (e j)).isIntegral
    refine ⟨P.map ι₀, hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) K).comp ι₀ =
        (algebraMap g.Eb K).comp (algebraMap g.E₀ g.Eb) :=
      RingHom.ext fun x => hf₁ x
    rw [hcomp, ← Polynomial.hom_eval₂, hP, map_zero]
  set T : Subalgebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) K :=
    Algebra.adjoin (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (Set.range fun j => algebraMap g.Eb K (e j)) with hT
  have hfg : (Subalgebra.toSubmodule T).FG := fg_adjoin_of_finite (Set.finite_range _) hint
  set mm : K := ∑ j, algebraMap g.Eb K (e j) * L.incl (z j : L.formField) with hmm
  have hNN : Subalgebra.toSubmodule T ≤
      (Subalgebra.toSubmodule T).map (LinearMap.mulLeft (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (1 + mm)) ⊔
        IsLocalRing.maximalIdeal (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) • Subalgebra.toSubmodule T := by
    intro x hx
    have hx' : x ∈ T := hx
    have h1 : (1 + mm) * x ∈
        (Subalgebra.toSubmodule T).map (LinearMap.mulLeft (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) (1 + mm)) :=
      Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    have h2 : mm * x ∈ IsLocalRing.maximalIdeal (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) • Subalgebra.toSubmodule T := by
      rw [hmm, Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      have h3 : algebraMap g.Eb K (e j) * L.incl (z j : L.formField) * x =
          (z j) • (algebraMap g.Eb K (e j) * x) := by
        rw [hsm]; ring
      rw [h3]
      exact Submodule.smul_mem_smul ((IsLocalRing.mem_maximalIdeal _).mpr (hz j))
        (T.mul_mem (Algebra.subset_adjoin ⟨j, rfl⟩) hx')
    have h4 : x = (1 + mm) * x + -(mm * x) := by ring
    rw [h4]
    exact Submodule.add_mem_sup h1 (Submodule.neg_mem _ h2)
  have hle := Submodule.le_of_le_smul_of_le_jacobson_bot hfg (IsLocalRing.maximalIdeal_le_jacobson ⊥) hNN
  obtain ⟨v, hv, huv⟩ := Submodule.mem_map.mp (hle (show (1 : K) ∈ Subalgebra.toSubmodule T from T.one_mem))
  refine ⟨v, ?_, huv⟩
  have hTS : ∀ v ∈ T, v ∈ L.baseChangeSubalgebra (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
    intro v hv
    induction hv using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact L.algebraMap_mem_baseChangeSubalgebra _ (he j)
    | algebraMap r => exact L.embedding_mem_baseChangeSubalgebra _ r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  exact hTS v hv

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
