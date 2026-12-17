import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.MatchedSemistableRefinement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.ResidueFunctionField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isUnitIn_comapSubalgebra_of_integer_iff (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (x : L.formField) :
    Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) x ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (map_ne_zero L.incl).2 h2, ?_⟩
    rw [← map_inv₀]; exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (map_ne_zero L.incl).1 h2, ?_⟩
    show L.incl x⁻¹ ∈ R
    rw [map_inv₀]; exact h3

theorem mem_nonUnits_comapSubalgebra_iff (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (x : L.formField) :
    x ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) ↔ L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R :=
  ⟨fun h => ⟨h.1, fun hu => h.2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_integer_iff L R x).2 hu)⟩,
    fun h => ⟨h.1, fun hu => h.2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_integer_iff L R x).1 hu)⟩⟩

theorem isUnitIn_formUniformizer_of_isUnitIn_uniformizer (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K}
    (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π)) :
    Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) L.formUniformizer := by
  have hconst := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_of_isUnitIn_uniformizer R hU
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_integer_iff, L.embedding_formUniformizer_eq_uniformizer]
  exact ⟨hconst _, (map_ne_zero _).2 L.ne, by rw [← map_inv₀]; exact hconst _⟩

def ResidueMapsCompatible {ResField : Type u} [Field ResField] [Algebra g.Eb ResField] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g ResField)
    {ξ : Subalgebra g.vE.integer K}
    (ρ : ξ →ₐ[g.vE.integer] ResField) (ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField) : Prop :=
  ∀ x, LT.incl (ρs x) = ρ (L.comapSubalgebraHom ξ x)

theorem exists_isResidueMap_residueMapsCompatible {ResField : Type u} [Field ResField] [Algebra g.Eb ResField] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g ResField)
    {ξ : Subalgebra g.vE.integer K}
    (ρ : ξ →ₐ[g.vE.integer] ResField) (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ) (hmat : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsMatchedLevel L LT ρ) :
    ∃ ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField, Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap (L.comapSubalgebra ξ) ρs ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT ρ ρs := by
  classical
  have hex : ∀ x : L.comapSubalgebra ξ, ∃ z : LT.formField, LT.incl z = ρ (L.comapSubalgebraHom ξ x) :=
    fun x => (hmat.2.2 _).2 ⟨x, rfl⟩
  choose f hf using hex
  have inj := LT.incl.injective
  have hcomm : ∀ c : kk, f (algebraMap kk (L.comapSubalgebra ξ) c) = algebraMap kk LT.formField c := fun c => inj (by
    rw [hf, LT.compat]
    have h1 : L.comapSubalgebraHom ξ (algebraMap kk (L.comapSubalgebra ξ) c) =
        algebraMap g.vE.integer ξ (⟨algebraMap kk g.Eb c, g.valuation_algebraMap_le_one c⟩ : g.vE.integer) :=
      Subtype.ext (L.compat c)
    rw [h1, ρ.commutes]; rfl)
  have hρadd (a b : ξ) : ρ (a + b) = ρ a + ρ b := ρ.toRingHom.map_add a b
  let ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField :=
    { toFun := f
      map_one' := inj (by rw [hf, map_one, map_one, map_one])
      map_mul' := fun x y => inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj (by rw [hf, map_zero, map_zero, map_zero])
      map_add' := fun x y => inj (by simp only [hf, RingHom.map_add, hρadd])
      commutes' := hcomm }
  refine ⟨ρs, ⟨fun z => ?_, fun x => ?_⟩, hf⟩
  · obtain ⟨y, hy⟩ := (hmat.2.2 (LT.incl z)).1 ⟨z, rfl⟩
    exact ⟨y, inj ((hf y).trans hy)⟩
  · have h1 : ρs x = 0 ↔ ρ (L.comapSubalgebraHom ξ x) = 0 := by
      rw [← hf x]; exact (map_eq_zero LT.incl).symm
    rw [h1, hρ.2, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_integer_iff]; rfl

theorem apply_formUniformizer_of_residueMapsCompatible {ResField : Type u} [Field ResField] [Algebra g.Eb ResField] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g ResField)
    {ξ : Subalgebra g.vE.integer K}
    (ρ : ξ →ₐ[g.vE.integer] ResField) (hmat : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsMatchedLevel L LT ρ) (ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField)
    (ht : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT ρ ρs) (h : L.formUniformizer ∈ L.comapSubalgebra ξ) :
    ρs ⟨L.formUniformizer, h⟩ = LT.formUniformizer := by
  apply LT.incl.injective
  rw [ht, LT.embedding_formUniformizer_eq_uniformizer, hmat.2.1]
  have h1 : L.comapSubalgebraHom ξ ⟨L.formUniformizer, h⟩ =
      algebraMap g.vE.integer ξ (⟨L.ϖ, L.lt.le⟩ : g.vE.integer) := Subtype.ext L.embedding_formUniformizer_eq_uniformizer
  rw [h1, ρ.commutes]; rfl

theorem preservesCoeffs_nonUnits_comapSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {ξ : Subalgebra g.vE.integer K} {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K}
    {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField}
    (hd : Desingularization.SemistableReduction.LevelSubrings.IsLevelFormPresentation L p p') (h : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ, ∀ d, coeff d (p.τ f) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) :
    Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p'.τ (Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra ξ)) := by
  obtain ⟨e, -, -, H⟩ := hd
  intro y hy d
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff, H]
  exact h _ ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff L ξ y).1 hy) _
end

section
variable {kk K : Type u} [Field kk] [Field K] [Algebra kk K]
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels

theorem isPrincipalAt_of_one_mem {J : Desingularization.LogRegularModels.IdealSheaf kk K} {R : Subalgebra kk K} (hsub : J R ⊆ R)
    (hspan : Desingularization.LogRegularModels.spanIn R (J R) = J R) (h1 : (1 : K) ∈ J R) :
    Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R := by
  refine ⟨1, Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
  · exact Submodule.mem_span_singleton.2 ⟨⟨x, hsub hx⟩, by rw [Subalgebra.smul_def]; simp⟩
  · rw [← hspan]
    exact (Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span h1)) :
      Submodule.span R {(1 : K)} ≤ Submodule.span R (J R)) hx

theorem isSemistableAt_of_isUnitIn_of_logCoordinates {T : Subalgebra kk K} {ϖ : K} (hU : Desingularization.LogRegularModels.IsUnitIn T ϖ) (C : Desingularization.LogRegularModels.LogCoordinates T (Desingularization.LogRegularModels.spanIn T {ϖ}))
    (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) :
    Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt ϖ T := by
  classical
  have hr : C.r = 0 := by
    by_contra h0
    have hr' : 0 < C.r := Nat.pos_of_ne_zero h0
    obtain ⟨a0, ha0Q, hgen, hrad⟩ := C.bdry
    have h1 : (1 : K) ∈ Desingularization.LogRegularModels.radical T (Desingularization.LogRegularModels.spanIn T {ϖ}) := by
      refine ⟨T.one_mem, 1, ?_⟩
      rw [pow_one]
      apply Submodule.subset_span
      show (1 : K) ∈ (Submodule.span T {ϖ} : Set K)
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨ϖ⁻¹, hU.2.2⟩, by rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hU.2.1⟩
    rw [hrad] at h1
    obtain ⟨-, n, hn⟩ := h1
    rw [one_pow] at hn
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
    have ha0 : a0 = 0 := by
      by_contra hne
      have hmem : ((∏ i, C.e i ^ a0 i : Kˣ) : K) ∈ Desingularization.LogRegularModels.nonUnits T := by
        rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a0, ha0Q, hne, rfl⟩)
      apply hmem.2
      refine ⟨hmem.1, Units.ne_zero _, ?_⟩
      have : ((∏ i, C.e i ^ a0 i : Kˣ) : K)⁻¹ = c := by
        rw [Subalgebra.smul_def] at hc; exact (eq_inv_of_mul_eq_one_left hc).symm
      rw [this]; exact c.2
    have hd : (Pi.single (⟨0, hr'⟩ : Fin C.r) (1 : ℤ)) ∈ C.Q := (hQ _).2 fun j => by
      by_cases h : j = ⟨0, hr'⟩
      · rw [h]; simp
      · simp [h]
    obtain ⟨k, hk⟩ := hgen _ hd
    rw [ha0, smul_zero, zero_sub] at hk
    have := (hQ _).1 hk ⟨0, hr'⟩
    simp at this
  refine ⟨C, hQ, ?_⟩
  haveI : IsEmpty (Fin C.r) := by rw [hr]; infer_instance
  simpa using hU
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
