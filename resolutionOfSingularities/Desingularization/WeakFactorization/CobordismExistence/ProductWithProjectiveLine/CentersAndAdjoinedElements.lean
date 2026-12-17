import Desingularization.WeakFactorization.CobordismExistence.TorusStableChainsAndFrames
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.SeriesFamilies.AdjoinVarsPolynomial
import Desingularization.SemistableReduction.SeriesFamilies.CubeChartRadicals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private theorem isUnitIn_iff' {F : Type u} [Field F] [Algebra k F] {R : Subalgebra k F} {x : F} :
    _root_.Desingularization.LogRegularModels.IsUnitIn R x ↔ x ∈ R ∧ x ≠ 0 ∧ x⁻¹ ∈ R := Iff.rfl

private theorem mem_nonUnits_iff' {F : Type u} [Field F] [Algebra k F] {R : Subalgebra k F} {x : F} :
    x ∈ _root_.Desingularization.LogRegularModels.nonUnits R ↔
      x ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x := Iff.rfl

private theorem dominates_iff' {F : Type u} [Field F] [Algebra k F] {R' R : Subalgebra k F} :
    _root_.Desingularization.LogRegularModels.Dominates R' R ↔
      R ≤ R' ∧ _root_.Desingularization.LogRegularModels.nonUnits R ⊆ _root_.Desingularization.LogRegularModels.nonUnits R' := Iff.rfl

private theorem liesOver_iff' (i : K →ₐ[k] L) {R' : Subalgebra k L} {R : Subalgebra k K} :
    _root_.Desingularization.WeakFactorization.BirationalCobordism.LiesOver i R' R ↔
      _root_.Desingularization.LogRegularModels.Dominates R' (R.map i) := Iff.rfl

theorem map_mem_map_iff (i : K →ₐ[k] L) {R : Subalgebra k K} {r : K} : i r ∈ R.map i ↔ r ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, hyr⟩
    rwa [(i : K →+* L).injective hyr] at hy
  · intro h
    exact ⟨r, h, rfl⟩

theorem isUnitIn_map_iff (i : K →ₐ[k] L) {R : Subalgebra k K} {r : K} : _root_.Desingularization.LogRegularModels.IsUnitIn (R.map i) (i r) ↔ _root_.Desingularization.LogRegularModels.IsUnitIn R r := by
  rw [isUnitIn_iff', isUnitIn_iff', ← map_inv₀ i r, map_mem_map_iff, map_mem_map_iff, ne_eq, ne_eq,
    map_eq_zero]

theorem isUnitIn_comap_iff (i : K →ₐ[k] L) {T : Subalgebra k L} {x : K} : _root_.Desingularization.LogRegularModels.IsUnitIn (T.comap i) x ↔ _root_.Desingularization.LogRegularModels.IsUnitIn T (i x) := by
  rw [isUnitIn_iff', isUnitIn_iff', Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, ne_eq, ne_eq,
    map_eq_zero]

theorem over_iff_dominates_comap (i : K →ₐ[k] L) {R' : Subalgebra k L} {R : Subalgebra k K} :
    LiesOver i R' R ↔ _root_.Desingularization.LogRegularModels.Dominates (R'.comap i) R := by
  rw [liesOver_iff', dominates_iff', dominates_iff', Subalgebra.map_le]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx => ?_⟩
    rw [mem_nonUnits_iff'] at hx
    have hxn : i x ∈ _root_.Desingularization.LogRegularModels.nonUnits (R.map i) :=
      mem_nonUnits_iff'.2 ⟨Subalgebra.mem_map.2 ⟨x, hx.1, rfl⟩, fun hu => hx.2 ((isUnitIn_map_iff i).1 hu)⟩
    obtain ⟨a, b⟩ := mem_nonUnits_iff'.1 (h2 hxn)
    exact mem_nonUnits_iff'.2 ⟨(Subalgebra.mem_comap _ _ _).2 a, fun hu => b ((isUnitIn_comap_iff i).1 hu)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => ?_⟩
    rw [mem_nonUnits_iff'] at hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy.1
    have hxn : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R :=
      mem_nonUnits_iff'.2 ⟨hx, fun hu => hy.2 ((isUnitIn_map_iff i).2 hu)⟩
    obtain ⟨a, b⟩ := mem_nonUnits_iff'.1 (h2 hxn)
    exact mem_nonUnits_iff'.2 ⟨(Subalgebra.mem_comap _ _ _).1 a, fun hu => b ((isUnitIn_comap_iff i).2 hu)⟩

private theorem isUnit_subring_iff' {F : Type u} [Field F] {S : Subring F} (a : S) :
    IsUnit a ↔ (a : F) ≠ 0 ∧ (a : F)⁻¹ ∈ S := by
  constructor
  · rintro ⟨w, rfl⟩
    have h : ((w : S) : F) * (((w⁻¹ : Sˣ) : S) : F) = 1 := by
      exact_mod_cast congrArg (fun z : S => (z : F)) w.mul_inv
    refine ⟨left_ne_zero_of_mul_eq_one h, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h]
    exact ((w⁻¹ : Sˣ) : S).2
  · rintro ⟨hne, hinv⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [hne])⟩

private theorem isLocalRing_toSubring' {R' : Subalgebra k L}
    (h : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') : IsLocalRing R'.toSubring := by
  have : Nontrivial R'.toSubring := ⟨⟨0, 1, fun h0 => zero_ne_one (congrArg Subtype.val h0)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases h a.1 a.2 with h1 | h1
  · left
    obtain ⟨-, h2, h3⟩ := isUnitIn_iff'.1 h1
    exact (isUnit_subring_iff' a).2 ⟨h2, h3⟩
  · right
    obtain ⟨-, h2, h3⟩ := isUnitIn_iff'.1 h1
    refine (isUnit_subring_iff' (1 - a)).2 ?_
    push_cast
    exact ⟨h2, h3⟩

theorem eq_of_over_of_over (i : K →ₐ[k] L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {R' : Subalgebra k L} (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R')
    {R₁ R₂ : Subalgebra k K} (h1 : R₁ ∈ Y) (h2 : R₂ ∈ Y) (o1 : LiesOver i R' R₁) (o2 : LiesOver i R' R₂) : R₁ = R₂ := by
  have := isLocalRing_toSubring' hR'
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk R'.toSubring)
  rw [LocalSubring.le_def] at hB
  obtain ⟨hle, hlocal⟩ := hB
  have hleB : ∀ y : L, y ∈ R' → y ∈ B := fun y hy => hle (Subalgebra.mem_toSubring.2 hy)
  let O : Subalgebra k K :=
    { carrier := {x | i x ∈ B}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *
        exact mul_mem ha hb
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact add_mem ha hb
      algebraMap_mem' := fun c => by
        simp only [Set.mem_ofPred_eq, AlgHom.commutes]
        exact hleB _ (R'.algebraMap_mem c) }
  have hmemO : ∀ x : K, x ∈ O ↔ i x ∈ B := fun x => Iff.rfl
  have hOval : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O := fun x => by
    rw [hmemO, hmemO, map_inv₀]
    exact B.mem_or_inv_mem (i x)
  have key : ∀ {R : Subalgebra k K}, _root_.Desingularization.WeakFactorization.BirationalCobordism.LiesOver i R' R →
      _root_.Desingularization.LogRegularModels.Dominates O R := by
    intro R o
    obtain ⟨o1, o2⟩ := dominates_iff'.1 ((liesOver_iff' i).1 o)
    refine dominates_iff'.2 ⟨fun x hx => (hmemO x).2 (hleB _ (o1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))), fun x hx => ?_⟩
    rw [mem_nonUnits_iff'] at hx ⊢
    have hxR' : i x ∈ R' := o1 (Subalgebra.mem_map.2 ⟨x, hx.1, rfl⟩)
    refine ⟨(hmemO x).2 (hleB _ hxR'), fun hu => ?_⟩
    obtain ⟨-, hne, hinv⟩ := isUnitIn_iff'.1 hu
    have hxn : i x ∈ _root_.Desingularization.LogRegularModels.nonUnits (R.map i) :=
      mem_nonUnits_iff'.2 ⟨Subalgebra.mem_map.2 ⟨x, hx.1, rfl⟩, fun h => hx.2 ((isUnitIn_map_iff i).1 h)⟩
    have hx' := mem_nonUnits_iff'.1 (o2 hxn)
    let y : R'.toSubring := ⟨i x, Subalgebra.mem_toSubring.2 hx'.1⟩
    have hyB : IsUnit (Subring.inclusion hle y) := by
      refine (isUnit_subring_iff' _).2 ⟨?_, ?_⟩
      · exact (map_ne_zero i).2 hne
      · have : (i x)⁻¹ ∈ B := by rw [← map_inv₀]; exact (hmemO _).1 hinv
        exact this
    have hy : IsUnit y := hlocal.map_nonunit _ hyB
    obtain ⟨h2, h3⟩ := (isUnit_subring_iff' y).1 hy
    exact hx'.2 (isUnitIn_iff'.2 ⟨hx'.1, h2, Subalgebra.mem_toSubring.1 h3⟩)
  obtain ⟨-, hsep⟩ := hY
  exact hsep R₁ h1 R₂ h2 O hOval (key o1) (key o2)

theorem exists_center_over (i : K →ₐ[k] L) {A : Subalgebra k K} {R' : Subalgebra k L} (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R')
    (hA : A.map i ≤ R') : ∃ R ∈ _root_.Desingularization.LogRegularModels.spec A, LiesOver i R' R := by
  have := isLocalRing_toSubring' hR'
  let φ : A →+* R'.toSubring :=
    ((i : K →+* L).comp (A.val : A →+* K)).codRestrict R'.toSubring
      (fun a => Subalgebra.mem_toSubring.2 (hA (Subalgebra.mem_map.2 ⟨a, a.2, rfl⟩)))
  have hφ : ∀ a : A, ((φ a : R'.toSubring) : L) = i a := fun a => rfl
  let p : Ideal A := (IsLocalRing.maximalIdeal R'.toSubring).comap φ
  have hp : p.IsPrime := Ideal.comap_isPrime φ _
  have hmemp : ∀ a : A, a ∉ p ↔ IsUnit (φ a) := fun a => by
    simp only [p, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  have hle : (_root_.Desingularization.LogRegularModels.localizationAt A p).map i ≤ R' := by
    rw [_root_.Desingularization.LogRegularModels.localizationAt.eq_1, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨y, hy | ⟨b, hb, rfl⟩, rfl⟩
    · exact hA (Subalgebra.mem_map.2 ⟨y, hy, rfl⟩)
    · rw [map_inv₀]
      have h3 := ((isUnit_subring_iff' (φ b)).1 ((hmemp b).1 hb)).2
      rw [hφ] at h3
      exact Subalgebra.mem_toSubring.1 h3
  refine ⟨_root_.Desingularization.LogRegularModels.localizationAt A p, ⟨p, hp, rfl⟩, ?_⟩
  refine (liesOver_iff' i).2 (dominates_iff'.2 ⟨hle, fun x hx => ?_⟩)
  rw [mem_nonUnits_iff'] at hx ⊢
  refine ⟨hle hx.1, fun hu => hx.2 ?_⟩
  obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx.1
  obtain ⟨b, c, hc, rfl⟩ := _root_.Desingularization.SemistableReduction.BallFamilies.LiftSeries.exists_eq_div_of_mem_localizationAt hp hy
  rw [isUnitIn_map_iff]
  obtain ⟨-, hune, huinv⟩ := isUnitIn_iff'.1 hu
  have hcU := (isUnit_subring_iff' (φ c)).1 ((hmemp c).1 hc)
  rw [hφ] at hcU
  have hc0 : (c : K) ≠ 0 := fun h0 => hcU.1 (by rw [h0, map_zero])
  have hbeq : i (b : K) = i ((b : K) / (c : K)) * i (c : K) := by
    rw [← map_mul, div_mul_cancel₀ _ hc0]
  have hb : b ∉ p := by
    rw [hmemp, isUnit_subring_iff', hφ]
    refine ⟨?_, ?_⟩
    · rw [hbeq]
      exact mul_ne_zero hune hcU.1
    · rw [hbeq, mul_inv]
      exact Subalgebra.mem_toSubring.2 (R'.mul_mem huinv (Subalgebra.mem_toSubring.1 hcU.2))
  obtain ⟨-, hb0, hbinv⟩ := isUnitIn_iff'.1
    ((_root_.Desingularization.SemistableReduction.BallFamilies.LiftSeries.isUnitIn_localizationAt_iff_not_mem hp b).2 hb)
  obtain ⟨hcmem, -, -⟩ := isUnitIn_iff'.1
    ((_root_.Desingularization.SemistableReduction.BallFamilies.LiftSeries.isUnitIn_localizationAt_iff_not_mem hp c).2 hc)
  refine isUnitIn_iff'.2 ⟨hy, div_ne_zero hb0 hc0, ?_⟩
  rw [inv_div, div_eq_mul_inv]
  exact Subalgebra.mul_mem _ hcmem hbinv

theorem map_mem_spanIn_image (i : K →ₐ[k] L) {R₀ : Subalgebra k K} {R₁ : Subalgebra k L} (h : R₀.map i ≤ R₁) {S : Set K}
    {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R₀ S) : i x ∈ _root_.Desingularization.LogRegularModels.spanIn R₁ (i '' S) := by
  rw [_root_.Desingularization.SemistableReduction.BallFamilies.CoeffSpan.mem_spanIn_iff_mem_span] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
      have hr : i r ∈ R₁ := h (Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩)
      have : i (r • y) = (⟨i r, hr⟩ : R₁) • i y := by
        rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
      rw [this]
      exact Submodule.smul_mem _ _ hy

theorem spanIn_mono {R : Subalgebra k L} {S T : Set L} (h : S ⊆ T) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T := by
  intro x hx
  exact Submodule.span_mono h hx

theorem subset_spanIn {R : Subalgebra k L} {S : Set L} : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R S := by
  intro x hx
  exact Submodule.subset_span hx

theorem spanIn_subset_spanIn {R : Subalgebra k L} {S T : Set L} (h : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T := by
  intro x hx
  exact (Submodule.span_le.2 h) hx

theorem spanIn_subset_of_subset {R : Subalgebra k L} {S : Set L} (h : S ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  exact _root_.Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.spanIn_subset R h

theorem spanIn_eq_spanIn_one_of_one_mem {R : Subalgebra k L} {S : Set L} (h : S ⊆ R) (h1 : (1 : L) ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    _root_.Desingularization.LogRegularModels.spanIn R S = _root_.Desingularization.LogRegularModels.spanIn R {1} := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxR : x ∈ R := spanIn_subset_of_subset h hx
    rw [_root_.Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.mem_spanIn_singleton]
    exact ⟨x, hxR, (mul_one x).symm⟩
  · exact spanIn_subset_spanIn (Set.singleton_subset_iff.2 h1)

theorem spanIn_one_eq {R : Subalgebra k L} : _root_.Desingularization.LogRegularModels.spanIn R {1} = (R : Set L) := by
  ext x
  rw [_root_.Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.mem_spanIn_singleton]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa using hr
  · intro hx
    exact ⟨x, hx, (mul_one x).symm⟩

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

abbrev adjoinElement (i : K →ₐ[k] L) (S : Subalgebra k K) (v : L) : Subalgebra k L := Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.adjoinVars i S (fun _ : Fin 1 => v)

theorem adjoinElement_eq_adjoin (i : K →ₐ[k] L) (S : Subalgebra k K) (v : L) :
    adjoinElement i S v = Algebra.adjoin k ((S.map i : Set L) ∪ {v}) := by
  show Algebra.adjoin k ((S.map i : Set L) ∪ Set.range (fun _ : Fin 1 => v)) = _
  rw [Set.range_const]

theorem mem_adjoinElement_self (i : K →ₐ[k] L) (S : Subalgebra k K) (v : L) : v ∈ adjoinElement i S v := by
  rw [adjoinElement_eq_adjoin]
  exact Algebra.subset_adjoin (Or.inr rfl)

theorem map_le_adjoinElement (i : K →ₐ[k] L) (S : Subalgebra k K) (v : L) : S.map i ≤ adjoinElement i S v := by
  intro x hx
  rw [adjoinElement_eq_adjoin]
  exact Algebra.subset_adjoin (Or.inl hx)

theorem adjoinElement_mono (i : K →ₐ[k] L) {S T : Subalgebra k K} (h : S ≤ T) (v : L) : adjoinElement i S v ≤ adjoinElement i T v := by
  rw [adjoinElement_eq_adjoin, adjoinElement_eq_adjoin]
  exact Algebra.adjoin_mono (Set.union_subset_union_left _ (Subalgebra.map_mono h))

theorem adjoinElement_le (i : K →ₐ[k] L) {S : Subalgebra k K} {v : L} {T : Subalgebra k L} (hS : S.map i ≤ T) (hv : v ∈ T) :
    adjoinElement i S v ≤ T := by
  rw [adjoinElement_eq_adjoin]
  exact Algebra.adjoin_le (Set.union_subset hS (Set.singleton_subset_iff.2 hv))

theorem transcendental_inv (F : GradedExtension k K L) : Transcendental F.embedding.fieldRange F.gradingElement⁻¹ := by
  intro h
  exact F.transcendental (IsAlgebraic.inv_iff.1 h)

theorem algebraicIndependent_single (F : GradedExtension k K L) {v : L} (hv : Transcendental F.embedding.fieldRange v) :
    AlgebraicIndependent F.embedding.fieldRange (fun _ : Fin 1 => v) := by
  exact algebraicIndependent_unique_type_iff.2 hv

theorem adjoin_range_eq_top (F : GradedExtension k K L) :
    IntermediateField.adjoin k (Set.range F.embedding ∪ Set.range (fun _ : Fin 1 => F.gradingElement)) = ⊤ := by
  rw [Set.range_const]
  exact F.adjoin_eq_top

theorem adjoin_range_inv_eq_top (F : GradedExtension k K L) :
    IntermediateField.adjoin k (Set.range F.embedding ∪ Set.range (fun _ : Fin 1 => F.gradingElement⁻¹)) = ⊤ := by
  rw [Set.range_const, eq_top_iff, ← F.adjoin_eq_top]
  refine IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_)
  · exact fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  · rw [Set.singleton_subset_iff]
    have h : F.gradingElement⁻¹ ∈ IntermediateField.adjoin k (Set.range F.embedding ∪ {F.gradingElement⁻¹}) :=
      IntermediateField.subset_adjoin k _ (Or.inr rfl)
    simpa using inv_mem h

theorem parameter_ne_zero (F : GradedExtension k K L) : F.gradingElement ≠ 0 := by
  intro h
  apply F.transcendental
  rw [h]
  exact isAlgebraic_zero

theorem isChart_adjoinElement (F : GradedExtension k K L) {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) : Desingularization.LogRegularModels.IsAffineChart (adjoinElement F.embedding A F.gradingElement) := by
  exact _root_.Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.isChart_adjoinVars F.embedding hA _
    (algebraicIndependent_single F F.transcendental) (adjoin_range_eq_top F)

theorem isChart_adjoinElement_inv (F : GradedExtension k K L) {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) : Desingularization.LogRegularModels.IsAffineChart (adjoinElement F.embedding A F.gradingElement⁻¹) := by
  exact _root_.Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood.isChart_adjoinVars F.embedding hA _
    (algebraicIndependent_single F (transcendental_inv F)) (adjoin_range_inv_eq_top F)

end
end Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine
