import Desingularization.WeakFactorization.BirationalCobordism.WeightsOfWeightedPowers
import Desingularization.WeakFactorization.BirationalCobordism.HomogeneousUnitsOfWeights
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies

universe u

variable {k : Type u} [Field k]

section
variable {M : Type u} [Field M] [Algebra k M]

private theorem le_localizationAt_aux (A : Subalgebra k M) (p : Ideal A) :
    A ≤ _root_.Desingularization.LogRegularModels.localizationAt A p := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

private theorem inv_mem_localizationAt_aux (A : Subalgebra k M) (p : Ideal A) {b : A} (hb : b ∉ p) :
    (b : M)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, hb, rfl⟩)

private theorem coe_ne_zero_of_not_mem_aux {A : Subalgebra k M} {p : Ideal A} {b : A} (hb : b ∉ p) :
    (b : M) ≠ 0 := by
  intro h
  apply hb
  rw [show b = 0 from Subtype.ext h]
  exact p.zero_mem

private theorem exists_div_of_mem_localizationAt_aux {A : Subalgebra k M} {p : Ideal A} (hp : p.IsPrime) {x : M}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) : ∃ a b : A, b ∉ p ∧ x = (a : M) / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨c, d, hd, rfl⟩ := hy
    refine ⟨a * d + c * b, b * d, fun h => (hp.mem_or_mem h).elim hb hd, ?_⟩
    rw [div_add_div _ _ (coe_ne_zero_of_not_mem_aux hb) (coe_ne_zero_of_not_mem_aux hd)]
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, rfl⟩ := hx
    obtain ⟨c, d, hd, rfl⟩ := hy
    refine ⟨a * c, b * d, fun h => (hp.mem_or_mem h).elim hb hd, ?_⟩
    rw [div_mul_div_comm]
    push_cast
    ring

private theorem isLocal_localizationAt_aux {A : Subalgebra k M} {p : Ideal A} (hp : p.IsPrime) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (_root_.Desingularization.LogRegularModels.localizationAt A p) := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := exists_div_of_mem_localizationAt_aux hp hx
  have hb0 := coe_ne_zero_of_not_mem_aux hb
  have hmem : ∀ c d : A, d ∉ p → (c : M) / d ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
    intro c d hd
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt_aux A p c.2) (inv_mem_localizationAt_aux A p hd)
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  by_cases ha : a ∈ p
  · right
    have hba : b - a ∉ p := fun h => hb (by simpa using p.add_mem h ha)
    have hba0 := coe_ne_zero_of_not_mem_aux hba
    have e : (1 : M) - (a : M) / b = ((b - a : A) : M) / b := by
      push_cast
      field_simp
    rw [e]
    refine ⟨hmem _ _ hb, div_ne_zero hba0 hb0, ?_⟩
    rw [inv_div]
    exact hmem _ _ hba
  · left
    have ha0 := coe_ne_zero_of_not_mem_aux ha
    refine ⟨hmem a b hb, div_ne_zero ha0 hb0, ?_⟩
    rw [inv_div]
    exact hmem b a ha

private theorem isUnitIn_of_mul_left_aux {A : Subalgebra k M} {a x : M} (ha : a ∈ A) (hx : x ∈ A)
    (h : _root_.Desingularization.LogRegularModels.IsUnitIn A (a * x)) : _root_.Desingularization.LogRegularModels.IsUnitIn A x := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at h ⊢
  obtain ⟨_, hne, hinv⟩ := h
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hne
  refine ⟨hx, right_ne_zero_of_mul hne, ?_⟩
  have e : x⁻¹ = a * (a * x)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  rw [e]
  exact mul_mem ha hinv

private theorem exists_isUnitIn_of_one_mem_span_aux {A : Subalgebra k M}
    (hA : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra A) {T : Set M} (hT : T ⊆ A) (h1 : (1 : M) ∈ _root_.Desingularization.LogRegularModels.spanIn A T) :
    ∃ t ∈ T, _root_.Desingularization.LogRegularModels.IsUnitIn A t := by
  by_contra hne
  push Not at hne
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra at hA
  have key : ∀ x ∈ Submodule.span A T, x ∈ A ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn A x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨hT hx, hne x hx⟩
    | zero => exact ⟨A.zero_mem, fun h => h.2.1 rfl⟩
    | add x y _ _ hx hy =>
      refine ⟨add_mem hx.1 hy.1, fun hu => ?_⟩
      obtain ⟨_, hu0, hu2⟩ := hu
      rcases hA (x * (x + y)⁻¹) (mul_mem hx.1 hu2) with h | h
      · rw [mul_comm] at h
        exact hx.2 (isUnitIn_of_mul_left_aux hu2 hx.1 h)
      · have e : (1 : M) - x * (x + y)⁻¹ = (x + y)⁻¹ * y := by
          field_simp
          ring
        rw [e] at h
        exact hy.2 (isUnitIn_of_mul_left_aux hu2 hy.1 h)
    | smul a x _ hx =>
      have e : a • x = (a : M) * x := rfl
      rw [e]
      exact ⟨mul_mem a.2 hx.1, fun hu => hx.2 (isUnitIn_of_mul_left_aux a.2 hx.1 hu)⟩
  have h := key 1 h1
  apply h.2
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨A.one_mem, one_ne_zero, by rw [inv_one]; exact A.one_mem⟩

private theorem dominates_trans_aux {A B C : Subalgebra k M} (h1 : _root_.Desingularization.LogRegularModels.Dominates A B)
    (h2 : _root_.Desingularization.LogRegularModels.Dominates B C) : _root_.Desingularization.LogRegularModels.Dominates A C := by
  unfold _root_.Desingularization.LogRegularModels.Dominates at h1 h2 ⊢
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem isUnit_subring_iff_aux (S : Subring M) (a : S) :
    IsUnit a ↔ (a : M) ≠ 0 ∧ (a : M)⁻¹ ∈ S := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : ((u : S) : M) * ((u⁻¹ : Sˣ) : S) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]
      rfl
    refine ⟨left_ne_zero_of_mul_eq_one hu, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right hu]
    exact ((u⁻¹ : Sˣ) : S).2
  · rintro ⟨h0, hinv⟩
    exact IsUnit.of_mul_eq_one (a := a) ⟨(a : M)⁻¹, hinv⟩ (Subtype.ext (mul_inv_cancel₀ h0))

private theorem eq_of_dominated_aux {W : _root_.Desingularization.LogRegularModels.Model k M} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W)
    {R0 R1 R2 : Subalgebra k M} (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R0) (h1 : R1 ∈ W) (h2 : R2 ∈ W)
    (d1 : _root_.Desingularization.LogRegularModels.Dominates R0 R1) (d2 : _root_.Desingularization.LogRegularModels.Dominates R0 R2) : R1 = R2 := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra at hloc
  haveI : IsLocalRing R0.toSubring := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro a
    rcases hloc a a.2 with h | h
    · left
      exact (isUnit_subring_iff_aux _ a).mpr ⟨h.2.1, h.2.2⟩
    · right
      rw [isUnit_subring_iff_aux]
      push_cast
      exact ⟨h.2.1, h.2.2⟩
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk R0.toSubring)
  rw [LocalSubring.le_def] at hB
  obtain ⟨hle, hlocal⟩ := hB
  let O : Subalgebra k M :=
    { B.toLocalSubring.toSubring with algebraMap_mem' := fun c => hle (R0.algebraMap_mem c) }
  have hdom : _root_.Desingularization.LogRegularModels.Dominates O R0 := by
    unfold _root_.Desingularization.LogRegularModels.Dominates
    refine ⟨fun x hx => hle hx, ?_⟩
    intro x hx
    unfold _root_.Desingularization.LogRegularModels.nonUnits at hx ⊢
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨hle hx1, fun hu => hx2 ?_⟩
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu ⊢
    have hB' : IsUnit (Subring.inclusion hle ⟨x, hx1⟩) := by
      rw [isUnit_subring_iff_aux]
      exact ⟨hu.2.1, hu.2.2⟩
    have hR0' := (isUnit_subring_iff_aux _ _).mp (hlocal.map_nonunit _ hB')
    exact ⟨hx1, hR0'.1, hR0'.2⟩
  exact hW.2 R1 h1 R2 h2 O (fun x => B.mem_or_inv_mem x) (dominates_trans_aux hdom d1)
    (dominates_trans_aux hdom d2)

theorem isLocal_of_mem_variety {W : _root_.Desingularization.LogRegularModels.Model k M} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k M} (hR : R ∈ W) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨⟨s, _, _, _, hWs⟩, _⟩ := hW
  rw [hWs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, _, hRA⟩ := hR
  simp only [_root_.Desingularization.LogRegularModels.spec, Set.mem_ofPred_eq] at hRA
  obtain ⟨q, hq, rfl⟩ := hRA
  exact isLocal_localizationAt_aux hq

theorem exists_span_eq_ideal {W : _root_.Desingularization.LogRegularModels.Model k M} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k M} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k M}
    (hR : R ∈ W) : ∃ S : Set M, S ⊆ R ∧ J R = _root_.Desingularization.LogRegularModels.spanIn R S := by
  obtain ⟨⟨s, _, _, hs, hWs⟩, _⟩ := hW
  have hR' := hR
  rw [hWs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hsub : _root_.Desingularization.LogRegularModels.spec A ⊆ W := by
    rw [hWs]
    exact fun P hP => Set.mem_biUnion hA hP
  obtain ⟨S, _, hSA, _, hJS⟩ := hJ A (hs A hA) hsub
  refine ⟨S, ?_, hJS R hRA⟩
  simp only [_root_.Desingularization.LogRegularModels.spec, Set.mem_ofPred_eq] at hRA
  obtain ⟨q, _, rfl⟩ := hRA
  exact fun x hx => le_localizationAt_aux A q (hSA hx)

theorem ideal_subset {W : _root_.Desingularization.LogRegularModels.Model k M} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k M} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k M}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨S, hS, hJ'⟩ := exists_span_eq_ideal hW hJ hR
  rw [hJ']
  exact span_subset hS

theorem mul_mem_ideal {W : _root_.Desingularization.LogRegularModels.Model k M} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k M} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) {R : Subalgebra k M}
    (hR : R ∈ W) {x y : M} (hx : x ∈ R) (hy : y ∈ J R) : x * y ∈ J R := by
  obtain ⟨S, _, hJ'⟩ := exists_span_eq_ideal hW hJ hR
  rw [hJ'] at hy ⊢
  unfold _root_.Desingularization.LogRegularModels.spanIn at hy ⊢
  have h := Submodule.smul_mem (Submodule.span R S) (⟨x, hx⟩ : R) hy
  exact h

end

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {F : GradedExtension k K L}
  {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

private theorem isUnitIn_comap_aux {e : K →ₐ[k] L} {R : Subalgebra k L} {x : K}
    (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (e x)) : _root_.Desingularization.LogRegularModels.IsUnitIn (R.comap e) x := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(Subalgebra.mem_comap _ _ _).mpr h1, fun hx => h2 (by simp [hx]), ?_⟩
  apply (Subalgebra.mem_comap _ _ _).mpr
  rw [map_inv₀]
  exact h3

private theorem isUnitIn_of_comap_aux {e : K →ₐ[k] L} {R : Subalgebra k L} {x : K}
    (h : _root_.Desingularization.LogRegularModels.IsUnitIn (R.comap e) x) : _root_.Desingularization.LogRegularModels.IsUnitIn R (e x) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(Subalgebra.mem_comap _ _ _).mp h1, fun hx => h2 ((map_eq_zero_iff e (RingHom.injective (e : K →+* L))).mp hx), ?_⟩
  rw [← map_inv₀]
  exact (Subalgebra.mem_comap _ _ _).mp h3

private theorem isLocal_comap_aux {e : K →ₐ[k] L} {R : Subalgebra k L}
    (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (R.comap e) := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra at hR ⊢
  intro x hx
  rcases hR (e x) ((Subalgebra.mem_comap _ _ _).mp hx) with h | h
  · exact Or.inl (isUnitIn_comap_aux h)
  · right
    apply isUnitIn_comap_aux
    rw [map_sub, map_one]
    exact h

private theorem dominates_comap_aux {e : K →ₐ[k] L} {R : Subalgebra k L} {R1 : Subalgebra k K}
    (h : _root_.Desingularization.LogRegularModels.Dominates R (R1.map e)) : _root_.Desingularization.LogRegularModels.Dominates (R.comap e) R1 := by
  unfold _root_.Desingularization.LogRegularModels.Dominates at h ⊢
  obtain ⟨hle, hnu⟩ := h
  have hsub : ∀ x ∈ R1, x ∈ R.comap e := fun x hx =>
    (Subalgebra.mem_comap _ _ _).mpr (hle (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩))
  refine ⟨fun x hx => hsub x hx, ?_⟩
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.nonUnits at hx ⊢
  obtain ⟨hx1, hx2⟩ := hx
  have hmap : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn (R1.map e) (e x) := by
    intro hu
    apply hx2
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu ⊢
    obtain ⟨_, h0, hinv⟩ := hu
    refine ⟨hx1, fun h => h0 (by simp [h]), ?_⟩
    rw [← map_inv₀] at hinv
    obtain ⟨y, hy, hye⟩ := Subalgebra.mem_map.mp hinv
    rwa [RingHom.injective (e : K →+* L) hye] at hy
  have hex : e x ∈ _root_.Desingularization.LogRegularModels.nonUnits R :=
    hnu ⟨Subalgebra.mem_map.mpr ⟨x, hx1, rfl⟩, hmap⟩
  unfold _root_.Desingularization.LogRegularModels.nonUnits at hex
  exact ⟨hsub x hx1, fun hu => hex.2 (isUnitIn_of_comap_aux hu)⟩

theorem parameter_mem_or_inv_mem {i : K →ₐ[k] L} {z : L} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k L} {R : Subalgebra k L} (hR : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine i z Y) J) :
    z ∈ R ∨ z⁻¹ ∈ R := by
  simp only [_root_.Desingularization.LogRegularModels.normalizedBlowup, Set.mem_ofPred_eq] at hR
  obtain ⟨R0, hR0, _, _, _, _, _, _, hdom⟩ := hR
  unfold _root_.Desingularization.LogRegularModels.Dominates at hdom
  have hle : R0 ≤ R := hdom.1
  simp only [productWithProjectiveLine, Set.mem_ofPred_eq] at hR0
  obtain ⟨_, _, hspec, _⟩ := hR0
  rcases hspec with h | h
  · left
    simp only [_root_.Desingularization.LogRegularModels.spec, Set.mem_ofPred_eq] at h
    obtain ⟨q, _, rfl⟩ := h
    exact hle (le_localizationAt_aux _ q (Algebra.subset_adjoin (Set.mem_union_right _ rfl)))
  · right
    simp only [_root_.Desingularization.LogRegularModels.spec, Set.mem_ofPred_eq] at h
    obtain ⟨q, _, rfl⟩ := h
    exact hle (le_localizationAt_aux _ q (Algebra.subset_adjoin (Set.mem_union_right _ rfl)))

theorem one_mem_ideal_of_one_mem_pullback (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {R : Subalgebra k L} (hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    {R1 : Subalgebra k K} (hR1Y : R1 ∈ Y) (ho1 : LiesOver F.embedding R R1) (h1 : (1 : L) ∈ F.pullbackIdeal Y I R) : (1 : K) ∈ I R1 := by
  have hY := hH.is_variety
  have hI := hH.is_ideal
  have hR0loc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (R.comap F.embedding) := isLocal_comap_aux hRl
  have hd1 : _root_.Desingularization.LogRegularModels.Dominates (R.comap F.embedding) R1 := dominates_comap_aux ho1
  unfold GradedExtension.pullbackIdeal GradedExtension.degreeZero at h1
  set R0 := R.comap F.embedding with hR0def
  set G : Set K := {f | ∃ R' ∈ Y, _root_.Desingularization.LogRegularModels.Dominates R0 R' ∧ f ∈ I R'} with hGdef
  have hG : G ⊆ R0 := by
    rintro f ⟨R', hR', hd, hf⟩
    unfold _root_.Desingularization.LogRegularModels.Dominates at hd
    exact hd.1 (ideal_subset hY hI hR' hf)
  have hP : _root_.Desingularization.LogRegularModels.pullback Y I R0 ⊆ R0 := by
    unfold _root_.Desingularization.LogRegularModels.pullback
    exact span_subset hG
  have hT : F.embedding '' _root_.Desingularization.LogRegularModels.pullback Y I R0 ⊆ R := by
    rintro _ ⟨g, hg, rfl⟩
    exact (Subalgebra.mem_comap _ _ _).mp (hP hg)
  obtain ⟨_, ⟨g, hg, rfl⟩, hgu⟩ := exists_isUnitIn_of_one_mem_span_aux hRl hT h1
  have hgu0 : _root_.Desingularization.LogRegularModels.IsUnitIn R0 g := isUnitIn_comap_aux hgu
  have h1G : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R0 G := by
    have hg' : g ∈ _root_.Desingularization.LogRegularModels.spanIn R0 G := hg
    unfold _root_.Desingularization.LogRegularModels.spanIn at hg' ⊢
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hgu0
    have h := Submodule.smul_mem (Submodule.span R0 G) (⟨g⁻¹, hgu0.2.2⟩ : R0) hg'
    have e : (⟨g⁻¹, hgu0.2.2⟩ : R0) • g = 1 := inv_mul_cancel₀ hgu0.2.1
    rw [e] at h
    exact h
  obtain ⟨f, ⟨R', hR', hd, hf⟩, hfu⟩ := exists_isUnitIn_of_one_mem_span_aux hR0loc hG h1G
  have hfR' : f ∈ R' := ideal_subset hY hI hR' hf
  have hfu' : _root_.Desingularization.LogRegularModels.IsUnitIn R' f := by
    by_contra hn
    unfold _root_.Desingularization.LogRegularModels.Dominates at hd
    have := hd.2 ⟨hfR', hn⟩
    exact this.2 hfu
  have h1R' : (1 : K) ∈ I R' := by
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hfu'
    have := mul_mem_ideal hY hI hR' hfu'.2.2 hf
    rwa [inv_mul_cancel₀ hfu'.2.1] at this
  have heq : R' = R1 := eq_of_dominated_aux hY hR0loc hR' hR1Y hd hd1
  rw [← heq]
  exact h1R'

theorem ideals_zero_subset (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {R1 : Subalgebra k K} (hR1 : R1 ∈ Y) :
    ∀ c, J0 0 R1 ⊆ J0 c R1 ∧ Jinf 0 R1 ⊆ Jinf c R1 := by
  intro c
  induction c with
  | zero => exact ⟨subset_rfl, subset_rfl⟩
  | succ c ih =>
    exact ⟨ih.1.trans (hH.monomial_at_zero c R1 hR1), ih.2.trans (hH.monomial_at_infinity c R1 hR1)⟩

theorem one_mem_weightIdeal (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {R1 : Subalgebra k K} (hR1 : R1 ∈ Y)
    (h1 : (1 : K) ∈ I R1) (n c : ℕ) : (1 : K) ∈ interpolatedIdeals J0 Jinf n c R1 := by
  obtain ⟨N, hN⟩ := hH.cosupport
  have hp : (1 : K) ∈ Desingularization.SemistableReduction.BallPresentations.powIdeal I N R1 := by
    unfold Desingularization.SemistableReduction.BallPresentations.powIdeal
    have h := Submodule.pow_mem_pow (Submodule.span R1 (I R1)) (Submodule.subset_span h1) N
    simpa using h
  exact ⟨(ideals_zero_subset hH hR1 c).1 ((hN R1 hR1).1 hp),
    (ideals_zero_subset hH hR1 (n - c)).2 ((hN R1 hR1).2 hp)⟩

end

end Desingularization.WeakFactorization.BirationalCobordism
