import Desingularization.WeakFactorization.WallCrossing.BoundaryConditions
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.GradingProperties
import Desingularization.SemistableReduction.LogChartAlgebra.NormalVariety
import Desingularization.SemistableReduction.LogChartAlgebra.CoherentIdeals
import Desingularization.WeakFactorization.InvariantCharts.DegreeZeroParts
import Desingularization.WeakFactorization.BirationalCobordism.Saturation.LyingOver
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCrossing.LocalizationFacts
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnit_of_dominates {R R0 : Subalgebra k K} (hd : _root_.Desingularization.LogRegularModels.Dominates R R0) {x : K} (hx : x ∈ R0) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R x) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R0 x := by
  obtain ⟨-, hnu⟩ := hd
  by_contra h
  obtain ⟨-, hnot⟩ := hnu (show x ∈ _root_.Desingularization.LogRegularModels.nonUnits R0 from ⟨hx, h⟩)
  exact hnot hu

theorem dominates_trans {R R1 R2 : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates R R1) (h2 : _root_.Desingularization.LogRegularModels.Dominates R1 R2) : _root_.Desingularization.LogRegularModels.Dominates R R2 := by
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  exact (⟨le_trans a2 a1, Set.Subset.trans b2 b1⟩ : _ ∧ _)

theorem isUnit_one (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.IsUnitIn R 1 := by
  refine (⟨R.one_mem, (one_ne_zero : (1 : K) ≠ 0), ?_⟩ : _ ∧ _ ∧ _)
  rw [inv_one]
  exact R.one_mem

theorem span_span (R : Subalgebra k K) (X : Set K) : _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R X) = _root_.Desingularization.LogRegularModels.spanIn R X := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn, Submodule.span_eq]

theorem span_subset {R : Subalgebra k K} {X : Set K} (hX : X ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R X ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R X := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hX hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem r.2 hy

theorem exists_isUnit_of_one_mem_span (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {S : Set K}
    (hS : S ⊆ R) (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : ∃ s ∈ S, _root_.Desingularization.LogRegularModels.IsUnitIn R s := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have hsub : S ⊆ _root_.Desingularization.LogRegularModels.nonUnits R := fun s hs => ⟨hS hs, hne s hs⟩
  have hspan : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.nonUnits R) :=
    fun y hy => Submodule.span_mono hsub hy
  rw [hB.nonU_add hR] at hspan
  obtain ⟨-, hnot⟩ := hspan h1
  exact hnot (isUnit_one R)

theorem mul_mem_nonunits (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {r x : K} (hr : r ∈ R)
    (hx : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R) : r * x ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  rw [← hB.nonU_add hR]
  have h := Submodule.smul_mem (Submodule.span R (_root_.Desingularization.LogRegularModels.nonUnits R)) (⟨r, hr⟩ : R) (Submodule.subset_span hx)
  rw [Subalgebra.smul_def, smul_eq_mul] at h
  exact h

theorem add_mem_nonunits (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {x y : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R) (hy : y ∈ _root_.Desingularization.LogRegularModels.nonUnits R) : x + y ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  rw [← hB.nonU_add hR]
  exact Submodule.add_mem (Submodule.span R (_root_.Desingularization.LogRegularModels.nonUnits R)) (Submodule.subset_span hx) (Submodule.subset_span hy)

theorem zero_mem_nonunits (R : Subalgebra k K) : (0 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  refine ⟨R.zero_mem, ?_⟩
  rintro ⟨-, h0, -⟩
  exact h0 rfl

theorem exists_chart {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A : Subalgebra k K, Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ _root_.Desingularization.LogRegularModels.spec A ∧ _root_.Desingularization.LogRegularModels.spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hch, hWs⟩, -⟩ := hW
  subst hWs
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hR
  exact ⟨A, hch A hA, hRA, Set.subset_biUnion_of_mem (u := fun B => _root_.Desingularization.LogRegularModels.spec B) hA⟩

theorem isLocal_of_mem_variety (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := exists_chart hW hR
  exact (hB.spec_iff.mp hRA).1

theorem ideal_stalk_subset_and_span (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) : J R ⊆ R ∧ _root_.Desingularization.LogRegularModels.spanIn R (J R) = J R := by
  obtain ⟨A, hA, hRA, hsub⟩ := exists_chart hW hR
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A hA hsub
  obtain ⟨-, hAR, -⟩ := hB.spec_iff.mp hRA
  rw [hJS R hRA]
  exact ⟨span_subset (fun x hx => hAR (hSA hx)), span_span R S⟩

theorem one_mem_pull_of_isUnit {Y : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R₁ : Subalgebra k K} (hR₁ : R₁ ∈ Y)
    (hd : _root_.Desingularization.LogRegularModels.Dominates R R₁) {f : K} (hf : f ∈ J R₁) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R₁ f) : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y J R := by
  have hd' := hd
  obtain ⟨hle, -⟩ := hd'
  obtain ⟨-, hf0, hfi⟩ := hu
  have key : (⟨f⁻¹, hle hfi⟩ : R) • f ∈
      Submodule.span R {g : K | ∃ R0 ∈ Y, _root_.Desingularization.LogRegularModels.Dominates R R0 ∧ g ∈ J R0} :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨R₁, hR₁, hd, hf⟩)
  have e : ((⟨f⁻¹, hle hfi⟩ : R) • f : K) = 1 := by
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact inv_mul_cancel₀ hf0
  rw [e] at key
  exact key

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem image_span_comap_subset (i : K →ₐ[k] L) {R : Subalgebra k L} {T : Set K} :
    i '' _root_.Desingularization.LogRegularModels.spanIn (R.comap i) T ⊆ _root_.Desingularization.LogRegularModels.spanIn R (i '' T) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ Submodule.span (R.comap i) T := hx
  clear hx
  show i x ∈ Submodule.span R (i '' T)
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have h := Submodule.smul_mem (Submodule.span R (i '' T)) (⟨i r, r.2⟩ : R) hy
    rw [Subalgebra.smul_def, smul_eq_mul] at h
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact h

theorem exists_fraction_of_mem_localization {A : Subalgebra k L} (p : Ideal A) (hp : p.IsPrime) {x : L} (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) :
    ∃ c s : A, s ∉ p ∧ x * (s : L) = c := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h)
  have hx' : x ∈ Algebra.adjoin k ((A : Set L) ∪ {y | ∃ b ∉ p, y = ((b : L))⁻¹}) := hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨b, hb, rfl⟩
    · exact ⟨⟨y, hy⟩, 1, h1, by simp⟩
    · have hb0 : (b : L) ≠ 0 := by
        intro h0
        apply hb
        rw [show b = 0 by exact_mod_cast h0]
        exact p.zero_mem
      exact ⟨1, b, hb, by rw [inv_mul_cancel₀ hb0]; simp⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨c, s, hs, hcs⟩ := hy
    obtain ⟨d, t, ht, hdt⟩ := hz
    refine ⟨c * t + d * s, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    rw [← hcs, ← hdt]
    ring
  | mul y z _ _ hy hz =>
    obtain ⟨c, s, hs, hcs⟩ := hy
    obtain ⟨d, t, ht, hdt⟩ := hz
    refine ⟨c * d, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    rw [← hcs, ← hdt]
    ring

theorem inv_not_mem_localization {A : Subalgebra k L} {p : Ideal A} (hp : p.IsPrime) {a : A} (ha : a ∈ p) (ha0 : (a : L) ≠ 0)
    (hinv : (a : L)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) : False := by
  obtain ⟨c, s, hs, hcs⟩ := exists_fraction_of_mem_localization p hp hinv
  apply hs
  have e : (s : L) = ((a * c : A) : L) := by
    push_cast
    rw [← hcs, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have hsac : s = a * c := Subtype.ext e
  rw [hsac]
  exact p.mul_mem_right c ha

theorem inv_mem_localization {A : Subalgebra k L} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : L)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
  exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem mem_localization {A : Subalgebra k L} {p : Ideal A} {a : L} (ha : a ∈ A) : a ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
  exact Algebra.subset_adjoin (Or.inl ha)

private theorem lo_hom_mul (F : GradedExtension k K L) {n : ℤ} {b : L} (hb : b ∈ F.homogeneousPart n) (c : K) :
    b * F.embedding c ∈ F.homogeneousPart n := by
  have h := F.grading.mul (fun _ => n) (fun _ => 0) b (F.embedding c) hb (Desingularization.WeakFactorization.InvariantCharts.map_mem_deg_zero F c)
  have e : ((fun _ : Fin 1 => n) + fun _ => (0 : ℤ)) = fun _ => n := funext fun _ => add_zero n
  rw [e] at h
  exact h

private theorem lo_span_mul (F : GradedExtension k K L) {A : Subalgebra k L} (q : Ideal (F.degreeZero A)) {a y : L}
    (ha : a ∈ A) (hy : y ∈ Submodule.span k {m : L | ∃ b ∈ A, ∃ c ∈ q, m = b * F.embedding (c : K)}) :
    a * y ∈ Submodule.span k {m : L | ∃ b ∈ A, ∃ c ∈ q, m = b * F.embedding (c : K)} := by
  induction hy using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨b, hb, c, hc, rfl⟩ := hm
    exact Submodule.subset_span ⟨a * b, A.mul_mem ha hb, c, hc, by ring⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [mul_add]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

private theorem lo_mul_hom_span (F : GradedExtension k K L) {A : Subalgebra k L} (hA : F.grading.IsInvariant A)
    (q : Ideal (F.degreeZero A)) {b : L} (hb : b ∈ A) {c : F.degreeZero A} (hc : c ∈ q) :
    b * F.embedding (c : K) ∈ Submodule.span k
      {m : L | ∃ n : ℤ, ∃ b ∈ A, b ∈ F.homogeneousPart n ∧ ∃ c ∈ q, m = b * F.embedding (c : K)} := by
  have hA' : Subalgebra.toSubmodule A ≤ ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A := hA
  have hbi : b ∈ ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A := hA' hb
  refine Submodule.iSup_induction _ (motive := fun x => x * F.embedding (c : K) ∈ Submodule.span k
      {m : L | ∃ n : ℤ, ∃ b ∈ A, b ∈ F.homogeneousPart n ∧ ∃ c ∈ q, m = b * F.embedding (c : K)}) hbi ?_ ?_ ?_
  · intro l x hx
    obtain ⟨hxl, hxA⟩ := Submodule.mem_inf.mp hx
    have hxl' : x ∈ F.homogeneousPart (l 0) := by
      rw [← Desingularization.WeakFactorization.InvariantCharts.component_eq_deg]
      exact hxl
    exact Submodule.subset_span ⟨l 0, x, hxA, hxl', c, hc, rfl⟩
  · rw [zero_mul]
    exact Submodule.zero_mem _
  · intro x z hx hz
    rw [add_mul]
    exact Submodule.add_mem _ hx hz

private theorem lo_homogeneous (F : GradedExtension k K L) {A : Subalgebra k L} (hA : F.grading.IsInvariant A)
    (q : Ideal (F.degreeZero A)) {y : L}
    (hy : y ∈ Submodule.span k {m : L | ∃ b ∈ A, ∃ c ∈ q, m = b * F.embedding (c : K)}) :
    y ∈ Submodule.span k
      {m : L | ∃ n : ℤ, ∃ b ∈ A, b ∈ F.homogeneousPart n ∧ ∃ c ∈ q, m = b * F.embedding (c : K)} := by
  refine (Submodule.span_le.mpr ?_) hy
  rintro m ⟨b, hb, c, hc, rfl⟩
  exact lo_mul_hom_span F hA q hb hc

private theorem lo_deg_zero (F : GradedExtension k K L) {A : Subalgebra k L} (q : Ideal (F.degreeZero A)) {y : L}
    (hy : y ∈ Submodule.span k
      {m : L | ∃ n : ℤ, ∃ b ∈ A, b ∈ F.homogeneousPart n ∧ ∃ c ∈ q, m = b * F.embedding (c : K)})
    (hy0 : y ∈ F.homogeneousPart 0) : ∃ c ∈ q, y = F.embedding (c : K) := by
  have h := Desingularization.WeakFactorization.InvariantCharts.mem_span_deg_zero_part F _ ?_ hy0 hy
  · clear hy hy0
    induction h using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨⟨n, b, hbA, hbn, c, hc, rfl⟩, hm0⟩ := hm
      by_cases hn : n = 0
      · subst hn
        obtain ⟨g, rfl⟩ := (Desingularization.WeakFactorization.InvariantCharts.mem_deg_zero_iff F b).mp hbn
        exact ⟨⟨g, hbA⟩ * c, q.mul_mem_left _ hc, by simp⟩
      · refine ⟨0, q.zero_mem, ?_⟩
        rw [Desingularization.WeakFactorization.InvariantCharts.eq_zero_of_mem_deg_of_mem_deg F hn (lo_hom_mul F hbn _) hm0]
        simp
    | zero => exact ⟨0, q.zero_mem, by simp⟩
    | add x z _ _ hx hz =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨d, hd, rfl⟩ := hz
      exact ⟨c + d, q.add_mem hc hd, by simp⟩
    | smul r x _ hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨r • c, Submodule.smul_of_tower_mem q r hc, by simp⟩
  · rintro m ⟨n, b, -, hbn, c, -, rfl⟩
    exact ⟨n, lo_hom_mul F hbn _⟩

theorem exists_lying_over (F : GradedExtension k K L) {A : Subalgebra k L} (hA : F.grading.IsInvariant A) {R0 : Subalgebra k K}
    (hR0 : R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)) : ∃ R' ∈ _root_.Desingularization.LogRegularModels.spec A, R0 ≤ F.degreeZero R' ∧ _root_.Desingularization.LogRegularModels.Dominates (F.degreeZero R') R0 := by
  obtain ⟨q, hq, rfl⟩ := hR0
  let φ : F.degreeZero A →ₐ[k] A :=
    (F.embedding.comp (F.degreeZero A).val).codRestrict A (fun x => x.2)
  have hφ : ∀ x, ((φ x : A) : L) = F.embedding (x : K) := fun x => rfl
  have hspan : ∀ y ∈ Submodule.span A (φ '' (q : Set (F.degreeZero A))),
      ((y : A) : L) ∈ Submodule.span k {m : L | ∃ b ∈ A, ∃ c ∈ q, m = b * F.embedding (c : K)} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      exact Submodule.subset_span ⟨1, A.one_mem, c, hc, by rw [one_mul]; rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x z _ _ hx hz => exact Submodule.add_mem _ hx hz
    | smul a x _ hx => exact lo_span_mul F q a.2 hx
  have hdisj : Disjoint ((Ideal.span (φ '' (q : Set (F.degreeZero A))) : Set A))
      ((q.primeCompl.map φ : Submonoid A) : Set A) := by
    rw [Set.disjoint_left]
    intro y hyI hyS
    obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.mp hyS
    have h1 := hspan (φ s) hyI
    obtain ⟨c, hc, hsc⟩ := lo_deg_zero F q (lo_homogeneous F hA q h1)
      (Desingularization.WeakFactorization.InvariantCharts.map_mem_deg_zero F (s : K))
    have hsc' : F.embedding (s : K) = F.embedding (c : K) := hsc
    have hsc2 : s = c := Subtype.ext (F.embedding.toRingHom.injective hsc')
    apply Ideal.mem_primeCompl_iff.mp hs
    rw [hsc2]
    exact hc
  obtain ⟨P, hP, hIP, hPS⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
  have hPq : ∀ c : F.degreeZero A, φ c ∈ P ↔ c ∈ q := by
    intro c
    constructor
    · intro hc
      by_contra hcq
      exact Set.disjoint_left.mp hPS hc (Submonoid.mem_map.mpr ⟨c, Ideal.mem_primeCompl_iff.mpr hcq, rfl⟩)
    · intro hc
      exact hIP (Ideal.subset_span ⟨c, hc, rfl⟩)
  have hinvP : ∀ s : F.degreeZero A, s ∉ q →
      F.embedding (s : K)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A P := by
    intro s hs
    rw [map_inv₀]
    exact inv_mem_localization (b := φ s) (fun h => hs ((hPq s).mp h))
  have hle : _root_.Desingularization.LogRegularModels.localizationAt (F.degreeZero A) q ≤
      F.degreeZero (_root_.Desingularization.LogRegularModels.localizationAt A P) := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · show F.embedding x ∈ _root_.Desingularization.LogRegularModels.localizationAt A P
      exact mem_localization (show F.embedding x ∈ A from hx)
    · show F.embedding (b : K)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A P
      exact hinvP b hb
  refine ⟨_root_.Desingularization.LogRegularModels.localizationAt A P, ⟨P, hP, rfl⟩, hle, (⟨hle, ?_⟩ : _ ∧ _)⟩
  intro x hx
  obtain ⟨hxR0, hxnu⟩ := hx
  refine ⟨hle hxR0, fun hu => hxnu ?_⟩
  obtain ⟨-, hx0, hxinv⟩ := hu
  have hxinv' : F.embedding x⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A P := hxinv
  obtain ⟨c, s, hs, hcs⟩ := exists_fraction_of_mem_localization q hq hxR0
  have hs0 : (s : K) ≠ 0 := by
    intro h
    apply hs
    rw [show s = 0 by exact_mod_cast h]
    exact q.zero_mem
  by_cases hcq : c ∈ q
  · exfalso
    have hc0 : (c : K) ≠ 0 := by
      rw [← hcs]
      exact mul_ne_zero hx0 hs0
    have hne : ((φ c : A) : L) ≠ 0 := by
      rw [hφ]
      exact (map_ne_zero _).mpr hc0
    refine inv_not_mem_localization hP ((hPq c).mpr hcq) hne ?_
    have e : ((φ c : A) : L)⁻¹ = F.embedding x⁻¹ * F.embedding (s : K)⁻¹ := by
      rw [hφ, ← hcs, map_mul, mul_inv, map_inv₀, map_inv₀]
    rw [e]
    exact Subalgebra.mul_mem _ hxinv' (hinvP s hs)
  · refine ⟨hxR0, hx0, ?_⟩
    have e : x⁻¹ = (s : K) * (c : K)⁻¹ := by
      rw [← hcs, mul_inv, mul_comm x⁻¹, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
    rw [e]
    exact Subalgebra.mul_mem _ (mem_localization s.2) (inv_mem_localization hcq)

end

end Desingularization.WeakFactorization.WallCrossing.LocalizationFacts
