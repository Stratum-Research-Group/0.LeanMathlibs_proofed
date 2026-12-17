import Desingularization.WeakFactorization.CobordismEnds.WeightGeneratorsOfTwoPoints
import Desingularization.WeakFactorization.CobordismEnds.EndPredicates
import Desingularization.WeakFactorization.InvariantCharts.CommonDomination
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismEnds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private theorem ip80_frac_of_mem_locAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) :
    ∃ a s : A, s ∉ p ∧ x = (a : K) / (s : K) := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
  have hne : ∀ s : A, s ∉ p → (s : K) ≠ 0 := fun s hs h =>
    hs (by rw [show s = 0 from Subtype.ext h]; exact p.zero_mem)
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨a', s', hs', rfl⟩ := hy
    refine ⟨a * s' + a' * s, s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
    have := hne s hs
    have := hne s' hs'
    push_cast
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨a', s', hs', rfl⟩ := hy
    refine ⟨a * a', s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
    have := hne s hs
    have := hne s' hs'
    push_cast
    field_simp

private theorem ip80_mem_locAt {A : Subalgebra k K} {p : Ideal A} (a s : A) (hs : s ∉ p) :
    (a : K) / s ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2)) (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩))

private theorem ip80_le_locAt {A : Subalgebra k K} {p : Ideal A} :
    A ≤ _root_.Desingularization.LogRegularModels.localizationAt A p := fun x hx => by
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem ip80_isIntegral_mono {S T : Subalgebra k K} (h : S ≤ T) {x : K} (hx : IsIntegral S x) :
    IsIntegral T x := by
  have := IsIntegral.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K) (by ext; rfl) hx
  simpa using this

private theorem ip80_iu {R : Subalgebra k K} {x : K} :
    _root_.Desingularization.LogRegularModels.IsUnitIn R x ↔ x ∈ R ∧ x ≠ 0 ∧ x⁻¹ ∈ R := Iff.rfl

private theorem ip80_dom {R R' : Subalgebra k K} :
    _root_.Desingularization.LogRegularModels.Dominates R R' ↔
      R' ≤ R ∧ _root_.Desingularization.LogRegularModels.nonUnits R' ⊆ _root_.Desingularization.LogRegularModels.nonUnits R :=
  Iff.rfl

private theorem ip80_nu {R : Subalgebra k K} {x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.nonUnits R ↔ x ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x :=
  Iff.rfl

private theorem ip80_spec {A R : Subalgebra k K} :
    R ∈ _root_.Desingularization.LogRegularModels.spec A ↔
      ∃ p : Ideal A, p.IsPrime ∧ R = _root_.Desingularization.LogRegularModels.localizationAt A p := Iff.rfl

private theorem ip80_isUnitIn_mul {R : Subalgebra k K} {x y : K}
    (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) := by
  rw [ip80_iu] at hx hy ⊢
  exact ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

private theorem ip80_isUnitIn_one {R : Subalgebra k K} : _root_.Desingularization.LogRegularModels.IsUnitIn R 1 := by
  rw [ip80_iu]
  exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

private theorem ip80_isUnitIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {x : K}
    (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) : _root_.Desingularization.LogRegularModels.IsUnitIn R' x := by
  rw [ip80_iu] at hx ⊢
  exact ⟨h hx.1, hx.2.1, h hx.2.2⟩

private theorem ip80_unit_locAt {A : Subalgebra k K} {p : Ideal A} (s : A) (hs : s ∉ p) :
    _root_.Desingularization.LogRegularModels.IsUnitIn (_root_.Desingularization.LogRegularModels.localizationAt A p) (s : K) := by
  rw [ip80_iu]
  refine ⟨ip80_le_locAt s.2, fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact p.zero_mem), ?_⟩
  have := ip80_mem_locAt (p := p) 1 s hs
  simpa using this

private theorem ip80_le_normalization {B : Subalgebra k K} : B ≤ _root_.Desingularization.LogRegularModels.normalization B := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.normalization
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := B) (A := K) (x := ⟨x, hx⟩))

private theorem ip80_exists_unit_ratio {RY Q : Subalgebra k K} {S : Set K} {j : K}
    (hQl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra Q) (hRYQ : RY ≤ Q)
    (hj0 : j ≠ 0) (hjS : j ∈ (Submodule.span RY S : Set K)) (hdivj : ∀ s ∈ S, s / j ∈ Q) :
    ∃ s ∈ S, _root_.Desingularization.LogRegularModels.IsUnitIn Q (s / j) := by
  have SSP := Desingularization.WeakFactorization.BirationalCobordism.subalgebraSpectrum_properties (k := k)
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hsub : ∀ x ∈ (Submodule.span RY S : Set K),
      x / j ∈ (Submodule.span Q (_root_.Desingularization.LogRegularModels.nonUnits Q) : Set K) := by
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem s hs => exact Submodule.subset_span (ip80_nu.mpr ⟨hdivj s hs, hcon s hs⟩)
    | zero => rw [zero_div]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
    | smul r x _ hx =>
      have h1 : (r • x : K) = (r : K) * x := rfl
      have h2 : (⟨(r : K), hRYQ r.2⟩ : Q) • (x / j) = (r : K) * (x / j) := rfl
      rw [h1, mul_div_assoc, ← h2]
      exact Submodule.smul_mem _ _ hx
  have h1 := hsub j hjS
  rw [div_self hj0] at h1
  have h2 := SSP.nonU_add hQl
  unfold _root_.Desingularization.LogRegularModels.spanIn at h2
  rw [h2, ip80_nu] at h1
  exact h1.2 ip80_isUnitIn_one

private theorem ip80_memp {C Q : Subalgebra k K} (hCQ : C ≤ Q) [IsLocalRing Q] (c : C) :
    c ∉ (IsLocalRing.maximalIdeal Q).comap (Subalgebra.inclusion hCQ).toRingHom ↔
      _root_.Desingularization.LogRegularModels.IsUnitIn Q (c : K) := by
  have SSP := Desingularization.WeakFactorization.BirationalCobordism.subalgebraSpectrum_properties (k := k)
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, ← SSP.isU_iff]
  rfl

private theorem ip80_chart {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K}
    {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ}
    {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}
    (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {Q : Subalgebra k K}
    (hQ : Q ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y I) :
    ∃ V : Subalgebra k K, Desingularization.LogRegularModels.IsAffineChart V ∧
      _root_.Desingularization.LogRegularModels.spec V ⊆ Y ∧ ∃ S : Set K, S.Finite ∧
      (∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, I R = _root_.Desingularization.LogRegularModels.spanIn R S) ∧
      ∃ RY : Subalgebra k K, RY ∈ _root_.Desingularization.LogRegularModels.spec V ∧ RY ∈ Y ∧
      _root_.Desingularization.LogRegularModels.Dominates Q RY ∧
      Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra Q ∧
      ∃ t ∈ S, t ≠ 0 ∧ t ∈ I RY ∧ (∀ f ∈ I RY, f / t ∈ Q) ∧
      Q ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart V S t) := by
  classical
  have SSP := Desingularization.WeakFactorization.BirationalCobordism.subalgebraSpectrum_properties (k := k)
  have NVP := Desingularization.WeakFactorization.BirationalCobordism.variety_properties (k := k)
  have hYv := hH.is_variety
  obtain ⟨RY, hRY, j, hjI, hj0, A, hA, ⟨p, hp, rfl⟩, hRYQ, hnu⟩ := hQ
  have hQspecA : _root_.Desingularization.LogRegularModels.localizationAt A p ∈ _root_.Desingularization.LogRegularModels.spec A :=
    ip80_spec.mpr ⟨p, hp, rfl⟩
  set Q := _root_.Desingularization.LogRegularModels.localizationAt A p with hQdef
  have hQl := (SSP.spec_iff.mp hQspecA).1
  haveI : IsLocalRing Q := SSP.loc_iff.mp hQl
  have hAQ : A ≤ Q := ip80_le_locAt
  obtain ⟨V, hV, hRYV, hVY⟩ := NVP.pt hYv hRY
  obtain ⟨S, hSf, hSV, -, hS⟩ := hH.is_ideal V hV hVY
  have hVRY := (SSP.spec_iff.mp hRYV).2
  have hIRY := hS RY hRYV
  have hSI : ∀ s ∈ S, s ∈ I RY := fun s hs => by
    rw [hIRY]; exact Submodule.subset_span hs
  have hdivj : ∀ f ∈ I RY, f / j ∈ Q := fun f hf => by
    apply hAQ
    rw [hA]
    exact ip80_le_normalization (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
  have hjS : j ∈ (Submodule.span RY S : Set K) := by
    have := hjI
    rw [hIRY] at this
    exact this
  have hex := ip80_exists_unit_ratio hQl hRYQ hj0 hjS (fun s hs => hdivj s (hSI s hs))
  obtain ⟨t, htS, htu⟩ := hex
  have htu' := ip80_iu.mp htu
  have ht0 : t ≠ 0 := fun h => htu'.2.1 (by rw [h, zero_div])
  have hIR : ∀ f ∈ I RY, f / t ∈ Q := fun f hf => by
    have : f / t = f / j * (t / j)⁻¹ := by field_simp
    rw [this]
    exact Q.mul_mem (hdivj f hf) htu'.2.2
  set C := Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart V S t with hC
  set C0 := Algebra.adjoin k ((V : Set K) ∪ (fun f => f / t) '' S) with hC0
  have hCC0 : C = _root_.Desingularization.LogRegularModels.normalization C0 := rfl
  have hC0Q : C0 ≤ Q := by
    rw [hC0, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact hRYQ (hVRY.1 hx)
    · exact hIR s (hSI s hs)
  have hQspecA' : Q ∈ _root_.Desingularization.LogRegularModels.spec
      (_root_.Desingularization.LogRegularModels.normalization
        (Algebra.adjoin k ((RY : Set K) ∪ (fun f => f / j) '' I RY))) := by
    rw [← hA]; exact hQspecA
  have hCQ : C ≤ Q := by
    rw [hCC0]
    unfold _root_.Desingularization.LogRegularModels.normalization
    rw [Algebra.adjoin_le_iff]
    intro x hx
    exact Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.mem_of_isIntegral_of_mem_spec_normalize
      hQspecA' (ip80_isIntegral_mono hC0Q hx)
  let p' : Ideal C := (IsLocalRing.maximalIdeal Q).comap (Subalgebra.inclusion hCQ).toRingHom
  haveI hp' : p'.IsPrime := Ideal.comap_isPrime _ _
  have memp' : ∀ c : C, c ∉ p' ↔ _root_.Desingularization.LogRegularModels.IsUnitIn Q (c : K) := ip80_memp hCQ
  set Q' := _root_.Desingularization.LogRegularModels.localizationAt C p' with hQ'
  have hQ'spec : Q' ∈ _root_.Desingularization.LogRegularModels.spec C := ip80_spec.mpr ⟨p', hp', rfl⟩
  have hCQ' : C ≤ Q' := ip80_le_locAt
  have hVC : V ≤ C := fun x hx => ip80_le_normalization (Algebra.subset_adjoin (Or.inl hx))
  have hRYQ' : RY ≤ Q' := by
    intro y hy
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hVRY.2 y hy
    exact ip80_mem_locAt ⟨a, hVC ha⟩ ⟨b, hVC hb⟩ ((memp' _).mpr (ip80_isUnitIn_of_le hRYQ hbu))
  have hdivt' : ∀ f ∈ I RY, f / t ∈ Q' := by
    intro f hf
    rw [hIRY] at hf
    unfold _root_.Desingularization.LogRegularModels.spanIn at hf
    rw [SetLike.mem_coe] at hf
    induction hf using Submodule.span_induction with
    | mem s hs => exact hCQ' (ip80_le_normalization (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)))
    | zero => rw [zero_div]; exact Q'.zero_mem
    | add x y _ _ hx hy => rw [add_div]; exact Q'.add_mem hx hy
    | smul r x _ hx =>
      show (r : K) * x / t ∈ Q'
      rw [mul_div_assoc]
      exact Q'.mul_mem (hRYQ' r.2) hx
  have htj' : t / j ∈ Q' := by
    obtain ⟨a, s, hs, he⟩ := ip80_frac_of_mem_locAt hp' (hdivt' j hjI)
    have hs0 : (s : K) ≠ 0 := (ip80_iu.mp ((memp' s).mp hs)).2.1
    have hju : _root_.Desingularization.LogRegularModels.IsUnitIn Q (j / t) := by
      rw [ip80_iu]
      refine ⟨hIR j hjI, div_ne_zero hj0 ht0, ?_⟩
      rw [inv_div]; exact hdivj t (hSI t htS)
    have ha : (a : K) = j / t * s := by rw [he]; field_simp
    have hau : a ∉ p' := (memp' a).mpr (by rw [ha]; exact ip80_isUnitIn_mul hju ((memp' s).mp hs))
    have ha0 : (a : K) ≠ 0 := (ip80_iu.mp ((memp' a).mp hau)).2.1
    have : t / j = (s : K) / a := by
      rw [ha]; field_simp
    rw [this]
    exact ip80_mem_locAt s a hau
  have hA0Q' : Algebra.adjoin k ((RY : Set K) ∪ (fun f => f / j) '' I RY) ≤ Q' := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hRYQ' hx
    · show f / j ∈ Q'
      have : f / j = f / t * (t / j) := by field_simp
      rw [this]
      exact Q'.mul_mem (hdivt' f hf) htj'
  have hAQ' : A ≤ Q' := by
    rw [hA]
    unfold _root_.Desingularization.LogRegularModels.normalization
    rw [Algebra.adjoin_le_iff]
    intro x hx
    exact Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.mem_of_isIntegral_of_mem_spec_normalize
      (A := C0) hQ'spec (ip80_isIntegral_mono hA0Q' hx)
  refine ⟨V, hV, hVY, S, hSf, hS, RY, hRYV, hRY, ip80_dom.mpr ⟨hRYQ, hnu⟩, hQl, t, htS, ht0, hSI t htS, hIR, ?_⟩
  refine SSP.spec_iff.mpr ⟨hQl, hCQ, ?_⟩
  intro x hx
  obtain ⟨a, s, hs, rfl⟩ := ip80_frac_of_mem_locAt hp hx
  obtain ⟨a1, s1, hs1, ha1⟩ := ip80_frac_of_mem_locAt hp' (hAQ' a.2)
  obtain ⟨a2, s2, hs2, ha2⟩ := ip80_frac_of_mem_locAt hp' (hAQ' s.2)
  have hsu : _root_.Desingularization.LogRegularModels.IsUnitIn Q (s : K) := ip80_unit_locAt s hs
  have hs1u := (memp' s1).mp hs1
  have hs2u := (memp' s2).mp hs2
  have h10 := (ip80_iu.mp hs1u).2.1
  have h20 := (ip80_iu.mp hs2u).2.1
  have hs0 := (ip80_iu.mp hsu).2.1
  have ha2e : (a2 : K) = s * s2 := by rw [ha2]; field_simp
  have ha2u : _root_.Desingularization.LogRegularModels.IsUnitIn Q (a2 : K) := by
    rw [ha2e]; exact ip80_isUnitIn_mul hsu hs2u
  have ha20 := (ip80_iu.mp ha2u).2.1
  refine ⟨(a1 : K) * s2, C.mul_mem a1.2 s2.2, (s1 : K) * a2, C.mul_mem s1.2 a2.2, ip80_isUnitIn_mul hs1u ha2u, ?_⟩
  rw [ha1, ha2]
  field_simp

private theorem ip80_point [Desingularization.PerfectBaseField k] {F : GradedExtension k K L}
    {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}
    (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D)
    {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V)
    (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {S : Set K} (hSf : S.Finite)
    (hS : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, I R = _root_.Desingularization.LogRegularModels.spanIn R S)
    {RY : Subalgebra k K} (hRY : RY ∈ _root_.Desingularization.LogRegularModels.spec V) {Q : Subalgebra k K}
    (hdQ : _root_.Desingularization.LogRegularModels.Dominates Q RY)
    {t : K} (htS : t ∈ S) (ht0 : t ≠ 0)
    (hQ : Q ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart V S t))
    (c : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart V S t) :
    ∃ Z : Subalgebra k L,
      Z ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y)
        (gradedIdeal F.embedding F.gradingElement Y J0 Jinf) ∧
      Z ∈ _root_.Desingularization.LogRegularModels.spec
        (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding Q (F.gradingElement / F.embedding t)) ∧
      LiesOver F.embedding Z Q ∧ LiesOver F.embedding Z RY ∧
      (_root_.Desingularization.LogRegularModels.IsUnitIn Z (F.gradingElement / F.embedding t) ↔
        _root_.Desingularization.LogRegularModels.IsUnitIn Q (c : K)) := by
  classical
  have SSP := Desingularization.WeakFactorization.BirationalCobordism.subalgebraSpectrum_properties (k := k)
  have hQ' := SSP.spec_iff.mp hQ
  have hQl := hQ'.1
  have hCQ : (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart V S t) ≤ Q := hQ'.2.1
  have hfrac := hQ'.2.2
  haveI : IsLocalRing Q := SSP.loc_iff.mp hQl
  have htr := Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.transcendental_coordinate_div F ht0
  set B' := Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart V S t)
    (F.gradingElement / F.embedding t) with hB'
  have hiB : ∀ a : (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart V S t), F.embedding (a : K) ∈ B' := fun a =>
    Algebra.subset_adjoin (Or.inl ⟨a, a.2, rfl⟩)
  have hνB : F.gradingElement / F.embedding t ∈ B' := Algebra.subset_adjoin (Or.inr rfl)
  let φ : B' →+* Q := (Subalgebra.inclusion hCQ).toRingHom.comp
    (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.evalParameter F.embedding (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart V S t) htr c)
  let P : Ideal B' := (IsLocalRing.maximalIdeal Q).comap φ
  haveI hP : P.IsPrime := Ideal.comap_isPrime _ _
  have memP : ∀ x : B', x ∉ P ↔ _root_.Desingularization.LogRegularModels.IsUnitIn Q ((φ x : Q) : K) := by
    intro x
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, ← SSP.isU_iff]
  have hφi : ∀ a : (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart V S t), ((φ ⟨F.embedding (a : K), hiB a⟩ : Q) : K) = a := by
    intro a
    show ((Subalgebra.inclusion hCQ
      (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.evalParameter F.embedding (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart V S t) htr c
        ⟨F.embedding (a : K), hiB a⟩) : Q) : K) = a
    rw [Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.evalParameter_map]
    rfl
  have hφν : ((φ ⟨F.gradingElement / F.embedding t, hνB⟩ : Q) : K) = c := by
    show ((Subalgebra.inclusion hCQ
      (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.evalParameter F.embedding (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart V S t) htr c
        ⟨F.gradingElement / F.embedding t, hνB⟩) : Q) : K) = c
    rw [Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.evalParameter_parameter]
    rfl
  set Z := _root_.Desingularization.LogRegularModels.localizationAt B' P with hZ
  have hZspec : Z ∈ _root_.Desingularization.LogRegularModels.spec B' := ip80_spec.mpr ⟨P, hP, rfl⟩
  have hZl := (SSP.spec_iff.mp hZspec).1
  have hB'Z : B' ≤ Z := ip80_le_locAt
  have hQZ : Q.map F.embedding ≤ Z := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfrac q hq
    have hbP : (⟨F.embedding b, hiB ⟨b, hb⟩⟩ : B') ∉ P := by
      rw [memP, hφi ⟨b, hb⟩]; exact hbu
    have := ip80_mem_locAt ⟨F.embedding a, hiB ⟨a, ha⟩⟩ ⟨F.embedding b, hiB ⟨b, hb⟩⟩ hbP
    simpa [map_div₀] using this
  have hLQ : LiesOver F.embedding Z Q := by
    unfold LiesOver
    refine ip80_dom.mpr ⟨hQZ, ?_⟩
    rintro x hx
    obtain ⟨hxm, hxnu⟩ := ip80_nu.mp hx
    refine ip80_nu.mpr ⟨hQZ hxm, fun hxu => hxnu ?_⟩
    obtain ⟨q, hq, rfl⟩ := hxm
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfrac q hq
    have hbP : (⟨F.embedding b, hiB ⟨b, hb⟩⟩ : B') ∉ P := by
      rw [memP, hφi ⟨b, hb⟩]; exact hbu
    have hbZ := ip80_unit_locAt (p := P) _ hbP
    have hb0 : b ≠ 0 := (ip80_iu.mp hbu).2.1
    have haZ : _root_.Desingularization.LogRegularModels.IsUnitIn Z (F.embedding a) := by
      have := ip80_isUnitIn_mul hxu hbZ
      have he : F.embedding (a / b) * F.embedding b = F.embedding a := by
        rw [← map_mul, div_mul_cancel₀ _ hb0]
      convert this using 2
      rw [← he]
      rfl
    have haP : (⟨F.embedding a, hiB ⟨a, ha⟩⟩ : B') ∉ P := by
      by_contra h
      exact Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties.not_isU_locAt_of_mem hP h haZ
    rw [memP, hφi ⟨a, ha⟩] at haP
    have hqu := ip80_isUnitIn_mul haP ((ip80_iu.mpr ⟨hbu.2.2, inv_ne_zero hb0, by rw [inv_inv]; exact hbu.1⟩))
    rw [ip80_iu] at hqu ⊢
    refine ⟨⟨a / b, by rw [div_eq_mul_inv]; exact hqu.1, rfl⟩, ?_, ?_⟩
    · rw [ne_eq, map_eq_zero]; rw [div_eq_mul_inv]; exact hqu.2.1
    · refine ⟨(a / b)⁻¹, by rw [div_eq_mul_inv]; exact hqu.2.2, by rw [map_inv₀]⟩
  refine ⟨Z, ?_, ?_, hLQ, liesOver_of_dominates F.embedding hLQ hdQ, ?_⟩
  · exact mem_normalizedBlowup_of_polynomialChart hH hV hVY hSf hS hRY hdQ htS ht0 hQ hZspec hLQ
  · refine SSP.spec_iff.mpr ⟨hZl, ?_, ?_⟩
    · unfold Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | hx)
      · exact hQZ hx
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]; exact hB'Z hνB
    · intro x hx
      obtain ⟨a, s, hs, rfl⟩ := ip80_frac_of_mem_locAt hP hx
      have hB'B : B' ≤ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter F.embedding Q
          (F.gradingElement / F.embedding t) := by
        unfold Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter
        exact Algebra.adjoin_mono (Set.union_subset_union_left _ (Subalgebra.map_mono hCQ))
      exact ⟨a, hB'B a.2, s, hB'B s.2, ip80_unit_locAt s hs, rfl⟩
  · constructor
    · intro hu
      by_contra hc
      have hνP : (⟨F.gradingElement / F.embedding t, hνB⟩ : B') ∈ P := by
        by_contra h
        rw [memP, hφν] at h
        exact hc h
      exact Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties.not_isU_locAt_of_mem hP hνP hu
    · intro hc
      have hνP : (⟨F.gradingElement / F.embedding t, hνB⟩ : B') ∉ P := by
        rw [memP, hφν]; exact hc
      exact ip80_unit_locAt _ hνP

theorem principal_pull_weightedPower {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d e b y p : ℕ} {Y : _root_.Desingularization.LogRegularModels.Model k K} {Q RY : Subalgebra k K}
    (hYv : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hRY : RY ∈ Y) (hQl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra Q) (hdQ : _root_.Desingularization.LogRegularModels.Dominates Q RY) {t g gb : K}
    (ht0 : t ≠ 0) (hg0 : g ≠ 0) (hgb0 : gb ≠ 0) (hg : g ∈ E 0 RY) (hgb : gb ∈ E b RY) (hbn : b ≤ n)
    (hd : d = p + y) (he : e = b * y) (hA : ∀ a ≤ n, ∀ x ∈ E a RY, x * t ^ a / g ∈ Q)
    (hu : g / (gb * t ^ b) ∈ Q) : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback Y (coefficientPower E n d e)) Q := by
  classical
  subst hd
  subst he
  have hg1 : g ∈ coefficientPower E n 1 0 RY := by
    have h := InvariantCharts.prod_mem_coeffPower_of_mem (E := E) (n := n) (d := 1) (e := 0) (R := RY)
      (fun _ => 0) (fun _ => Nat.zero_le _) (by simp) (fun _ => g) (fun _ => hg)
    simpa using h
  have hgb1 : gb ∈ coefficientPower E n 1 b RY := by
    have h := InvariantCharts.prod_mem_coeffPower_of_mem (E := E) (n := n) (d := 1) (e := b) (R := RY)
      (fun _ => b) (fun _ => hbn) (by simp) (fun _ => gb) (fun _ => hgb)
    simpa using h
  have hgen : g ^ p * gb ^ y ∈ coefficientPower E n (p + y) (b * y) RY := by
    have h := InvariantCharts.mul_mem_coeffPower (InvariantCharts.pow_mem_weightedPower hg1 p)
      (InvariantCharts.pow_mem_weightedPower hgb1 y)
    have hd' : p * 1 + y * 1 = p + y := by omega
    have he' : p * 0 + y * b = b * y := by rw [Nat.mul_zero, Nat.zero_add, Nat.mul_comm]
    rw [hd', he'] at h
    exact h
  refine ⟨g ^ p * gb ^ y, ?_⟩
  unfold _root_.Desingularization.LogRegularModels.pullback _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨R1, hR1, hdR1, hf⟩
    have hR1eq : R1 = RY :=
      (Desingularization.WeakFactorization.BirationalCobordism.variety_properties (k := k)).dom_eq hYv hR1 hRY hQl hdR1 hdQ
    rw [hR1eq] at hf
    unfold coefficientPower _root_.Desingularization.LogRegularModels.spanIn at hf
    rw [SetLike.mem_coe] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, haN, hae, gl, hgl, rfl⟩ := hx
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨⟨(∏ l, (gl l * t ^ a l / g)) * (g / (gb * t ^ b)) ^ y,
        Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun l _ => hA _ (haN l) _ (hgl l)) (Subalgebra.pow_mem _ hu _)⟩, ?_⟩
      show ((∏ l, (gl l * t ^ a l / g)) * (g / (gb * t ^ b)) ^ y) * (g ^ p * gb ^ y) = ∏ l, gl l
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hae, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      simp only [div_eq_mul_inv, mul_pow, inv_pow, mul_inv]
      field_simp
      ring
    | zero => exact zero_mem _
    | add u v _ _ hu' hv' => exact add_mem hu' hv'
    | smul r u _ hu' =>
      rw [SetLike.mem_coe] at hu' ⊢
      exact Submodule.smul_mem _ (⟨(r : K), hdQ.1 r.2⟩ : Q) hu'
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨RY, hRY, hdQ, hgen⟩

theorem weightedPowerPrincipalOnBlowup (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.WeakFactorization.CobordismEnds.WeightedPowerPrincipalOnBlowup k := by
  intro K L _ _ _ _ F Y I a₀ b₀ J0 Jinf D hH hE hD d e hdv hd0 he Q hQ
  obtain ⟨V, hV, hVY, S, hSf, hS, RY, hRYV, hRY, hdQ, hQl, t, htS, ht0, htI, hIR, hQC⟩ := ip80_chart hH hQ
  obtain ⟨Z0, hZ0B, hZ0, ho0, hoY0, hw0⟩ := ip80_point hH hV hVY hSf hS hRYV hdQ htS ht0 hQC 0
  obtain ⟨Z1, hZ1B, hZ1, ho1, hoY1, hw1⟩ := ip80_point hH hV hVY hSf hS hRYV hdQ htS ht0 hQC 1
  have hw0' : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn Z0 (F.gradingElement / F.embedding t) := by
    rw [hw0]
    intro h
    exact (ip80_iu.mp h).2.1 (by simp)
  have hw1' : _root_.Desingularization.LogRegularModels.IsUnitIn Z1 (F.gradingElement / F.embedding t) := by
    rw [hw1]
    simpa using (ip80_isUnitIn_one (R := Q))
  obtain ⟨g, gb, b, hb1, hbN, hg0, hgb0, hg, hgb, hA, hu⟩ :=
    exists_weight_generators_of_two_points hH hE hD hRY htI ht0 hIR hZ0B hZ0 ho0 hoY0 hw0' hZ1B hZ1 ho1 hoY1 hw1'
  have hde : d = 2 * e := by
    have h : (d : ℚ) = 2 * e := by rw [he]; ring
    exact_mod_cast h
  have hfe : (a₀ + b₀ + 1).factorial ∣ e := by
    rw [hde] at hdv
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdv
  obtain ⟨y, hy⟩ := (Nat.dvd_factorial hb1 hbN).trans hfe
  have hye : y ≤ e := by
    rw [hy]
    exact Nat.le_mul_of_pos_left y hb1
  exact principal_pull_weightedPower (n := a₀ + b₀ + 1) (d := d) (e := e) (b := b) (y := y) (p := d - y)
    hH.is_variety hRY hQl hdQ ht0 hg0 hgb0 hg hgb hbN (by omega) hy hA hu

end Desingularization.WeakFactorization.CobordismEnds
