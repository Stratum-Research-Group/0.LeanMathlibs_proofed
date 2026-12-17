import Desingularization.WeakFactorization.Cobordism.DegreeCharts.LevelIdeals
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegral
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Cobordism.DegreeCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem normalize_le {X R : Subalgebra k L} (h : X ≤ R) (hR : ∀ x : L, IsIntegral R x → x ∈ R) : _root_.Desingularization.LogRegularModels.normalization X ≤ R := by
  show Algebra.adjoin k {x | IsIntegral X x} ≤ R
  refine Algebra.adjoin_le ?_
  intro x hx
  have hx' : IsIntegral X x := hx
  apply hR
  let _ : Algebra X R := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have _ : IsScalarTower X R L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact IsIntegral.tower_top hx'

private theorem ratLoc_isUnitIn_one (R : Subalgebra k L) : _root_.Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

private theorem ratLoc_isUnitIn_mul {R : Subalgebra k L} {a b : L} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a)
    (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

private theorem ratLoc_not_mem_comap_iff {A R' : Subalgebra k L} (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hAR : A ≤ R') (b : A) :
    b ∉ Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal hAR hR' ↔ _root_.Desingularization.LogRegularModels.IsUnitIn R' (b : L) := by
  have _ : IsLocalRing R' := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isLocalRing_of_isLocalSubalgebra hR'
  rw [Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, not_not]
  constructor
  · intro hu
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hu
    have hc' : (b : L) * (c : L) = 1 := by
      have := congrArg (fun y : R' => (y : L)) hc
      simpa using this
    refine ⟨hAR b.2, left_ne_zero_of_mul_eq_one hc', ?_⟩
    rw [← eq_inv_of_mul_eq_one_right hc']
    exact c.2
  · rintro ⟨_, hb0, hbi⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨(b : L)⁻¹, hbi⟩, ?_⟩
    apply Subtype.ext
    simp [hb0]

private theorem ratLoc_exists_eq_mul_inv {A R' : Subalgebra k L} (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hAR : A ≤ R') {t : L}
    (ht : t ∈ _root_.Desingularization.LogRegularModels.localizationAt A (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal hAR hR')) :
    ∃ a ∈ A, ∃ s ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R' s ∧ t = a * s⁻¹ := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt at ht
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨x, hx, 1, A.one_mem, ratLoc_isUnitIn_one R', by simp⟩
    · exact ⟨1, A.one_mem, b, b.2, (ratLoc_not_mem_comap_iff hR' hAR b).1 hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap k L r, A.algebraMap_mem r, 1, A.one_mem, ratLoc_isUnitIn_one R', by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, s, hs, hsu, rfl⟩ := hx
    obtain ⟨a', ha', s', hs', hsu', rfl⟩ := hy
    have h1 := hsu.2.1
    have h2 := hsu'.2.1
    refine ⟨a * s' + a' * s, A.add_mem (A.mul_mem ha hs') (A.mul_mem ha' hs), s * s', A.mul_mem hs hs',
      ratLoc_isUnitIn_mul hsu hsu', ?_⟩
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, s, hs, hsu, rfl⟩ := hx
    obtain ⟨a', ha', s', hs', hsu', rfl⟩ := hy
    refine ⟨a * a', A.mul_mem ha ha', s * s', A.mul_mem hs hs', ratLoc_isUnitIn_mul hsu hsu', ?_⟩
    rw [mul_inv]; ring

theorem isUnitIn_localization {A R' : Subalgebra k L} (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hAR : A ≤ R') {t : L}
    (ht : t ∈ _root_.Desingularization.LogRegularModels.localizationAt A (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal hAR hR')) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R' t) : _root_.Desingularization.LogRegularModels.IsUnitIn (_root_.Desingularization.LogRegularModels.localizationAt A (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal hAR hR')) t := by
  obtain ⟨a, ha, s, hs, hsu, rfl⟩ := ratLoc_exists_eq_mul_inv hR' hAR ht
  have hs0 : s ≠ 0 := hsu.2.1
  have ht0 : a * s⁻¹ ≠ 0 := hu.2.1
  have hau : _root_.Desingularization.LogRegularModels.IsUnitIn R' a := by
    have := ratLoc_isUnitIn_mul hu hsu
    rwa [inv_mul_cancel_right₀ hs0] at this
  refine ⟨ht, ht0, ?_⟩
  rw [mul_inv, inv_inv, mul_comm]
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hs))
    (Algebra.subset_adjoin (Or.inr ⟨⟨a, ha⟩, (ratLoc_not_mem_comap_iff hR' hAR ⟨a, ha⟩).2 hau, rfl⟩))

theorem localization_le {A R' : Subalgebra k L} (hR' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hAR : A ≤ R') : _root_.Desingularization.LogRegularModels.localizationAt A (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.comapMaximalIdeal hAR hR') ≤ R' := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  refine Algebra.adjoin_le (Set.union_subset (fun x hx => hAR hx) ?_)
  rintro x ⟨b, hb, rfl⟩
  exact ((ratLoc_not_mem_comap_iff hR' hAR b).1 hb).2.2

theorem prod_mem_pow {R : Subalgebra k L} (M : Submodule R L) : ∀ (d : ℕ) (x : Fin d → L), (∀ l, x l ∈ M) →
    ∏ l, x l ∈ M ^ d := by
  intro d
  induction d with
  | zero =>
    intro x _
    rw [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | succ d ih =>
    intro x hx
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (hx 0) (ih _ fun l => hx _)

theorem span_singleton_pow {R : Subalgebra k L} (x : L) : ∀ d : ℕ, (span R {x} : Submodule R L) ^ d = span R {x ^ d} := by
  intro d
  induction d with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ d ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]

theorem spanIn_singleton_eq_of_ratios {R : Subalgebra k L} {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : x / y ∈ R)
    (h2 : y / x ∈ R) : _root_.Desingularization.LogRegularModels.spanIn R {x} = _root_.Desingularization.LogRegularModels.spanIn R {y} := by
  have key : ∀ {u v : L}, v ≠ 0 → u / v ∈ R → (span R {u} : Submodule R L) ≤ span R {v} := by
    intro u v hv huv
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨⟨u / v, huv⟩, by rw [Subalgebra.smul_def, smul_eq_mul]; exact div_mul_cancel₀ u hv⟩
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [le_antisymm (key hy h1) (key hx h2)]

section
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

theorem ratio_mem_of_degreeChart_le (H : _root_.Desingularization.WeakFactorization.BirationalCobordism.CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V)
    (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {d : ℕ} (a : Fin d → ℕ) (ha : ∀ l, a l ≤ a₀ + b₀ + 1) (g : Fin d → K)
    (hg : ∀ l, g l ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) (a l))) (hg0 : ∀ l, g l ≠ 0) (l₀ : Fin d)
    {R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec V) {T : Subalgebra k L}
    (hA0 : degreeChart F.embedding F.gradingElement V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (∏ l, (F.embedding (g l) * F.gradingElement ^ a l)) ≤ T)
    (hRT : R.map F.embedding ≤ T) {c : ℕ} (hc : c ≤ a₀ + b₀ + 1) {x : K} (hx : x ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R) :
    F.embedding x * F.gradingElement ^ c / (F.embedding (g l₀) * F.gradingElement ^ a l₀) ∈ T := by
  have hz : F.gradingElement ≠ 0 := fun h0 => F.3 (by rw [h0]; exact isAlgebraic_zero)
  rw [levelIdeal_eq_spanIn_sections H hV hVY hc R hR] at hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx
  induction hx using Submodule.span_induction with
  | mem s hs =>
    exact hA0 (ratio_mem_degreeChart F.embedding hz V _ (a₀ + b₀ + 1) d a ha g hg hg0 l₀ hc hs)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, add_mul, add_div]
    exact T.add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc, mul_div_assoc]
    exact T.mul_mem (hRT (Subalgebra.mem_map.mpr ⟨r, r.2, rfl⟩)) hx

theorem mem_pow_of_mem_homogeneousPart {V : Subalgebra k K} (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {d : ℕ} {R' : Subalgebra k L} {R : Subalgebra k K}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec V) (o : _root_.Desingularization.WeakFactorization.BirationalCobordism.LiesOver F.embedding R' R) {f : L}
    (hf : f ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.homogeneousSections F.embedding F.gradingElement V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d) :
    f ∈ Desingularization.SemistableReduction.BallPresentations.powIdeal (_root_.Desingularization.WeakFactorization.BirationalCobordism.extendedIdeal F.embedding F.gradingElement Y (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1)) d R' := by
  obtain ⟨e, -, g, hg, rfl⟩ := hf
  have hRR' : R.map F.embedding ≤ R' := o.1
  unfold Desingularization.SemistableReduction.BallPresentations.powIdeal
    _root_.Desingularization.WeakFactorization.BirationalCobordism.extendedIdeal
    _root_.Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq, SetLike.mem_coe]
  have hgR := hg.2 R hR
  clear hg
  unfold _root_.Desingularization.WeakFactorization.BirationalCobordism.coefficientPower
    _root_.Desingularization.LogRegularModels.spanIn at hgR
  induction hgR using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, rfl, h, hh, rfl⟩ := hy
    rw [map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine prod_mem_pow _ d _ (fun l => Submodule.subset_span ?_)
    refine ⟨b l, hb l, R, hVY hR, o, h l, hh l, ?_⟩
    rw [one_mul, zpow_natCast]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, add_mul]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc]
    have hr : F.embedding (r : K) ∈ R' := hRR' (Subalgebra.mem_map.mpr ⟨r, r.2, rfl⟩)
    have := Submodule.smul_mem _ (⟨F.embedding (r : K), hr⟩ : R') hx
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

end
end Desingularization.WeakFactorization.Cobordism.DegreeCharts
