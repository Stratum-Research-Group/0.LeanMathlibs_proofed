import Desingularization.FunctorialResolution.JetTubes.ValuationCenters.Representatives
import Desingularization.SemistableReduction.LogChartAlgebra.ValuationSubalgebras
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.SupremumNorms
import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.ValuationCenters

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution Desingularization.FunctorialResolution.JetTubes.SmoothCovers MvPolynomial

variable {k : Type u} [Field k] {V : Type} {κ : Type u} [Field κ] [Algebra k κ]

def hahnMaximalIdeal (κ : Type u) [Field κ] : Ideal (HahnRing κ) where
  carrier := {x | hahnNorm x < 1}
  add_mem' {x y} hx hy := lt_of_le_of_lt (hahnNorm_add_le_max x y) (max_lt hx hy)
  zero_mem' := by show hahnNorm (0 : HahnRing κ) < 1; rw [hahnNorm_zero]; exact one_pos
  smul_mem' c x hx := by
    show hahnNorm (c * x) < 1
    have hx' : hahnNorm x < 1 := hx
    rw [hahnNorm_mul]
    calc hahnNorm c * hahnNorm x ≤ 1 * hahnNorm x := mul_le_mul_of_nonneg_right (hahnNorm_le_one c) (hahnNorm_nonneg x)
      _ < 1 := by rw [one_mul]; exact hx'

theorem mem_hahnMaximalIdeal {x : HahnRing κ} : x ∈ hahnMaximalIdeal κ ↔ hahnNorm x < 1 := by
  exact Iff.rfl

instance hahnMaximalIdeal_isPrime : (hahnMaximalIdeal κ).IsPrime := by
  refine ⟨fun h => ?_, fun {x y} h => ?_⟩
  · have : hahnNorm (1 : HahnRing κ) < 1 := mem_hahnMaximalIdeal.1 ((Ideal.eq_top_iff_one _).1 h)
    rw [hahnNorm_one] at this
    exact lt_irrefl _ this
  · by_contra hc
    obtain ⟨hx, hy⟩ := not_or.1 hc
    have hx1 : hahnNorm x = 1 := le_antisymm (hahnNorm_le_one x) (not_lt.1 fun h' => hx (mem_hahnMaximalIdeal.2 h'))
    have hy1 : hahnNorm y = 1 := le_antisymm (hahnNorm_le_one y) (not_lt.1 fun h' => hy (mem_hahnMaximalIdeal.2 h'))
    have hxy := mem_hahnMaximalIdeal.1 h
    rw [hahnNorm_mul, hx1, hy1, one_mul] at hxy
    exact lt_irrefl _ hxy

theorem isUnit_of_not_mem_hahnMaximalIdeal {x : HahnRing κ} (h : x ∉ hahnMaximalIdeal κ) : IsUnit x := by
  exact isUnit_iff_hahnNorm_eq_one.2
    (le_antisymm (hahnNorm_le_one x) (not_lt.1 fun h' => h (mem_hahnMaximalIdeal.2 h')))

theorem represents_neg {φ : MvPolynomial V k →ₐ[k] HahnRing κ} {f : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V} {w : HahnRing κ} (h : Represents φ f w) :
    Represents φ (-f) (-w) := by
  obtain ⟨P, Q, hQ, hf, hw⟩ := h
  refine ⟨-P, Q, hQ, ?_, ?_⟩
  · rw [map_neg, neg_mul, hf]
  · rw [map_neg, neg_mul, hw]

def valuationSubalgebra (φ : MvPolynomial V k →ₐ[k] HahnRing κ) : Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) where
  carrier := {f | ∃ w, Represents φ f w}
  mul_mem' := by rintro a b ⟨w, h⟩ ⟨u, h'⟩; exact ⟨_, represents_mul h h'⟩
  add_mem' := by rintro a b ⟨w, h⟩ ⟨u, h'⟩; exact ⟨_, represents_add h h'⟩
  algebraMap_mem' c := ⟨_, represents_algebraMap φ c⟩

theorem mem_valuationSubalgebra {φ : MvPolynomial V k →ₐ[k] HahnRing κ} {f : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V} :
    f ∈ valuationSubalgebra φ ↔ ∃ w, Represents φ f w := by
  exact Iff.rfl

theorem isUnitIn_valuationSubalgebra_of_represents {φ : MvPolynomial V k →ₐ[k] HahnRing κ} {f : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V} {w : HahnRing κ} (h : Represents φ f w)
    (hw : IsUnit w) : _root_.Desingularization.LogRegularModels.IsUnitIn (valuationSubalgebra φ) f := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨mem_valuationSubalgebra.2 ⟨w, h⟩, ne_zero_of_represents h hw.ne_zero,
    mem_valuationSubalgebra.2 ⟨_, represents_inv h hw.mul_val_inv⟩⟩

theorem isLocal_valuationSubalgebra (φ : MvPolynomial V k →ₐ[k] HahnRing κ) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (valuationSubalgebra φ) := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra
  intro x hx
  obtain ⟨w, hw⟩ := mem_valuationSubalgebra.1 hx
  by_cases hm : w ∈ hahnMaximalIdeal κ
  · right
    have h1 : Represents φ (1 - x) (1 - w) := by
      have := represents_add (represents_one φ) (represents_neg hw)
      rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at this
    refine isUnitIn_valuationSubalgebra_of_represents h1
      (isUnit_of_not_mem_hahnMaximalIdeal fun h1m => ?_)
    have h1mem : (1 : HahnRing κ) ∈ hahnMaximalIdeal κ := by
      simpa using add_mem h1m hm
    exact hahnMaximalIdeal_isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1mem)
  · left
    exact isUnitIn_valuationSubalgebra_of_represents hw (isUnit_of_not_mem_hahnMaximalIdeal hm)

private theorem exists_eq_mul_inv_of_mem_localizationAt (A : Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) (p : Ideal A)
    (hp : p.IsPrime) {x : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V} (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) :
    ∃ a s : A, s ∉ p ∧ x = (a : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) * (s : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)⁻¹ := by
  have hne : ∀ s : A, s ∉ p → (s : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ≠ 0 := fun s hs h0 =>
    hs (by rw [show s = 0 from Subtype.ext h0]; exact p.zero_mem)
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hmul : ∀ s t : A, s ∉ p → t ∉ p → s * t ∉ p := fun s t hs ht hst =>
    (hp.mem_or_mem hst).elim hs ht
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨c, t, ht, rfl⟩ := hz
    refine ⟨a * t + c * s, s * t, hmul s t hs ht, ?_⟩
    have hs0 := hne s hs
    have ht0 := hne t ht
    push_cast
    field_simp
  | mul x z _ _ hx hz =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨c, t, ht, rfl⟩ := hz
    refine ⟨a * c, s * t, hmul s t hs ht, ?_⟩
    push_cast
    rw [mul_inv]
    ring

theorem valuationSubalgebra_dominates_localization (A : Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) (φ : MvPolynomial V k →ₐ[k] HahnRing κ) (y : A →ₐ[k] HahnRing κ)
    (hrep : ∀ a : A, Represents φ a (y a)) : _root_.Desingularization.LogRegularModels.Dominates (valuationSubalgebra φ) (_root_.Desingularization.LogRegularModels.localizationAt A ((hahnMaximalIdeal κ).comap y)) := by
  have hp : ((hahnMaximalIdeal κ).comap y).IsPrime := inferInstance
  have hunit : ∀ b : A, b ∉ (hahnMaximalIdeal κ).comap y → IsUnit (y b) := fun b hb =>
    isUnit_of_not_mem_hahnMaximalIdeal fun h => hb (Ideal.mem_comap.2 h)
  have hle : _root_.Desingularization.LogRegularModels.localizationAt A ((hahnMaximalIdeal κ).comap y) ≤ valuationSubalgebra φ := by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact mem_valuationSubalgebra.2 ⟨_, hrep ⟨x, hx⟩⟩
    · exact mem_valuationSubalgebra.2 ⟨_, represents_inv (hrep b) (hunit b hb).mul_val_inv⟩
  unfold _root_.Desingularization.LogRegularModels.Dominates
  refine ⟨hle, ?_⟩
  rintro x ⟨hxB, hxU⟩
  refine ⟨hle hxB, fun hO => hxU ?_⟩
  obtain ⟨a, s, hs, rfl⟩ := exists_eq_mul_inv_of_mem_localizationAt A _ hp hxB
  obtain ⟨-, hne, hinv⟩ := hO
  obtain ⟨w', hw'⟩ := mem_valuationSubalgebra.1 hinv
  have hus := hunit s hs
  have hx : Represents φ ((a : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) * (s : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)⁻¹) (y a * ↑hus.unit⁻¹) :=
    represents_mul (hrep a) (represents_inv (hrep s) hus.mul_val_inv)
  have h1 := represents_mul hx hw'
  rw [mul_inv_cancel₀ hne] at h1
  have h1' : y a * ↑hus.unit⁻¹ * w' = 1 := represents_unique h1 (represents_one φ)
  have hya : IsUnit (y a) := isUnit_iff_exists_inv.2 ⟨↑hus.unit⁻¹ * w', by rw [← mul_assoc]; exact h1'⟩
  have ha : a ∉ (hahnMaximalIdeal κ).comap y := fun h =>
    lt_irrefl (1 : ℝ) (by
      have := mem_hahnMaximalIdeal.1 (Ideal.mem_comap.1 h)
      rwa [isUnit_iff_hahnNorm_eq_one.1 hya] at this)
  refine ⟨hxB, hne, ?_⟩
  rw [mul_inv, inv_inv, mul_comm]
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl s.2))
    (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))

theorem center_eq (W : _root_.Desingularization.LogRegularModels.Model k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (A A' : Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V))
    (hAW : _root_.Desingularization.LogRegularModels.spec A ⊆ W)
    (hA'W : _root_.Desingularization.LogRegularModels.spec A' ⊆ W) (φ : MvPolynomial V k →ₐ[k] HahnRing κ) (y : A →ₐ[k] HahnRing κ) (y' : A' →ₐ[k] HahnRing κ)
    (hrep : ∀ a : A, Represents φ a (y a)) (hrep' : ∀ a : A', Represents φ a (y' a)) :
    _root_.Desingularization.LogRegularModels.localizationAt A ((hahnMaximalIdeal κ).comap y) = _root_.Desingularization.LogRegularModels.localizationAt A' ((hahnMaximalIdeal κ).comap y') := by
  obtain ⟨O, hOv, hOd⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isValuationSubalgebra_dominates
      (isLocal_valuationSubalgebra φ)
  have htrans : ∀ R : Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V),
      _root_.Desingularization.LogRegularModels.Dominates (valuationSubalgebra φ) R → _root_.Desingularization.LogRegularModels.Dominates O R := fun R h =>
    ⟨h.1.trans hOd.1, h.2.trans hOd.2⟩
  exact hW.2 _ (hAW ⟨_, inferInstance, rfl⟩) _ (hA'W ⟨_, inferInstance, rfl⟩) O hOv
    (htrans _ (valuationSubalgebra_dominates_localization A φ y hrep))
    (htrans _ (valuationSubalgebra_dominates_localization A' φ y' hrep'))

theorem exists_clear_denominators_span (A' : Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) (p : Ideal A') (hp : p.IsPrime) (S : Set (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V))
    (hSA : S ⊆ A') {f : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V} (hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn (_root_.Desingularization.LogRegularModels.localizationAt A' p) S) :
    ∃ b : A', b ∉ p ∧ ∃ g : A', g ∈ Ideal.span {a : A' | (a : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ∈ S} ∧
      (b : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) * f = g := by
  have h1 : (1 : A') ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hmul : ∀ s t : A', s ∉ p → t ∉ p → s * t ∉ p := fun s t hs ht hst =>
    (hp.mem_or_mem hst).elim hs ht
  have hne : ∀ s : A', s ∉ p → (s : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ≠ 0 := fun s hs h0 =>
    hs (by rw [show s = 0 from Subtype.ext h0]; exact p.zero_mem)
  have hf' : f ∈ Submodule.span (_root_.Desingularization.LogRegularModels.localizationAt A' p) S := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx =>
    exact ⟨1, h1, ⟨x, hSA hx⟩, Ideal.subset_span (show ((⟨x, hSA hx⟩ : A') : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ∈ S from hx),
      by simp⟩
  | zero => exact ⟨1, h1, 0, zero_mem _, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨b, hb, g, hg, hbx⟩ := hx
    obtain ⟨b', hb', g', hg', hbz⟩ := hz
    refine ⟨b * b', hmul b b' hb hb', b' * g + b * g',
      add_mem (Ideal.mul_mem_left _ _ hg) (Ideal.mul_mem_left _ _ hg'), ?_⟩
    push_cast
    rw [← hbx, ← hbz]
    ring
  | smul c x _ hx =>
    obtain ⟨b, hb, g, hg, hbx⟩ := hx
    obtain ⟨a, s, hs, hc⟩ := exists_eq_mul_inv_of_mem_localizationAt A' p hp c.2
    refine ⟨s * b, hmul s b hs hb, a * g, Ideal.mul_mem_left _ _ hg, ?_⟩
    have hs0 := hne s hs
    rw [Subalgebra.smul_def, hc]
    push_cast
    rw [← hbx, smul_eq_mul]
    field_simp

theorem chart_comparison (W : _root_.Desingularization.LogRegularModels.Model k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (A A' : Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V))
    (hAW : _root_.Desingularization.LogRegularModels.spec A ⊆ W)
    (hA'ch : Desingularization.LogRegularModels.IsAffineChart A') (hA'W : _root_.Desingularization.LogRegularModels.spec A' ⊆ W) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J)
    (φ : MvPolynomial V k →ₐ[k] HahnRing κ) (y : A →ₐ[k] HahnRing κ) (y' : A' →ₐ[k] HahnRing κ)
    (hrep : ∀ a : A, Represents φ a (y a)) (hrep' : ∀ a : A', Represents φ a (y' a)) :
    setNorm y {a : A | (a : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J A} ≤
      setNorm y' {a : A' | (a : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J A'} := by
  obtain ⟨S, -, hSA', -, hJS⟩ := hJ A' hA'ch hA'W
  have hp' : ((hahnMaximalIdeal κ).comap y').IsPrime := inferInstance
  have hR0 : _root_.Desingularization.LogRegularModels.localizationAt A' ((hahnMaximalIdeal κ).comap y') ∈ _root_.Desingularization.LogRegularModels.spec A' :=
    ⟨_, hp', rfl⟩
  have hSgs : ∀ s ∈ S, s ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J A' :=
    fun s hs => by
      show s ∈ A' ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A', s ∈ J R
      exact ⟨hSA' hs, fun R hR => by rw [hJS R hR]; exact Submodule.subset_span hs⟩
  have hM0 := supNorm_nonneg y' {a : A' | (a : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J A'}
  have hspan : ∀ g ∈ Ideal.span {a : A' | (a : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ∈ S},
      hahnNorm (y' g) ≤ setNorm y' {a : A' | (a : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J A'} := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact le_supNorm y' (hSgs _ hx)
    | zero => rw [map_zero, hahnNorm_zero]; exact hM0
    | add x z _ _ hx hz => rw [map_add]; exact (hahnNorm_add_le_max _ _).trans (max_le hx hz)
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul, hahnNorm_mul]
      calc hahnNorm (y' c) * hahnNorm (y' x) ≤ 1 * hahnNorm (y' x) :=
            mul_le_mul_of_nonneg_right (hahnNorm_le_one _) (hahnNorm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hx
  apply supNorm_le y hM0
  intro a ha
  have haJ : (a : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ∈ J (_root_.Desingularization.LogRegularModels.localizationAt A ((hahnMaximalIdeal κ).comap y)) :=
    ha.2 _ ⟨_, inferInstance, rfl⟩
  rw [center_eq W hW A A' hAW hA'W φ y y' hrep hrep', hJS _ hR0] at haJ
  obtain ⟨b, hb, g, hg, hbg⟩ := exists_clear_denominators_span A' _ hp' S hSA' haJ
  have hub : IsUnit (y' b) :=
    isUnit_of_not_mem_hahnMaximalIdeal fun h => hb (Ideal.mem_comap.2 h)
  have hrg := represents_mul (hrep' b) (hrep a)
  rw [hbg] at hrg
  have hyg : y' g = y' b * y a := represents_unique (hrep' g) hrg
  have hng : hahnNorm (y' g) = hahnNorm (y a) := by
    rw [hyg, hahnNorm_mul, isUnit_iff_hahnNorm_eq_one.1 hub, one_mul]
  rw [← hng]
  exact hspan g hg

theorem coherent_of_charts (W : _root_.Desingularization.LogRegularModels.Model k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {ι : Type} (Ach : ι → Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V))
    (hco : ∀ i v, coord k v ∈ Ach i) (vT : V) (hch : ∀ i, Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ _root_.Desingularization.LogRegularModels.spec (Ach i) ⊆ W)
    (hT : ∀ R ∈ W, (coord k vT)⁻¹ ∈ R → ∃ (B : Subalgebra k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)),
      B = Algebra.adjoin k (Set.range (fun v : V => coord k v) ∪ {(coord k vT)⁻¹}) ∧ R ∈ _root_.Desingularization.LogRegularModels.spec B)
    (J : _root_.Desingularization.LogRegularModels.IdealSheaf k (_root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V)) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) (i i' : ι) (y : Ach i →ₐ[k] HahnRing κ) (y' : Ach i' →ₐ[k] HahnRing κ)
    (hyy : ∀ v, y ⟨_, hco i v⟩ = y' ⟨_, hco i' v⟩) (hyT : y ⟨_, hco i vT⟩ ≠ 0) :
    setNorm y {a : Ach i | (a : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i)} =
      setNorm y' {a : Ach i' | (a : _root_.Desingularization.FunctorialResolution.JetTubes.ValuationCenters.FunctionField k V) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i')} := by
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial V k →ₐ[k] HahnRing κ,
      φ = y.comp (polynomialMap (Ach i) (hco i)) := ⟨_, rfl⟩
  have hφ' : y'.comp (polynomialMap (Ach i') (hco i')) = φ := by
    rw [hφ]
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, polynomialMap, aeval_X]
    exact (hyy v).symm
  have hyT' : y' ⟨_, hco i' vT⟩ ≠ 0 := by rw [← hyy vT]; exact hyT
  have hrep : ∀ a : Ach i, Represents φ a (y a) := by
    rw [hφ]; exact represents_of_mem W (Ach i) (hco i) (hch i).2 vT hT y hyT
  have hrep' : ∀ a : Ach i', Represents φ a (y' a) := by
    rw [← hφ']; exact represents_of_mem W (Ach i') (hco i') (hch i').2 vT hT y' hyT'
  exact le_antisymm
    (chart_comparison W hW (Ach i) (Ach i') (hch i).2 (hch i').1 (hch i').2 J hJ φ y y' hrep hrep')
    (chart_comparison W hW (Ach i') (Ach i) (hch i').2 (hch i).1 (hch i).2 J hJ φ y' y hrep' hrep)

end Desingularization.FunctorialResolution.JetTubes.ValuationCenters
