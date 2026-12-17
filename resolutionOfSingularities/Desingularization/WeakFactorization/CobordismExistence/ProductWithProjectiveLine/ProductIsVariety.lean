import Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.CentersAndAdjoinedElements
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

theorem mem_product_iff (i : K →ₐ[k] L) (z : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (R' : Subalgebra k L) :
    R' ∈ productWithProjectiveLine i z Y ↔ ∃ R ∈ Y, (R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i R z) ∨ R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i R z⁻¹)) ∧ LiesOver i R' R := by
  simp only [productWithProjectiveLine, Set.mem_ofPred_eq, adjoinElement_eq_adjoin]

private theorem pwpl_ne_zero {M : Type u} [Field M] [Algebra k M] {R : Subalgebra k M} {x : M}
    (h : _root_.Desingularization.LogRegularModels.IsUnitIn R x) : x ≠ 0 := by
  obtain ⟨-, h0, -⟩ := h
  exact h0

theorem exists_unit_mul_mem_adjoinElement (i : K →ₐ[k] L) {A R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) (v : L) {y : L} (hy : y ∈ adjoinElement i R v) :
    ∃ c ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R c ∧ i c * y ∈ adjoinElement i A v := by
  obtain ⟨-, hloc⟩ := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR
  obtain ⟨-, hfac⟩ := hloc
  rw [adjoinElement_eq_adjoin] at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
      obtain ⟨a, ha, b, hb, hbu, hrab⟩ := hfac r hr
      have hb0 : b ≠ 0 := pwpl_ne_zero hbu
      refine ⟨b, hb, hbu, ?_⟩
      have hbr : b * r = a := by rw [hrab]; field_simp
      rw [← map_mul, hbr]
      exact map_le_adjoinElement i A v (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨1, A.one_mem, _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one R, ?_⟩
      rw [map_one, one_mul]
      exact mem_adjoinElement_self i A _
  | algebraMap r =>
    refine ⟨1, A.one_mem, _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one R, ?_⟩
    rw [map_one, one_mul]
    exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcu, hcx⟩ := hx
    obtain ⟨d, hd, hdu, hdy⟩ := hy
    refine ⟨c * d, A.mul_mem hc hd, _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hcu hdu, ?_⟩
    have hc' : i c ∈ adjoinElement i A v := map_le_adjoinElement i A v (Subalgebra.mem_map.2 ⟨c, hc, rfl⟩)
    have hd' : i d ∈ adjoinElement i A v := map_le_adjoinElement i A v (Subalgebra.mem_map.2 ⟨d, hd, rfl⟩)
    have hsum : i (c * d) * (x + y) = i d * (i c * x) + i c * (i d * y) := by rw [map_mul]; ring
    rw [hsum]
    exact add_mem (mul_mem hd' hcx) (mul_mem hc' hdy)
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, hcu, hcx⟩ := hx
    obtain ⟨d, hd, hdu, hdy⟩ := hy
    refine ⟨c * d, A.mul_mem hc hd, _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hcu hdu, ?_⟩
    have hprod : i (c * d) * (x * y) = (i c * x) * (i d * y) := by rw [map_mul]; ring
    rw [hprod]
    exact mul_mem hcx hdy

theorem mem_spec_adjoinElement_of_mem_spec (i : K →ₐ[k] L) {A R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) {v : L} {R' : Subalgebra k L}
    (h : R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i R v)) : R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i A v) := by
  obtain ⟨hRl, hRloc⟩ := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 h
  obtain ⟨hle, hfac⟩ := hRloc
  have hAR : A ≤ R := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR
  have hmR : Subalgebra.map i R ≤ R' := (map_le_adjoinElement i R v).trans hle
  rw [_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff]
  refine ⟨hRl, ?_⟩
  unfold _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf
  refine ⟨(adjoinElement_mono i hAR v).trans hle, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfac x hx
  obtain ⟨c, hc, hcu, hca⟩ := exists_unit_mul_mem_adjoinElement i hR v ha
  obtain ⟨d, hd, hdu, hdb⟩ := exists_unit_mul_mem_adjoinElement i hR v hb
  have hcR := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hmR ((isUnitIn_map_iff i).2 hcu)
  have hdR := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hmR ((isUnitIn_map_iff i).2 hdu)
  have hc' : i c ∈ adjoinElement i A v := map_le_adjoinElement i A v (Subalgebra.mem_map.2 ⟨c, hc, rfl⟩)
  have hd' : i d ∈ adjoinElement i A v := map_le_adjoinElement i A v (Subalgebra.mem_map.2 ⟨d, hd, rfl⟩)
  have hU := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hdR hbu) hcR
  refine ⟨i c * a * i d, mul_mem hca hd', i d * b * i c, mul_mem hdb hc', hU, ?_⟩
  rw [div_eq_div_iff (pwpl_ne_zero hbu) (pwpl_ne_zero hU)]
  ring

theorem exists_base_of_mem_spec_adjoinElement (i : K →ₐ[k] L) {A : Subalgebra k K} {v : L} {R' : Subalgebra k L} (h : R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i A v)) :
    ∃ R ∈ _root_.Desingularization.LogRegularModels.spec A, LiesOver i R' R ∧ R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i R v) := by
  obtain ⟨hRl, hloc⟩ := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 h
  obtain ⟨hle, -⟩ := hloc
  obtain ⟨R, hR, hover⟩ := exists_center_over i hRl ((map_le_adjoinElement i A v).trans hle)
  refine ⟨R, hR, hover, ?_⟩
  have hmap : Subalgebra.map i R ≤ R' := by
    obtain ⟨h1, -⟩ := hover
    exact h1
  exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_of_le_of_le h (adjoinElement_mono i (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR) v)
    (adjoinElement_le i hmap (hle (mem_adjoinElement_self i A v)))

theorem mem_product_iff_of_cover (i : K →ₐ[k] L) (z : L) {Y : _root_.Desingularization.LogRegularModels.Model k K} {s : Set (Subalgebra k K)} (hYs : Y = ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A)
    (R' : Subalgebra k L) :
    R' ∈ productWithProjectiveLine i z Y ↔ ∃ A ∈ s, R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i A z) ∨ R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i A z⁻¹) := by
  rw [mem_product_iff]
  constructor
  · rintro ⟨R, hRY, hR', -⟩
    rw [hYs] at hRY
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hRY
    exact ⟨A, hA, hR'.imp (fun h => mem_spec_adjoinElement_of_mem_spec i hRA h)
      (fun h => mem_spec_adjoinElement_of_mem_spec i hRA h)⟩
  · rintro ⟨A, hA, h | h⟩
    · obtain ⟨R, hR, hover, hR'⟩ := exists_base_of_mem_spec_adjoinElement i h
      refine ⟨R, ?_, Or.inl hR', hover⟩
      rw [hYs]
      exact Set.mem_biUnion hA hR
    · obtain ⟨R, hR, hover, hR'⟩ := exists_base_of_mem_spec_adjoinElement i h
      refine ⟨R, ?_, Or.inr hR', hover⟩
      rw [hYs]
      exact Set.mem_biUnion hA hR

private theorem pwpl_mem_of_inv_mem {O R : Subalgebra k L} {w : L} (hd : _root_.Desingularization.LogRegularModels.Dominates O R)
    (hwR : w⁻¹ ∈ R) (hwO : w ∈ O) (hw0 : w ≠ 0) : w ∈ R := by
  obtain ⟨hRO, hnu⟩ := hd
  by_contra hw
  have h1 : w⁻¹ ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    refine ⟨hwR, fun hu => hw ?_⟩
    obtain ⟨-, -, h⟩ := hu
    rwa [inv_inv] at h
  obtain ⟨-, h2⟩ := hnu h1
  exact h2 ⟨hRO hwR, inv_ne_zero hw0, by rwa [inv_inv]⟩

private theorem pwpl_pow_mul_mem (i : K →ₐ[k] L) (P : Subalgebra k K) {w : L} (hw : w ≠ 0) {a : L}
    (ha : a ∈ adjoinElement i P w⁻¹) : ∃ n : ℕ, w ^ n * a ∈ adjoinElement i P w := by
  rw [adjoinElement_eq_adjoin] at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by rw [pow_zero, one_mul]; exact map_le_adjoinElement i P w hx⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hw]; exact Subalgebra.one_mem _⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have hsum : w ^ (n + m) * (x + y) = w ^ m * (w ^ n * x) + w ^ n * (w ^ m * y) := by ring
    rw [hsum]
    exact add_mem (mul_mem (pow_mem (mem_adjoinElement_self i P w) m) hn)
      (mul_mem (pow_mem (mem_adjoinElement_self i P w) n) hm)
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have hprod : w ^ (n + m) * (x * y) = (w ^ n * x) * (w ^ m * y) := by ring
    rw [hprod]
    exact mul_mem hn hm

private theorem pwpl_mem_spec_of_inv (i : K →ₐ[k] L) (P : Subalgebra k K) {w : L} (hw0 : w ≠ 0)
    {R : Subalgebra k L} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i P w⁻¹)) (hwR : w ∈ R) :
    R ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i P w) := by
  obtain ⟨hRl, hloc⟩ := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR
  obtain ⟨hle, hfac⟩ := hloc
  have hle' : adjoinElement i P w ≤ R :=
    adjoinElement_le i ((map_le_adjoinElement i P w⁻¹).trans hle) hwR
  have hwu : _root_.Desingularization.LogRegularModels.IsUnitIn R w := ⟨hwR, hw0, hle (mem_adjoinElement_self i P w⁻¹)⟩
  have hpow : ∀ n : ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn R (w ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one R
    | succ n ih => rw [pow_succ]; exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul ih hwu
  rw [_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff]
  refine ⟨hRl, ?_⟩
  unfold _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf
  refine ⟨hle', fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfac x hx
  obtain ⟨n, hn⟩ := pwpl_pow_mul_mem i P hw0 ha
  obtain ⟨m, hm⟩ := pwpl_pow_mul_mem i P hw0 hb
  have hwn : w ^ n ∈ adjoinElement i P w := pow_mem (mem_adjoinElement_self i P w) n
  have hwm : w ^ m ∈ adjoinElement i P w := pow_mem (mem_adjoinElement_self i P w) m
  have hU := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul (hpow m) hbu) (hpow n)
  refine ⟨w ^ n * a * w ^ m, mul_mem hn hwm, w ^ m * b * w ^ n, mul_mem hm hwn, hU, ?_⟩
  rw [div_eq_div_iff (pwpl_ne_zero hbu) (pwpl_ne_zero hU)]
  ring

theorem exists_chart_containing_dominated (i : K →ₐ[k] L) (P : Subalgebra k K) {z : L} (hz : z ≠ 0) {O : Subalgebra k L}
    (hO : ∀ x : L, x ∈ O ∨ x⁻¹ ∈ O) : ∃ B : Subalgebra k L, ∀ R : Subalgebra k L,
      (R ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i P z) ∨ R ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i P z⁻¹)) → _root_.Desingularization.LogRegularModels.Dominates O R → R ∈ _root_.Desingularization.LogRegularModels.spec B := by
  rcases hO z with hzO | hzO
  · refine ⟨adjoinElement i P z, fun R hR hd => ?_⟩
    rcases hR with hR | hR
    · exact hR
    · have hzi : z⁻¹ ∈ R := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR (mem_adjoinElement_self i P z⁻¹)
      exact pwpl_mem_spec_of_inv i P hz hR (pwpl_mem_of_inv_mem hd hzi hzO hz)
  · refine ⟨adjoinElement i P z⁻¹, fun R hR hd => ?_⟩
    rcases hR with hR | hR
    · have hR2 : R ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement i P z⁻¹⁻¹) := by rwa [inv_inv]
      have hzR : z⁻¹⁻¹ ∈ R := by
        rw [inv_inv]
        exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR (mem_adjoinElement_self i P z)
      exact pwpl_mem_spec_of_inv i P (inv_ne_zero hz) hR2 (pwpl_mem_of_inv_mem hd hzR hzO (inv_ne_zero hz))
    · exact hR

theorem dominates_comap (i : K →ₐ[k] L) {O R : Subalgebra k L} (h : _root_.Desingularization.LogRegularModels.Dominates O R) :
    _root_.Desingularization.LogRegularModels.Dominates (O.comap i) (R.comap i) := by
  obtain ⟨hle, hnu⟩ := h
  refine ⟨fun x hx => hle hx, ?_⟩
  intro x hx
  obtain ⟨hxR, hxn⟩ := hx
  have h1 : i x ∈ _root_.Desingularization.LogRegularModels.nonUnits R := ⟨hxR, fun hu => hxn ((isUnitIn_comap_iff i).2 hu)⟩
  obtain ⟨h2, h3⟩ := hnu h1
  exact ⟨h2, fun hu => h3 ((isUnitIn_comap_iff i).1 hu)⟩

private theorem pwpl_isUnitIn_iff_of_dominates {O R B : Subalgebra k L} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec B)
    (hd : _root_.Desingularization.LogRegularModels.Dominates O R) (a : B) : _root_.Desingularization.LogRegularModels.IsUnitIn R a ↔ _root_.Desingularization.LogRegularModels.IsUnitIn O a := by
  obtain ⟨hRO, hnu⟩ := hd
  have haR : (a : L) ∈ R := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR a.2
  constructor
  · exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hRO
  · intro hO
    by_contra hn
    have hmem : (a : L) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := ⟨haR, hn⟩
    obtain ⟨-, hn'⟩ := hnu hmem
    exact hn' hO

theorem product_separated (i : K →ₐ[k] L) {z : L} (hz : z ≠ 0) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) :
    ∀ R ∈ productWithProjectiveLine i z Y, ∀ R' ∈ productWithProjectiveLine i z Y, ∀ O : Subalgebra k L, (∀ x : L, x ∈ O ∨ x⁻¹ ∈ O) →
      _root_.Desingularization.LogRegularModels.Dominates O R → _root_.Desingularization.LogRegularModels.Dominates O R' → R = R' := by
  intro R hR R' hR' O hO hOR hOR'
  rw [mem_product_iff] at hR hR'
  obtain ⟨R₁, hR₁, hR1, hov1⟩ := hR
  obtain ⟨R₂, hR₂, hR2, hov2⟩ := hR'
  have hO' : ∀ x : K, x ∈ O.comap i ∨ x⁻¹ ∈ O.comap i := by
    intro x
    rcases hO (i x) with h | h
    · exact Or.inl h
    · right
      rw [Subalgebra.mem_comap, map_inv₀]
      exact h
  have hd1 := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans (dominates_comap i hOR) ((over_iff_dominates_comap i).1 hov1)
  have hd2 := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans (dominates_comap i hOR') ((over_iff_dominates_comap i).1 hov2)
  obtain ⟨-, hsep⟩ := hY
  have h12 : R₁ = R₂ := hsep R₁ hR₁ R₂ hR₂ (O.comap i) hO' hd1 hd2
  subst h12
  obtain ⟨B, hB⟩ := exists_chart_containing_dominated i R₁ hz hO
  have hRB := hB R hR1 hOR
  have hR'B := hB R' hR2 hOR'
  exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.eq_of_mem_spec_of_isUnitIn_iff hRB hR'B fun a =>
    (pwpl_isUnitIn_iff_of_dominates hRB hOR a).trans (pwpl_isUnitIn_iff_of_dominates hR'B hOR' a).symm

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def productCharts (F : GradedExtension k K L) (s : Set (Subalgebra k K)) : Set (Subalgebra k L) :=
  (fun A => adjoinElement F.embedding A F.gradingElement) '' s ∪ (fun A => adjoinElement F.embedding A F.gradingElement⁻¹) '' s

theorem isVariety_product (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) : _root_.Desingularization.LogRegularModels.IsNormalVariety (productWithProjectiveLine F.embedding F.gradingElement Y) := by
  have hsep := product_separated F.embedding (parameter_ne_zero F) hY
  obtain ⟨⟨s, hsfin, hsne, hschart, hYs⟩, -⟩ := hY
  refine ⟨⟨productCharts F s, ?_, ?_, ?_, ?_⟩, hsep⟩
  · unfold productCharts
    exact (hsfin.image _).union (hsfin.image _)
  · unfold productCharts
    exact (hsne.image _).inl
  · intro B hB
    rcases hB with ⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩
    · exact isChart_adjoinElement F (hschart A hA)
    · exact isChart_adjoinElement_inv F (hschart A hA)
  · ext R'
    rw [mem_product_iff_of_cover F.embedding F.gradingElement hYs R', Set.mem_iUnion₂]
    constructor
    · rintro ⟨A, hA, hR | hR⟩
      · exact ⟨adjoinElement F.embedding A F.gradingElement, Or.inl ⟨A, hA, rfl⟩, hR⟩
      · exact ⟨adjoinElement F.embedding A F.gradingElement⁻¹, Or.inr ⟨A, hA, rfl⟩, hR⟩
    · rintro ⟨B, hB, hR⟩
      rcases hB with ⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩
      · exact ⟨A, hA, Or.inl hR⟩
      · exact ⟨A, hA, Or.inr hR⟩

theorem isHomogeneous_map (F : GradedExtension k K L) (a : K) : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading (F.embedding a) := by
  exact ⟨fun _ => 0, (F.mem_grading_iff 0 _).2 ⟨a, by simp⟩⟩

theorem isHomogeneous_parameter (F : GradedExtension k K L) : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading F.gradingElement := by
  exact ⟨fun _ => 1, (F.mem_grading_iff 1 _).2 ⟨1, by simp⟩⟩

theorem isHomogeneous_parameter_inv (F : GradedExtension k K L) : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading F.gradingElement⁻¹ := by
  exact ⟨fun _ => -1, (F.mem_grading_iff (-1) _).2 ⟨1, by simp⟩⟩

theorem isHomogeneous_one (F : GradedExtension k K L) : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading 1 := by
  exact ⟨fun _ => 0, (F.mem_grading_iff 0 _).2 ⟨1, by simp⟩⟩

theorem bot_invariant (F : GradedExtension k K L) : F.grading.IsInvariant (⊥ : Subalgebra k L) := by
  intro x hx
  have hx' : x ∈ (⊥ : Subalgebra k L) := hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hx'
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.2 ⟨?_, hx⟩)
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c F.grading.one

theorem adjoinElement_invariant (F : GradedExtension k K L) (A : Subalgebra k K) {v : L} (hv : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading v) : F.grading.IsInvariant (adjoinElement F.embedding A v) := by
  have hS : ∀ f ∈ ((↑(Subalgebra.map F.embedding A) : Set L) ∪ {v}),
      Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading f := by
    intro f hf
    rcases hf with hf | hf
    · obtain ⟨a, -, rfl⟩ := Subalgebra.mem_map.1 hf
      exact isHomogeneous_map F a
    · rw [Set.mem_singleton_iff] at hf
      rw [hf]
      exact hv
  have h := _root_.Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties.inv_adjoin_union F.grading (bot_invariant F) hS
  have heq : Algebra.adjoin k (((⊥ : Subalgebra k L) : Set L) ∪ ((↑(Subalgebra.map F.embedding A) : Set L) ∪ {v})) =
      adjoinElement F.embedding A v := by
    rw [adjoinElement_eq_adjoin]
    apply le_antisymm
    · apply Algebra.adjoin_le
      apply Set.union_subset
      · intro x hx
        exact (bot_le : (⊥ : Subalgebra k L) ≤ _) hx
      · exact Algebra.subset_adjoin
    · exact Algebra.adjoin_mono Set.subset_union_right
  rw [← heq]
  exact h

theorem product_invariantSpace (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) : F.grading.IsCoveredByInvariantCharts (productWithProjectiveLine F.embedding F.gradingElement Y) := by
  obtain ⟨⟨s, -, -, hschart, hYs⟩, -⟩ := hY
  intro R hR
  rcases (mem_product_iff_of_cover F.embedding F.gradingElement hYs R).1 hR with ⟨A, hA, hR' | hR'⟩
  · refine ⟨adjoinElement F.embedding A F.gradingElement, isChart_adjoinElement F (hschart A hA),
      adjoinElement_invariant F A (isHomogeneous_parameter F), hR', ?_⟩
    intro R'' hR''
    exact (mem_product_iff_of_cover F.embedding F.gradingElement hYs R'').2 ⟨A, hA, Or.inl hR''⟩
  · refine ⟨adjoinElement F.embedding A F.gradingElement⁻¹, isChart_adjoinElement_inv F (hschart A hA),
      adjoinElement_invariant F A (isHomogeneous_parameter_inv F), hR', ?_⟩
    intro R'' hR''
    exact (mem_product_iff_of_cover F.embedding F.gradingElement hYs R'').2 ⟨A, hA, Or.inr hR''⟩

end
end Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine
