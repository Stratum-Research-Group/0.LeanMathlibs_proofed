import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Transform.PrincipalHull
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

private theorem ed_isUnitIn_mul {k₁ K₁ : Type u} [Field k₁] [Field K₁] [Algebra k₁ K₁] {R : Subalgebra k₁ K₁} {a b : K₁}
    (ha : LogRegularModels.IsUnitIn R a) (hb : LogRegularModels.IsUnitIn R b) : LogRegularModels.IsUnitIn R (a * b) := by
  refine ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]
  exact mul_mem ha.2.2 hb.2.2

private theorem ed_not_isUnitIn_add {k₁ K₁ : Type u} [Field k₁] [Field K₁] [Algebra k₁ K₁] {R : Subalgebra k₁ K₁}
    (hloc : IsLocalSubalgebra R) {a b : K₁} (ha : a ∈ R) (hb : b ∈ R) (hna : ¬ LogRegularModels.IsUnitIn R a)
    (hnb : ¬ LogRegularModels.IsUnitIn R b) : ¬ LogRegularModels.IsUnitIn R (a + b) := by
  intro hu
  have hu0 : a + b ≠ 0 := hu.2.1
  have hx : a * (a + b)⁻¹ ∈ R := mul_mem ha hu.2.2
  rcases hloc _ hx with h | h
  · apply hna
    have key := ed_isUnitIn_mul h hu
    rwa [show a * (a + b)⁻¹ * (a + b) = a by field_simp] at key
  · apply hnb
    have key := ed_isUnitIn_mul h hu
    rwa [show (1 - a * (a + b)⁻¹) * (a + b) = b by field_simp; ring] at key

private theorem ed_exists_generator {k₁ K₁ : Type u} [Field k₁] [Field K₁] [Algebra k₁ K₁] {R : Subalgebra k₁ K₁}
    (hloc : IsLocalSubalgebra R) {G : Set K₁} {g : K₁} (hg0 : g ≠ 0) (hG : G ⊆ LogRegularModels.spanIn R {g})
    (hgG : g ∈ LogRegularModels.spanIn R G) : ∃ x ∈ G, x ≠ 0 ∧ G ⊆ LogRegularModels.spanIn R {x} := by
  by_contra hcon
  push_neg at hcon
  have key : ∀ y ∈ Submodule.span R G, ∃ t ∈ R, ¬ LogRegularModels.IsUnitIn R t ∧ y = t * g := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hG hx)
      rw [Subalgebra.smul_def, smul_eq_mul] at ha
      refine ⟨a, a.2, fun hu => ?_, ha.symm⟩
      apply hcon x hx (by rw [← ha]; exact mul_ne_zero hu.2.1 hg0)
      intro y hyG
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hG hyG)
      rw [Subalgebra.smul_def, smul_eq_mul] at hb
      refine Submodule.mem_span_singleton.2 ⟨⟨(b : K₁) * (a : K₁)⁻¹, mul_mem b.2 hu.2.2⟩, ?_⟩
      rw [Subalgebra.smul_def, ← hb, ← ha]
      show (b : K₁) * (a : K₁)⁻¹ * ((a : K₁) * g) = (b : K₁) * g
      have ha0 : (a : K₁) ≠ 0 := hu.2.1
      field_simp
    | zero => exact ⟨0, zero_mem _, fun h => h.2.1 rfl, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, hsn, rfl⟩ := hx
      obtain ⟨t, ht, htn, rfl⟩ := hy
      exact ⟨s + t, add_mem hs ht, ed_not_isUnitIn_add hloc hs ht hsn htn, by ring⟩
    | smul a x _ hx =>
      obtain ⟨t, ht, htn, rfl⟩ := hx
      refine ⟨a * t, mul_mem a.2 ht, fun hu => htn ⟨ht, fun h0 => hu.2.1 (by rw [h0, mul_zero]), ?_⟩, by rw [Subalgebra.smul_def, smul_eq_mul]; ring⟩
      have ha0 : (a : K₁) ≠ 0 := left_ne_zero_of_mul hu.2.1
      have ht0 : t ≠ 0 := right_ne_zero_of_mul hu.2.1
      have : t⁻¹ = (a : K₁) * ((a : K₁) * t)⁻¹ := by field_simp
      rw [this]
      exact mul_mem a.2 hu.2.2
  obtain ⟨t, ht, htn, hgt⟩ := key g hgG
  apply htn
  have ht1 : t = 1 := by
    apply mul_right_cancel₀ hg0
    rw [one_mul]
    exact hgt.symm
  rw [ht1]
  exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

private theorem ed_spanIn_subset_radical {k₁ K₁ : Type u} [Field k₁] [Field K₁] [Algebra k₁ K₁] {R : Subalgebra k₁ K₁}
    {S : Set K₁} {m : K₁} (hm : m ∈ R) (hS : S ⊆ LogRegularModels.radical R {m}) :
    LogRegularModels.spanIn R S ⊆ LogRegularModels.radical R {m} := by
  let I : Ideal R := Ideal.span {(⟨m, hm⟩ : R)}
  have key : ∀ (f : K₁) (hf : f ∈ R), f ∈ LogRegularModels.radical R {m} ↔ (⟨f, hf⟩ : R) ∈ I.radical := by
    intro f hf
    constructor
    · rintro ⟨-, n, hn⟩
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
      rw [Subalgebra.smul_def, smul_eq_mul] at ha
      refine ⟨n, ?_⟩
      rw [Ideal.mem_span_singleton']
      exact ⟨a, Subtype.ext (by simpa using ha)⟩
    · rintro ⟨n, hn⟩
      rw [Ideal.mem_span_singleton'] at hn
      obtain ⟨a, ha⟩ := hn
      refine ⟨hf, n, Submodule.mem_span_singleton.2 ⟨a, ?_⟩⟩
      rw [Subalgebra.smul_def, smul_eq_mul]
      have := congrArg Subtype.val ha
      simpa using this
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact ⟨zero_mem _, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    have hxR := hx.1
    have hyR := hy.1
    rw [key _ (add_mem hxR hyR)]
    rw [key _ hxR] at hx
    rw [key _ hyR] at hy
    exact I.radical.add_mem hx hy
  | smul a x _ hx =>
    have hxR := hx.1
    have hax : a • x ∈ R := by rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem a.2 hxR
    rw [key _ hax]
    rw [key _ hxR] at hx
    have := I.radical.mul_mem_left a hx
    convert this using 1

theorem exceptional_divides_in_chart (hCC : CoordinateChart' k) (hP : PermissibleBlowup k) (hMH : MonomialHullEq k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {ρ₀ : ℕ} (h3 : ResidualPrincipalInput X π II ρ₀) (hG : GoodCenter X π II ρ₀ C) {z z' : Subalgebra k K} (hz : z ∈ X)
    (h1 : (1 : K) ∉ C z) (P : LogMonomialPresentation π II z) (i : Fin P.coordinates.r)
    (hCi : C z = _root_.Desingularization.LogRegularModels.spanIn z (insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P)))
    (hz' : z' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C) (hd : _root_.Desingularization.LogRegularModels.Dominates z' z) (hJ : InNonMonomialLocus (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀ z') :
    ((P.coordinates.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits z' ∧ (∀ f ∈ C z, f / ((P.coordinates.e i : Kˣ) : K) ∈ z') ∧
      ∀ j ∈ hullIndices P, P.coordinates.y (P.unit j) / ((P.coordinates.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits z' := by
  classical
  have hX : SncSpace X π := h3.1.1
  have hXv : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hX.is_variety
  have hloc : IsLocalSubalgebra z' :=
    (_root_.Desingularization.WeakFactorization.MonomialTowers.TowerComposition.isLocal_and_dominates_of_mem_normalizedBlowup hz').1
  have hpull : ∀ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K,
      _root_.Desingularization.LogRegularModels.pullback X J z' = _root_.Desingularization.LogRegularModels.spanIn z' (J z) :=
    fun J => _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates (J := J) hXv hloc hz hd
  have hzz : z ≤ z' := hd.1
  have hsub_span : ∀ S : Set K, _root_.Desingularization.LogRegularModels.spanIn z S ⊆ _root_.Desingularization.LogRegularModels.spanIn z' S :=
    fun S => _root_.Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_mono hzz S
  have he0 : ((P.coordinates.e i : Kˣ) : K) ≠ 0 := Units.ne_zero _
  have hmaxl := P.coordinates.maxl
  have hynu : ∀ t, P.coordinates.y t ∈ _root_.Desingularization.LogRegularModels.nonUnits z := by
    intro t
    rw [hmaxl]
    exact Submodule.subset_span (Or.inr ⟨t, rfl⟩)
  have henu : ∀ l, ((P.coordinates.e l : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits z := by
    intro l
    rw [hmaxl]
    apply Submodule.subset_span
    left
    refine ⟨Pi.single l 1, (P.snc _).2 (fun j => by by_cases h : j = l <;> simp [h]), fun h => by
      have := congrFun h l
      simp at this, ?_⟩
    rw [Fintype.prod_eq_single l (fun j hj => by simp [hj])]
    simp
  
  let T : Finset (Fin P.coordinates.c) := (Finset.univ.filter (fun j => j ∈ hullIndices P)).image P.unit
  have hCT : C z = _root_.Desingularization.LogRegularModels.spanIn z
      ((fun a => ((P.coordinates.e a : Kˣ) : K)) '' (({i} : Finset (Fin P.coordinates.r)) : Set (Fin P.coordinates.r)) ∪
        P.coordinates.y '' ((T : Finset (Fin P.coordinates.c)) : Set (Fin P.coordinates.c))) := by
    rw [hCi]
    congr 1
    ext x
    simp only [T, Finset.coe_singleton, Set.image_singleton, Finset.coe_image, Finset.coe_filter, Finset.mem_univ,
      true_and, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨P.unit j, ⟨j, hj, rfl⟩, rfl⟩
    · rintro (h | ⟨t, ⟨j, hj, rfl⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, rfl⟩
  obtain ⟨Cd', g, i₀, ζ, fe, fy, ue, uy, -, hgen, hζ, hgeq, -⟩ :=
    hCC K X π C z z' P.coordinates {i} T hX hG.1 hz P.snc (Or.inl ⟨i, by simp⟩) hCT hz' hd
  have hg0 : g ≠ 0 := by
    rw [hgeq]
    exact mul_ne_zero hζ.2.1 (Units.ne_zero _)
  have hCz' : _root_.Desingularization.LogRegularModels.spanIn z'
      (insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P)) =
      _root_.Desingularization.LogRegularModels.spanIn z' {g} := by
    rw [← hgen, hpull C, hCi, _root_.Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_spanIn hzz]
  have hGg : insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P) ⊆
      _root_.Desingularization.LogRegularModels.spanIn z' {g} := by
    rw [← hCz']
    exact Submodule.subset_span
  have hgG : g ∈ _root_.Desingularization.LogRegularModels.spanIn z'
      (insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P)) := by
    rw [hCz']
    exact Submodule.subset_span rfl
  obtain ⟨x0, hx0G, -, hGx0⟩ := ed_exists_generator hloc hg0 hGg hgG
  
  have hnot : ∀ j0 ∈ hullIndices P, ¬ (insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P) ⊆
      _root_.Desingularization.LogRegularModels.spanIn z' {P.coordinates.y (P.unit j0)}) := by
    intro j0 hj0 hsub
    obtain ⟨μ, i', hμ, -, hH, -, -, hIIsub, -, -⟩ := Transform.good_center_facts hMH h3 hG hz h1 P
    have hw0 : P.coordinates.y (P.unit j0) ≠ 0 := by
      intro h
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hsub (Set.mem_insert _ _))
      rw [h, smul_zero] at ha
      exact he0 ha.symm
    have hCw : C z ⊆ _root_.Desingularization.LogRegularModels.spanIn z' {P.coordinates.y (P.unit j0)} := by
      intro a ha
      rw [hCi] at ha
      exact (Submodule.span_le.2 hsub) (hsub_span _ ha)
    have hmz : monomial P.coordinates μ ∈ z := monomial_mem P.coordinates P.snc μ
    have hwz : P.coordinates.y (P.unit j0) ∈ z := (hynu _).1
    have hmz' : monomial P.coordinates μ * P.coordinates.y (P.unit j0) ∈ z' := mul_mem (hzz hmz) (hzz hwz)
    have hmII : monomial P.coordinates μ * P.coordinates.y (P.unit j0) ∈ II z := by
      rw [P.presentation_eq]
      apply Submodule.subset_span
      right
      exact Set.mem_iUnion.2 ⟨j0, ⟨μ, (hH j0).1 hj0, rfl⟩⟩
    have hT' : {f | ∃ a ∈ C z, ∃ b ∈ monomialHull π II z, f = a * b} ⊆
        _root_.Desingularization.LogRegularModels.spanIn z' {monomial P.coordinates μ * P.coordinates.y (P.unit j0)} := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 (hCw ha)
      rw [hμ] at hb
      obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.1 hb
      rw [Subalgebra.smul_def, smul_eq_mul] at hα hβ
      refine Submodule.mem_span_singleton.2 ⟨⟨(α : K) * (β : K), mul_mem α.2 (hzz β.2)⟩, ?_⟩
      rw [Subalgebra.smul_def, ← hα, ← hβ]
      show (α : K) * (β : K) * (monomial P.coordinates μ * P.coordinates.y (P.unit j0)) =
        (α : K) * P.coordinates.y (P.unit j0) * ((β : K) * monomial P.coordinates μ)
      ring
    have hIIm : II z ⊆ _root_.Desingularization.LogRegularModels.spanIn z' {monomial P.coordinates μ * P.coordinates.y (P.unit j0)} := by
      intro f hf
      have hf' := hIIsub hf
      unfold mulIdeal at hf'
      exact (Submodule.span_le.2 hT') (hsub_span _ hf')
    have hII' : _root_.Desingularization.LogRegularModels.pullback X II z' =
        _root_.Desingularization.LogRegularModels.spanIn z' {monomial P.coordinates μ * P.coordinates.y (P.unit j0)} := by
      rw [hpull II]
      apply Set.Subset.antisymm
      · exact Submodule.span_le.2 hIIm
      · exact Submodule.span_mono (Set.singleton_subset_iff.2 hmII)
    have hμmon : monomial P.coordinates μ ∈ _root_.Desingularization.LogRegularModels.monomials π z :=
      Transform.mem_monomials_of_monomialUpToUnit hX hz P.coordinates P.snc
        ⟨μ, 1, ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩, (one_mul _).symm⟩
    have hT'' : {f | ∃ a ∈ π z, ∃ b ∈ C z, f = a * b} ⊆
        _root_.Desingularization.LogRegularModels.radical z' {monomial P.coordinates μ * P.coordinates.y (P.unit j0)} := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨haz, n, hn⟩ := hμmon.2.2 ha
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
      obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.1 (hCw hb)
      rw [Subalgebra.smul_def, smul_eq_mul] at hc hβ
      have hbz' : b ∈ z' := by rw [← hβ]; exact mul_mem β.2 (hzz hwz)
      refine ⟨mul_mem (hzz haz) hbz', n + 1, ?_⟩
      have heq : (a * b) ^ (n + 1) = ((c : K) * a * b ^ n * (β : K)) *
          (monomial P.coordinates μ * P.coordinates.y (P.unit j0)) := by
        rw [mul_pow, pow_succ, pow_succ, ← hc]
        nth_rewrite 2 [← hβ]
        ring
      rw [heq]
      exact mul_mem_spanIn (mul_mem (mul_mem (mul_mem (hzz c.2) (hzz haz)) (pow_mem hbz' n)) β.2)
        (Submodule.subset_span rfl)
    have hmmon : monomial P.coordinates μ * P.coordinates.y (P.unit j0) ∈
        _root_.Desingularization.LogRegularModels.monomials
          (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C)) z' := by
      refine ⟨hmz', mul_ne_zero (monomial_ne_zero _ _) hw0, ?_⟩
      rw [hpull (mulIdeal π C)]
      apply ed_spanIn_subset_radical hmz'
      intro f hf
      unfold mulIdeal at hf
      exact ed_spanIn_subset_radical hmz' hT'' (hsub_span _ hf)
    apply hJ.1
    apply Set.Subset.antisymm (subset_monomialHull _ _ _)
    have hsub' : _root_.Desingularization.LogRegularModels.pullback X II z' ⊆
        _root_.Desingularization.LogRegularModels.spanIn z' {monomial P.coordinates μ * P.coordinates.y (P.unit j0)} :=
      hII'.le
    have := monomialHull_subset hmmon hsub'
    rw [hII']
    exact this
  
  have hGe : insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P) ⊆
      _root_.Desingularization.LogRegularModels.spanIn z' {((P.coordinates.e i : Kˣ) : K)} := by
    rcases hx0G with h | ⟨j0, hj0, rfl⟩
    · rw [h] at hGx0
      exact hGx0
    · exact absurd hGx0 (hnot j0 hj0)
  refine ⟨hd.2 (henu i), ?_, ?_⟩
  · intro f hf
    rw [hCi] at hf
    obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.1 ((Submodule.span_le.2 hGe) (hsub_span _ hf))
    rw [Subalgebra.smul_def, smul_eq_mul] at hβ
    rw [← hβ, mul_div_assoc, div_self he0, mul_one]
    exact β.2
  · intro j hj
    have hyG : P.coordinates.y (P.unit j) ∈
        insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P) :=
      Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩
    obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.1 (hGe hyG)
    rw [Subalgebra.smul_def, smul_eq_mul] at hβ
    have hq : P.coordinates.y (P.unit j) / ((P.coordinates.e i : Kˣ) : K) = β := by
      rw [← hβ, mul_div_assoc, div_self he0, mul_one]
    refine ⟨by rw [hq]; exact β.2, fun hu => hnot j hj ?_⟩
    have hy0 : P.coordinates.y (P.unit j) ≠ 0 := by
      intro h0
      apply hu.2.1
      rw [h0, zero_div]
    intro x hx
    obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.1 (hGe hx)
    rw [Subalgebra.smul_def, smul_eq_mul] at hγ
    refine Submodule.mem_span_singleton.2
      ⟨⟨(γ : K) * (P.coordinates.y (P.unit j) / ((P.coordinates.e i : Kˣ) : K))⁻¹, mul_mem γ.2 hu.2.2⟩, ?_⟩
    rw [Subalgebra.smul_def, ← hγ]
    show (γ : K) * (P.coordinates.y (P.unit j) / ((P.coordinates.e i : Kˣ) : K))⁻¹ * P.coordinates.y (P.unit j) =
      (γ : K) * ((P.coordinates.e i : Kˣ) : K)
    field_simp

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
