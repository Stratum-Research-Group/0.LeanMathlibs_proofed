import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.BlowupLevelDescent
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem smul_eq_algebraMap_mul (c : g.vE.integer) (x : K) : c • x = algebraMap g.Eb K (c : g.Eb) * x := by
  rw [Algebra.smul_def]; rfl

theorem exists_sum_algebraMap_mul_inclusion_of_mem_span (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (M : FunctionFieldFormOver g B K) (r : ℕ) (N : Fin r → Submodule M.valuation.integer M.FormField) (z : Fin r → K)
    (hz : ∀ l, z l ∈ Submodule.span g.vE.integer (M.incl '' (N l : Set M.FormField))) :
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (h : Fin r → Fin (m + 1) → M.FormField), (∀ j, g.vE (e j) ≤ 1) ∧
      LinearIndepOverLevelFieldOverSubfield M.toDiscreteSubfieldOver e ∧ (∀ l j, h l j ∈ N l) ∧ ∀ l, z l = ∑ j, algebraMap g.Eb K (e j) * M.incl (h l j) := by
  classical
  have h1 : ∀ l, ∃ (n : ℕ) (c : Fin n → g.vE.integer) (f : Fin n → (M.incl '' (N l : Set M.FormField) : Set K)),
      ∑ i, c i • (f i : K) = z l := fun l => Submodule.mem_span_set'.1 (hz l)
  choose n c f hcf using h1
  have h2 : ∀ l (i : Fin (n l)), ∃ y ∈ N l, M.incl y = (f l i : K) := fun l i => (f l i).2
  choose y hy hyf using h2
  obtain ⟨cc, hcc⟩ : ∃ cc : (Σ l : Fin r, Fin (n l)) → g.Eb, ∀ l i, cc ⟨l, i⟩ = ((c l i : g.vE.integer) : g.Eb) :=
    ⟨fun q => c q.1 q.2, fun _ _ => rfl⟩
  have hcv : ∀ q, g.vE (cc q) ≤ 1 := by
    rintro ⟨l, i⟩; rw [hcc]; exact (c l i).2
  obtain ⟨eq⟩ : Nonempty ((Σ l : Fin r, Fin (n l)) ≃ Fin (Fintype.card (Σ l : Fin r, Fin (n l)))) := ⟨Fintype.equivFin _⟩
  obtain ⟨m, e, a, -, he, hind, ha, hc⟩ := hS kk g B M.toDiscreteSubfieldOver _ (fun q => cc (eq.symm q)) (fun q => hcv _)
  have hc' : ∀ l i, ((c l i : g.vE.integer) : g.Eb) = ∑ j, a (eq ⟨l, i⟩) j * e j := by
    intro l i
    have h := hc (eq ⟨l, i⟩)
    simp only [Equiv.symm_apply_apply] at h
    rw [← hcc]; exact h
  obtain ⟨aI, haI⟩ : ∃ aI : ∀ l, Fin (n l) → Fin (m + 1) → M.valuation.integer,
      ∀ l i j, (((aI l i j : M.valuation.integer) : M.E) : g.Eb) = a (eq ⟨l, i⟩) j :=
    ⟨fun l i j => ⟨⟨a (eq ⟨l, i⟩) j, (ha _ j).1⟩, (ha _ j).2⟩, fun _ _ _ => rfl⟩
  refine ⟨m, e, fun l j => ∑ i, aI l i j • y l i, he, hind,
    fun l j => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hy l i), fun l => ?_⟩
  rw [← hcf l]
  have h3 : ∀ i j, M.incl (aI l i j • y l i) = algebraMap g.Eb K (a (eq ⟨l, i⟩) j) * (f l i : K) := by
    intro i j
    rw [Algebra.smul_def, map_mul, hyf, ← haI]
    congr 1
    exact M.compat _
  simp only [map_sum, h3, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_algebraMap_mul, hc' l i, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]; ring

theorem mem_baseChangeSubalgebra_iff (M : FunctionFieldFormOver g B K) (A' : Subalgebra M.valuation.integer M.FormField) (x : K) :
    x ∈ M.baseChangeSubalgebra A' ↔ x ∈ Submodule.span g.vE.integer (M.incl '' (A' : Set M.FormField)) := by
  have h : (Submonoid.closure (M.incl '' (A' : Set M.FormField)) : Set K) = M.incl '' (A' : Set M.FormField) := by
    have h' : M.incl '' (A' : Set M.FormField) = ((A'.toSubsemiring.toSubmonoid.map (M.incl : M.FormField →* K) : Submonoid K) : Set K) := rfl
    rw [h', Submonoid.closure_eq]
  unfold FunctionFieldFormOver.baseChangeSubalgebra
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, h]

theorem baseChangeSubalgebra_restrictSubalgebra_le (M : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) : M.baseChangeSubalgebra (M.restrictSubalgebra R) ≤ R :=
  Algebra.adjoin_le (by rintro _ ⟨x, hx, rfl⟩; exact hx)

theorem algebraMap_mul_inclusion_mem_span (M : FunctionFieldFormOver g B K) {S : Set M.FormField} {c : g.Eb} (hc : g.vE c ≤ 1) {y : M.FormField} (hy : y ∈ S) :
    algebraMap g.Eb K c * M.incl y ∈ Submodule.span g.vE.integer (M.incl '' S) := by
  have := Submodule.smul_mem (Submodule.span g.vE.integer (M.incl '' S)) (⟨c, hc⟩ : g.vE.integer)
    (Submodule.subset_span ⟨y, hy, rfl⟩)
  rwa [smul_eq_algebraMap_mul] at this

theorem isChartDefinedOverForm_inf (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hD : LinearIndepOverFieldFormOverSubfield.{u}) (M : FunctionFieldFormOver g B K) {G G' : Subalgebra g.vE.integer K}
    (h : IsChartDefinedOverForm M G) (h' : IsChartDefinedOverForm M G') : IsChartDefinedOverForm M (G ⊓ G') := by
  refine le_antisymm (fun z hz => ?_) (baseChangeSubalgebra_restrictSubalgebra_le M _)
  have hz1 := (mem_baseChangeSubalgebra_iff M _ z).1 (h.le hz.1)
  have hz2 := (mem_baseChangeSubalgebra_iff M _ z).1 (h'.le hz.2)
  obtain ⟨m, e, hh, he, hind, hmem, hexp⟩ := exists_sum_algebraMap_mul_inclusion_of_mem_span hS M 2
    ![Subalgebra.toSubmodule (M.restrictSubalgebra G), Subalgebra.toSubmodule (M.restrictSubalgebra G')] ![z, z]
    (by intro l; fin_cases l; exacts [hz1, hz2])
  have h0 : z = ∑ j, algebraMap g.Eb K (e j) * M.incl (hh 0 j) := hexp 0
  have h1 : z = ∑ j, algebraMap g.Eb K (e j) * M.incl (hh 1 j) := hexp 1
  have hd := hD kk g B K M (m + 1) e (fun j => hh 0 j - hh 1 j) hind
    (by simp only [map_sub, mul_sub, Finset.sum_sub_distrib, ← h0, ← h1, sub_self])
  rw [mem_baseChangeSubalgebra_iff, h0]
  refine Submodule.sum_mem _ fun j _ => algebraMap_mul_inclusion_mem_span M (he j) ?_
  have e0 : hh 0 j ∈ M.restrictSubalgebra G := hmem 0 j
  have e1 : hh 1 j ∈ M.restrictSubalgebra G' := hmem 1 j
  rw [← sub_eq_zero.1 (hd j)] at e1
  exact ⟨e0, e1⟩

theorem isChartDefinedOverForm_sInf (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hD : LinearIndepOverFieldFormOverSubfield.{u}) (M : FunctionFieldFormOver g B K) (s : Set (Subalgebra g.vE.integer K))
    (hs : s.Finite) (hne : s.Nonempty) (h : ∀ G ∈ s, IsChartDefinedOverForm M G) : IsChartDefinedOverForm M (sInf s) := by
  have key : ∀ s : Set (Subalgebra g.vE.integer K), s.Finite → (∀ G ∈ s, IsChartDefinedOverForm M G) → s = ∅ ∨ IsChartDefinedOverForm M (sInf s) := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact fun _ => Or.inl rfl
    | @insert a s _ _ ih =>
      intro h
      right
      rw [sInf_insert]
      rcases ih (fun G hG => h G (Set.mem_insert_of_mem a hG)) with rfl | h2
      · rw [sInf_empty, inf_top_eq]; exact h a (Set.mem_insert a _)
      · exact isChartDefinedOverForm_inf hS hD M (h a (Set.mem_insert a _)) h2
  exact (key s hs h).resolve_left hne.ne_empty

theorem mem_span_inclusion_span_restrictSubalgebra (M : FunctionFieldFormOver g B K) {A : Subalgebra g.vE.integer K} (hA : IsChartDefinedOverForm M A) (T : Set M.FormField) {y : K}
    (hy : y ∈ Submodule.span A (M.incl '' T)) :
    y ∈ Submodule.span g.vE.integer (M.incl '' ((Submodule.span (M.restrictSubalgebra A) T : Submodule (M.restrictSubalgebra A) M.FormField) : Set M.FormField)) := by
  have hmul : ∀ a ∈ A, ∀ y ∈ Submodule.span g.vE.integer (M.incl '' ((Submodule.span (M.restrictSubalgebra A) T : Submodule (M.restrictSubalgebra A) M.FormField) : Set M.FormField)),
      a * y ∈ Submodule.span g.vE.integer (M.incl '' ((Submodule.span (M.restrictSubalgebra A) T : Submodule (M.restrictSubalgebra A) M.FormField) : Set M.FormField)) := by
    intro a ha y hy
    have ha' := (mem_baseChangeSubalgebra_iff M _ a).1 (hA.le ha)
    have h1 := Submodule.mul_mem_mul ha' hy
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨a', ha', rfl⟩, _, ⟨i', hi', rfl⟩, rfl⟩
    exact ⟨a' * i', Submodule.smul_mem _ (⟨a', ha'⟩ : M.restrictSubalgebra A) hi', map_mul _ _ _⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    exact Submodule.subset_span ⟨t, Submodule.subset_span ht, rfl⟩
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact hmul r r.2 x a

theorem isUnitIn_restrictSubalgebra_formField_iff_isUnitIn (M : FunctionFieldFormOver g B K) {R : Subalgebra g.vE.integer K} {x : M.FormField} :
    IsUnitIn (M.restrictSubalgebra R) x ↔ IsUnitIn R (M.incl x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero M.incl).2 h2, by have : M.incl x⁻¹ ∈ R := h3; rwa [map_inv₀] at this⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero M.incl).1 h2, by show M.incl x⁻¹ ∈ R; rwa [map_inv₀]⟩

theorem restrictSubalgebra_mem_spec (h4 : FormOfLocalizationEqOverSubfield.{u}) (M : FunctionFieldFormOver g B K) {A R : Subalgebra g.vE.integer K} (hA : IsChartDefinedOverForm M A)
    (hR : R ∈ spec A) : M.restrictSubalgebra R ∈ spec (M.restrictSubalgebra A) := by
  obtain ⟨p, hp, rfl⟩ := hR
  exact ⟨p.comap (M.restrictSubalgebraHom A), Ideal.comap_isPrime _ _, h4 kk g B K M A p hp hA⟩

theorem restrictSet_span_eq_span_restrictSubalgebra (hS : IntegersSplitOverLevelIntegersOverSubfield.{u}) (hD : LinearIndepOverFieldFormOverSubfield.{u}) (h4 : FormOfLocalizationEqOverSubfield.{u}) (M : FunctionFieldFormOver g B K)
    {A R : Subalgebra g.vE.integer K} (hA : IsChartDefinedOverForm M A) (hR : R ∈ spec A) {T : Set M.FormField} (hT : T ⊆ (M.restrictSubalgebra A : Set M.FormField)) :
    M.restrictSet (span R (M.incl '' T)) = span (M.restrictSubalgebra R) T := by
  have hAR : A ≤ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR
  obtain ⟨hloc, hlo⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR
  ext x
  constructor
  · intro hx
    change M.incl x ∈ Submodule.span R (M.incl '' T) at hx
    have hxR : M.incl x ∈ R := by
      have hall : ∀ y ∈ Submodule.span R (M.incl '' T), y ∈ R := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx => obtain ⟨t, ht, rfl⟩ := hx; exact hAR (hT ht)
        | zero => exact zero_mem _
        | add x y _ _ a b => exact add_mem a b
        | smul r x _ a => exact mul_mem r.2 a
      exact hall _ hx
    obtain ⟨-, hlo'⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 (restrictSubalgebra_mem_spec h4 M hA hR)
    obtain ⟨u, hu, w, hw, hwU, hxe⟩ := hlo'.2 x hxR
    have hw0 : w ≠ 0 := hwU.2.1
    have hux : u = w * x := by rw [hxe]; field_simp
    have hu' : M.incl u ∈ Submodule.span R (M.incl '' T) := by
      rw [hux, map_mul]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mul_mem_span (hAR hw) hx
    obtain ⟨b, hb, hbU, hbu⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_submoduleSpan_iff_of_isLocalizationOf hlo).1 hu'
    have hbu' := mem_span_inclusion_span_restrictSubalgebra M hA T hbu
    have hb' := (mem_baseChangeSubalgebra_iff M _ b).1 (hA.le hb)
    obtain ⟨m, e, hh, he, hind, hmem, hexp⟩ := exists_sum_algebraMap_mul_inclusion_of_mem_span hS M 2
      ![Subalgebra.toSubmodule (M.restrictSubalgebra A), (Submodule.span (M.restrictSubalgebra A) T).restrictScalars M.valuation.integer] ![b, b * M.incl u]
      (by intro l; fin_cases l; exacts [hb', hbu'])
    have h0 : b = ∑ j, algebraMap g.Eb K (e j) * M.incl (hh 0 j) := hexp 0
    have h1 : b * M.incl u = ∑ j, algebraMap g.Eb K (e j) * M.incl (hh 1 j) := hexp 1
    have hd := hD kk g B K M (m + 1) e (fun j => hh 0 j * u - hh 1 j) hind (by
      simp only [map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, ← h1, ← mul_assoc, ← Finset.sum_mul, ← h0, sub_self])
    have hex : ∃ j, IsUnitIn R (M.incl (hh 0 j)) := by
      by_contra hno
      push Not at hno
      have : b ∈ span R (nonunitsIn R) := by
        rw [h0]
        refine Submodule.sum_mem _ fun j _ => ?_
        have hj : hh 0 j ∈ M.restrictSubalgebra A := hmem 0 j
        exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mul_mem_span (R.algebraMap_mem (⟨e j, he j⟩ : g.vE.integer)) (Submodule.subset_span ⟨hAR hj, hno j⟩)
      rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.span_nonunitsIn hloc] at this
      exact this.2 hbU
    obtain ⟨j, hj⟩ := hex
    have hjU : IsUnitIn (M.restrictSubalgebra R) (hh 0 j) := (isUnitIn_restrictSubalgebra_formField_iff_isUnitIn M).2 hj
    have hg : hh 1 j ∈ Submodule.span (M.restrictSubalgebra A) T := hmem 1 j
    have hg' : hh 1 j ∈ Submodule.span (M.restrictSubalgebra R) T :=
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_span_of_le (show M.restrictSubalgebra A ≤ M.restrictSubalgebra R from fun y hy => hAR hy) hg
    have hxe' : x = ((hh 0 j)⁻¹ * w⁻¹) * hh 1 j := by
      have h5 : hh 0 j * u = hh 1 j := sub_eq_zero.1 (hd j)
      have h6 := hjU.2.1
      rw [← h5, hxe]; field_simp
    rw [hxe']
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mul_mem_span (mul_mem hjU.2.2 hwU.2.2) hg'
  · intro hx
    change x ∈ Submodule.span (M.restrictSubalgebra R) T at hx
    show M.incl x ∈ Submodule.span R (M.incl '' T)
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ a b => rw [map_add]; exact add_mem a b
    | smul r x _ a =>
      have : M.incl (r • x) = M.incl r * M.incl x := by rw [← map_mul]; rfl
      rw [this]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mul_mem_span r.2 a

end

end Desingularization.SemistableReduction.LevelIdeals
