import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.VarietyLevelDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AffineChartsAndValuations
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

private theorem mem_span_of_forall_mem_span {R : Subalgebra vk.integer K} {S T : Set K} (h : ∀ x ∈ S, x ∈ span R T) {f : K}
    (hf : f ∈ span R S) : f ∈ span R T :=
  (Submodule.span_le.2 h : Submodule.span R S ≤ Submodule.span R T) hf

private theorem mem_of_subset_of_mem_span {A : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ A) {x : K} (hx : x ∈ span A S) : x ∈ A := by
  change x ∈ Submodule.span A S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact zero_mem A
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a =>
    show (r : K) * x ∈ A
    exact mul_mem r.2 a

private theorem mem_spec_of_le_of_isLocalSubalgebra {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {A R : Subalgebra vk.integer K} (hAX : spec A ⊆ X) (hR : R ∈ X)
    (hl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R) (hAR : A ≤ R) : R ∈ spec A := by
  obtain ⟨R', ⟨hR', hd⟩, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates hl hAR
  obtain ⟨O, hO, hOR⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.exists_isValuationSubalgebra_dominates vk hl
  rw [hX.2 R hR R' (hAX hR') O hO hOR (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_trans hOR hd)]
  exact hR'

private theorem exists_pow_mul_mem_of_mem_adjoin {A : Subalgebra vk.integer K} {G : Set K} {h : K} (hh : h ∈ A) (hG : ∀ γ ∈ G, h * γ ∈ A) {x : K}
    (hx : x ∈ Algebra.adjoin vk.integer G) : ∃ N : ℕ, h ^ N * x ∈ A := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, by rw [pow_one]; exact hG x hx⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact A.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    rw [show h ^ (N + M) * (x + y) = h ^ M * (h ^ N * x) + h ^ N * (h ^ M * y) by ring]
    exact add_mem (mul_mem (pow_mem hh M) hN) (mul_mem (pow_mem hh N) hM)
  | mul x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    rw [show h ^ (N + M) * (x * y) = (h ^ N * x) * (h ^ M * y) by ring]
    exact mul_mem hN hM

private theorem exists_pow_mul_mem_span_of_isUnitIn {A : Subalgebra vk.integer K} {S : Set K} {h σ : K} (hh : h ∈ A)
    (H : ∀ R ∈ spec A, IsUnitIn R h → σ ∈ span R S) : ∃ N : ℕ, h ^ N * σ ∈ span A S := by
  let I : Ideal A :=
    { carrier := {a | (a : K) * σ ∈ Submodule.span A S}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_mul]; exact add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c {a} ha => by
        simp only [smul_eq_mul, Set.mem_ofPred_eq, Subalgebra.coe_mul, mul_assoc]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mul_mem_span c.2 ha }
  have hr : (⟨h, hh⟩ : A) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hIp, hp⟩
    by_contra hhp
    have hR : localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
    obtain ⟨b, hb, u, m⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_span_iff_of_isLocalizationOf (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalizationOf_localizationAt hp)).1 (H _ hR (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.isUnitIn_localizationAt hhp))
    exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hp ⟨b, hb⟩).1 (hIp (show (⟨b, hb⟩ : A) ∈ I from m)) u
  obtain ⟨N, hN⟩ := hr
  have h1 : (((⟨h, hh⟩ : A) ^ N : A) : K) * σ ∈ Submodule.span A S := hN
  rw [SubmonoidClass.coe_pow] at h1
  exact ⟨N, h1⟩

end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

private theorem exists_restrictSubalgebra_mul_mem_of_mem_localizationAt (h4 : FormOfLocalizationEqOverSubfield.{u}) {B : Subfield g.Eb} (M : FunctionFieldFormOver g B K) {A : Subalgebra g.vE.integer K}
    (hA : IsChartDefinedOverForm M A) {p : Ideal A} (hp : p.IsPrime) {G : Set K} (hG : G.Finite) (hM : ∀ γ ∈ G, ∃ y : M.FormField, M.incl y = γ)
    (hR : ∀ γ ∈ G, γ ∈ localizationAt A p) : ∃ b : M.restrictSubalgebra A, M.restrictSubalgebraHom A b ∉ p ∧ ∀ γ ∈ G, M.incl (b : M.FormField) * γ ∈ A := by
  induction G, hG using Set.Finite.induction_on with
  | empty =>
    exact ⟨1, by rw [map_one]; exact (Ideal.ne_top_iff_one p).1 hp.ne_top, fun γ hγ => absurd hγ (Set.notMem_empty γ)⟩
  | @insert γ G _ _ ih =>
    obtain ⟨b, hbp, hbG⟩ := ih (fun x hx => hM x (Set.mem_insert_of_mem γ hx)) (fun x hx => hR x (Set.mem_insert_of_mem γ hx))
    obtain ⟨y, hy⟩ := hM γ (Set.mem_insert γ G)
    have hy' : y ∈ M.restrictSubalgebra (localizationAt A p) := by
      show M.incl y ∈ localizationAt A p
      rw [hy]; exact hR γ (Set.mem_insert γ G)
    rw [h4 kk g B K M A p hp hA] at hy'
    have hq : (p.comap (M.restrictSubalgebraHom A)).IsPrime := Ideal.comap_isPrime (M.restrictSubalgebraHom A) p
    obtain ⟨a, c, hc, e⟩ := (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_localizationAt_iff hq).1 hy'
    have hc0 : (c : M.FormField) ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.coe_ne_zero_of_not_mem hc
    have e1 : (c : M.FormField) * y = a := by rw [e]; field_simp
    have e2 : M.incl (c : M.FormField) * γ = M.incl (a : M.FormField) := by rw [← hy, ← map_mul, e1]
    refine ⟨b * c, ?_, fun x hx => ?_⟩
    · rw [map_mul]; exact fun h => (hp.mem_or_mem h).elim hbp hc
    · rw [Subalgebra.coe_mul, map_mul]
      rcases hx with rfl | hx
      · rw [mul_assoc, e2]; exact mul_mem b.2 a.2
      · rw [mul_right_comm]; exact mul_mem (hbG x hx) c.2

theorem idealHasFormOnCharts_of_cover_generated_over_form (h4 : FormOfLocalizationEqOverSubfield.{u}) {B : Subfield g.Eb} (M : FunctionFieldFormOver g B K) {X : ModelSpace g.vE K} {𝔱 : IdealSheaf g.vE K}
    (hX : IsSeparatedVariety X) (hI : IsCoherentIdealSheaf X 𝔱) {s : Set (Subalgebra g.vE.integer K)} (hXs : X = ⋃ A ∈ s, spec A)
    (hs : ∀ A ∈ s, ∃ G S : Set K, G.Finite ∧ (∀ x ∈ G, ∃ y : M.FormField, M.incl y = x) ∧ (∀ x ∈ S, ∃ y : M.FormField, M.incl y = x) ∧
      A = Algebra.adjoin g.vE.integer G ∧ ∀ R ∈ spec A, 𝔱 R = span R S) : IdealHasFormOnCharts M X 𝔱 := by
  intro A hA hAM hAX
  obtain ⟨S, hSf, hSA, -, hS⟩ := hI A hA hAX
  let J : Set K := {x | (∃ y : M.FormField, M.incl y = x) ∧ x ∈ span A S}
  have key : ∀ f ∈ S, f ∈ span A J := by
    intro f hf
    refine Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_span_iff_forall_mem_spec.2 fun R hR => ?_
    obtain ⟨p, hp, rfl⟩ := hR
    have hRs : localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
    have hRX := hAX hRs
    rw [hXs] at hRX
    obtain ⟨A', hA's, hRA'⟩ := Set.mem_iUnion₂.1 hRX
    obtain ⟨G, S', hGf, hGensMem, hS'M, hA'e, hS'⟩ := hs A' hA's
    have hA'X : spec A' ⊆ X := by rw [hXs]; exact Set.subset_biUnion_of_mem (u := spec) hA's
    have hGA' : ∀ γ ∈ G, γ ∈ A' := fun γ hγ => by rw [hA'e]; exact Algebra.subset_adjoin hγ
    obtain ⟨b, hbp, hbG⟩ := exists_restrictSubalgebra_mul_mem_of_mem_localizationAt h4 M hAM hp hGf hGensMem (fun γ hγ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRA' (hGA' γ hγ))
    have hbA : M.incl (b : M.FormField) ∈ A := b.2
    have hbU : IsUnitIn (localizationAt A p) (M.incl (b : M.FormField)) := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.isUnitIn_localizationAt hbp
    have hf' : f ∈ span (localizationAt A p) S' := by
      rw [← hS' _ hRA', hS _ hRs]; exact Submodule.subset_span hf
    refine mem_span_of_forall_mem_span (fun σ hσ => ?_) hf'
    obtain ⟨N, hN⟩ := exists_pow_mul_mem_span_of_isUnitIn (S := S) (σ := σ) hbA (fun R hR hu => by
      have hA'R : A' ≤ R := by
        intro x hx
        rw [hA'e] at hx
        obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_adjoin hbA hbG hx
        have h1 := mul_mem (pow_mem hu.2.2 n) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR hn)
        rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu.2.1, one_pow, one_mul] at h1
      have hR' := mem_spec_of_le_of_isLocalSubalgebra hX hA'X (hAX hR) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR).1 hA'R
      rw [← hS R hR, hS' R hR']
      exact Submodule.subset_span hσ)
    obtain ⟨y, hy⟩ := hS'M σ hσ
    have hJm : M.incl (b : M.FormField) ^ N * σ ∈ J := ⟨⟨(b : M.FormField) ^ N * y, by rw [map_mul, map_pow, hy]⟩, hN⟩
    have h2 : (M.incl (b : M.FormField) ^ N)⁻¹ * (M.incl (b : M.FormField) ^ N * σ) ∈ span (localizationAt A p) J :=
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mul_mem_span (by rw [← inv_pow]; exact pow_mem hbU.2.2 N) (Submodule.subset_span hJm)
    rwa [inv_mul_cancel_left₀ (pow_ne_zero N hbU.2.1)] at h2
  have e1 : span A S = span A J :=
    Set.Subset.antisymm (fun f hf => mem_span_of_forall_mem_span key hf) (fun f hf => mem_span_of_forall_mem_span (by intro x hx; exact hx.2) hf)
  obtain ⟨T, hTJ, hTf, hT⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.exists_finite_subset_span_eq_of_fg g.vE (A := A) (S := J) ⟨S, hSf, e1⟩ (fun x hx => mem_of_subset_of_mem_span hSA hx.2)
  have e2 : span A S = span A T := e1.trans hT.symm
  have hTr : T ⊆ Set.range M.incl := fun x hx => (hTJ hx).1
  refine ⟨M.incl ⁻¹' T, hTf.preimage M.incl.injective.injOn, fun y hy => mem_of_subset_of_mem_span hSA (hTJ hy).2, fun R hR => ?_⟩
  rw [Set.image_preimage_eq_of_subset hTr, hS R hR]
  have hAR := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR
  refine Set.Subset.antisymm (fun f hf => mem_span_of_forall_mem_span (fun x hx => ?_) hf) (fun f hf => mem_span_of_forall_mem_span (fun x hx => ?_) hf)
  · have hx' : x ∈ span A T := by rw [← e2]; exact Submodule.subset_span hx
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_span_of_le hAR hx'
  · have hx' : x ∈ span A S := by rw [e2]; exact Submodule.subset_span hx
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_span_of_le hAR hx'

end

theorem idealLevelDescends_of_directed_of_union (hd : SmallFormsUnderDirected.{u}) (hu : FormIsUnionOfFiniteLevelForms.{u}) (h4 : FormOfLocalizationEqOverSubfield.{u}) : IdealLevelDescends.{u} := by
  intro kk _ g K _ _ L F₁ X 𝔱 hF₁ hX hI hXL hL
  obtain ⟨s, hs, hA, hXs⟩ := hXL
  have hsub : ∀ A ∈ s, spec A ⊆ X := fun A hAs => by rw [hXs]; exact Set.subset_biUnion_of_mem (u := spec) hAs
  have hg : ∀ A ∈ s, ∃ G S : Set K, G.Finite ∧ S.Finite ∧ (∀ x ∈ G, ∃ y : L.FormField, L.incl y = x) ∧
      (∀ x ∈ S, ∃ y : L.FormField, L.incl y = x) ∧ A = Algebra.adjoin g.vE.integer G ∧ ∀ R ∈ spec A, 𝔱 R = span R S := by
    intro A hAs
    obtain ⟨G, hGf, hGL, hGe⟩ := exists_finite_generators_of_isChartDefinedOverForm (hA A hAs).1.1 (hA A hAs).2
    obtain ⟨S, hSf, -, hS⟩ := hL A (hA A hAs).1 (hA A hAs).2 (hsub A hAs)
    exact ⟨G, L.incl '' S, hGf, hSf.image _, hGL, fun x hx => by obtain ⟨y, -, hy⟩ := hx; exact ⟨y, hy⟩, hGe, hS⟩
  choose! G S hGf hSf hGL hSL hGe hS using hg
  obtain ⟨F₂, h2, h3, h5⟩ := eventually_subset_range_of_finite hd hu hF₁ (Y := ⋃ A ∈ s, (G A ∪ S A))
    (hs.biUnion fun A hAs => (hGf A hAs).union (hSf A hAs)) (fun x hx => by
      obtain ⟨A, hAs, hxA⟩ := Set.mem_iUnion₂.1 hx
      exact hxA.elim (hGL A hAs x) (hSL A hAs x))
  refine ⟨F₂, h2, h3, fun F hF hFL hϖ => idealHasFormOnCharts_of_cover_generated_over_form h4 F hX hI hXs fun A hAs =>
    ⟨G A, S A, hGf A hAs, fun x hx => ?_, fun x hx => ?_, hGe A hAs, hS A hAs⟩⟩
  · exact h5 F hF hFL hϖ x (Set.mem_iUnion₂.2 ⟨A, hAs, Or.inl hx⟩)
  · exact h5 F hF hFL hϖ x (Set.mem_iUnion₂.2 ⟨A, hAs, Or.inr hx⟩)

theorem idealLevelDescends (h4 : FormOfLocalizationEqOverSubfield.{u}) : IdealLevelDescends.{u} := idealLevelDescends_of_directed_of_union smallFormsUnderDirected formIsUnionOfFiniteLevelForms h4

end Desingularization.SemistableReduction.LevelIdeals
