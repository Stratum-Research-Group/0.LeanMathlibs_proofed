import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DividedPowerSpans
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
variable {R R' ξ : Subalgebra vk.integer K} {J0 I : Set K} {j : K} {e c M : ℕ}

theorem mem_subalgebra_of_mem_span_of_subset {B : Subalgebra vk.integer K} {S : Set K} (hS : S ⊆ B) {y : K} (hy : y ∈ Submodule.span B S) : y ∈ B := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 hx

theorem self_le_normalization (A : Subalgebra vk.integer K) : A ≤ normalization A := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral A x from (isIntegral_algebraMap (R := A) (A := K) (x := ⟨x, hx⟩)))

theorem nonunits_centerOn_eq_span_idealQuotient_of_artinRees {O' C1 : Subalgebra vk.integer K} {Ij : Set K} (hO : O' = adjoinSet R ((fun f => f / j) '' J0)) (hIj : Ij = (fun f => f / j ^ (2 * e)) '' I)
    (hC : C1 = adjoinSet O' Ij) (hξ : IsLocalSubalgebra ξ) (hR' : IsLocalSubalgebra R') (hle : R' ≤ ξ) (hj : j ∈ J0) (hjR : j ∈ R) (hju : IsUnitIn ξ j) (hI : I ⊆ nonunitsIn ξ) (hC1 : C1 ≤ R')
    (key : ∀ n : ℕ, ∀ f ∈ ((Submodule.span R J0) ^ (n + c) : Submodule R K), f ∈ nonunitsIn ξ → f ∈ ((Submodule.span R J0) ^ n * Submodule.span R I : Submodule R K))
    (hc : c + M ≤ 2 * e) :
    ({f | f ∈ centerOn R' C1 ∧ f ∈ nonunitsIn ξ} = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (centerOn R' C1) Ij) ∧ (∀ f ∈ centerOn R' C1, ∃ c ∈ centerOn R' O', f - c ∈ nonunitsIn ξ) ∧
      ∀ f ∈ centerOn R' O', f ∈ nonunitsIn ξ → f / j ^ M ∈ {f | f ∈ centerOn R' C1 ∧ f ∈ nonunitsIn ξ} := by
  have hOC : O' ≤ C1 := hC ▸ le_adjoin _ _
  have hIjC : Ij ⊆ C1 := hC ▸ subset_adjoin _ _
  have hO'R' : O' ≤ R' := hOC.trans hC1
  have hIjm : Ij ⊆ nonunitsIn ξ := by
    rw [hIj]; rintro _ ⟨i, hi, rfl⟩
    exact div_mem_nonunitsIn hξ (hI hi) (isUnitIn_pow hju _)
  have hB1ξ : centerOn R' C1 ≤ ξ := (centerOn_le hC1).trans hle
  have sup : ∀ y, y ∈ Submodule.span (centerOn R' C1) Ij → y ∈ centerOn R' C1 ∧ y ∈ nonunitsIn ξ := fun y hy =>
    ⟨mem_subalgebra_of_mem_span_of_subset (hIjC.trans (le_centerOn _ _)) hy, mem_nonunitsIn_of_mem_span hξ hB1ξ hIjm hy⟩
  have smallM : ∀ (M' : ℕ), c + M' ≤ 2 * e → ∀ y ∈ O', y ∈ nonunitsIn ξ → y / j ^ M' ∈ Submodule.span O' Ij := by
    intro M' hM' y hy hm
    rw [hO] at hy ⊢; rw [hIj]
    exact div_pow_mem_span_div_of_mem_nonunitsIn hξ hj hjR hju key hM' hy hm
  have form : ∀ a ∈ C1, ∃ o ∈ O', a - o ∈ Submodule.span C1 Ij := by
    intro a ha
    rw [hC] at ha ⊢
    exact exists_sub_mem_span_of_mem_adjoinSet ha
  have invB : ∀ b ∈ C1, IsUnitIn R' b → b⁻¹ ∈ centerOn R' C1 := fun b hb hu => subset_adjoin _ _ ⟨b, hb, hu, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · ext f
    constructor
    · rintro ⟨hf, hm⟩
      obtain ⟨a, ha, b, hb, hu, rfl⟩ := (mem_centerOn_iff hR' hC1).1 hf
      have ham : a ∈ nonunitsIn ξ := by
        have := mul_mem_nonunitsIn hξ (hle hu.1) hm
        rwa [mul_div_cancel₀ _ hu.2.1] at this
      obtain ⟨o, ho, h1⟩ := form a ha
      have hom : o ∈ nonunitsIn ξ := by
        have := sub_mem_nonunitsIn hξ ham (mem_nonunitsIn_of_mem_span hξ (hC1.trans hle) hIjm h1)
        rwa [sub_sub_cancel] at this
      have h2 : o ∈ Submodule.span O' Ij := by
        have := smallM 0 (by omega) o ho hom
        rwa [pow_zero, div_one] at this
      have h3 : a ∈ Submodule.span C1 Ij := by
        have := Submodule.add_mem _ (mem_span_of_le hOC h2) h1
        rwa [add_sub_cancel] at this
      show a / b ∈ Submodule.span (centerOn R' C1) Ij
      rw [div_eq_mul_inv, mul_comm]
      exact mul_mem_span (invB b hb hu) (mem_span_of_le (le_centerOn _ _) h3)
    · intro hf; exact sup f hf
  · intro f hf
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := (mem_centerOn_iff hR' hC1).1 hf
    obtain ⟨o, ho, h1⟩ := form a ha
    obtain ⟨o', ho', h2⟩ := form b hb
    have m1 := mem_nonunitsIn_of_mem_span hξ (hC1.trans hle) hIjm h1
    have m2 := mem_nonunitsIn_of_mem_span hξ (hC1.trans hle) hIjm h2
    have hu' : IsUnitIn R' o' := by
      have := isUnitIn_sub_of_mem_nonunitsIn hR' hu (mem_nonunitsIn_of_le hle (sub_mem hu.1 (hO'R' ho')) m2)
      rwa [sub_sub_cancel] at this
    refine ⟨o / o', (mem_centerOn_iff hR' hO'R').2 ⟨o, ho, o', ho', hu', rfl⟩, ?_⟩
    have e1 : a / b - o / o' = ((a - o) * o' - o * (b - o')) / (b * o') := by
      have := hu.2.1; have := hu'.2.1
      field_simp
      ring
    rw [e1]
    refine div_mem_nonunitsIn hξ (sub_mem_nonunitsIn hξ ?_ ?_) (IsUnitIn.mono hle (IsUnitIn.mul hu hu'))
    · rw [mul_comm]; exact mul_mem_nonunitsIn hξ (hle (hO'R' ho')) m1
    · exact mul_mem_nonunitsIn hξ (hle (hO'R' ho)) m2
  · intro f hf hm
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := (mem_centerOn_iff hR' hO'R').1 hf
    have ham : a ∈ nonunitsIn ξ := by
      have := mul_mem_nonunitsIn hξ (hle hu.1) hm
      rwa [mul_div_cancel₀ _ hu.2.1] at this
    have h2 := smallM M hc a ha ham
    apply sup
    have e1 : a / b / j ^ M = b⁻¹ * (a / j ^ M) := by
      rw [div_div, div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    rw [e1]
    exact mul_mem_span (invB b (hOC hb) hu) (mem_span_of_le (hOC.trans (le_centerOn _ _)) h2)

end

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem DilatationContext.Hypotheses.isLocalSubalgebra_centerAlgebra {X : DilatationContext g} {𝒬 : List X.L.FormField} (hX : X.Hypotheses 𝒬) : IsLocalSubalgebra X.ξ := by
  obtain ⟨A, _, hA, _⟩ := hX.set.op.2 X.ξ hX.set.memY
  exact (mem_spec_iff.1 hA).1

theorem LocalData.IsAdapted.isLocalSubalgebra_blowupPoint {X : DilatationContext g} {P : LocalData X} {xs : List (X.L.FormField × ℕ)} (hP : P.IsAdapted xs) : IsLocalSubalgebra P.R' := (mem_spec_iff.1 hP.sp).1

theorem LocalData.IsAdapted.dilatedAlgebra_le_blowupPoint {X : DilatationContext g} {P : LocalData X} {xs : List (X.L.FormField × ℕ)} (hP : P.IsAdapted xs) : P.dilatedAlgebra xs ≤ P.R' :=
  (self_le_normalization _).trans (le_of_mem_spec hP.sp)

theorem LocalData.IsAdapted.chartAlgebra_le_blowupPoint {X : DilatationContext g} {P : LocalData X} {xs : List (X.L.FormField × ℕ)} (hP : P.IsAdapted xs) : P.adjoinIdealQuotient ≤ P.R' := (le_adjoin _ _).trans hP.dilatedAlgebra_le_blowupPoint

theorem LocalData.IsAdapted.blowupChart_le_blowupPoint {X : DilatationContext g} {P : LocalData X} {xs : List (X.L.FormField × ℕ)} (hP : P.IsAdapted xs) : P.blowupChartAlgebra ≤ P.R' := (le_adjoin _ _).trans hP.chartAlgebra_le_blowupPoint

theorem LocalData.IsAdapted.point_le_centerAlgebra {X : DilatationContext g} {P : LocalData X} {xs : List (X.L.FormField × ℕ)} (hP : P.IsAdapted xs) : P.R ≤ X.ξ := hP.dom.1.trans hP.le

theorem LocalData.IsAdapted.generator_mem_point {X : DilatationContext g} {P : LocalData X} {xs : List (X.L.FormField × ℕ)} (hP : P.IsAdapted xs) : P.j ∈ P.R := hP.jmem.1

theorem LocalData.IsAdapted.generators_subset_nonunitsIn {X : DilatationContext g} {P : LocalData X} {xs : List (X.L.FormField × ℕ)} (hP : P.IsAdapted xs) : P.idealInMaximal ⊆ nonunitsIn X.ξ := fun _ hf => hf.2 hP.point_le_centerAlgebra

theorem ArtinReesAt.mem_span_pow_mul_closureIdeal_of_mem_nonunitsIn {X : DilatationContext g} {s d c : ℕ} {R : Subalgebra X.L.valuation.integer X.L.FormField} (h : ArtinReesAt X s d c Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal 1 R) :
    ∀ n : ℕ, ∀ f ∈ ((Submodule.span R (X.baseIdeal s d R)) ^ (n + c) : Submodule R X.L.FormField), f ∈ nonunitsIn X.ξ →
      f ∈ ((Submodule.span R (X.baseIdeal s d R)) ^ n * Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R) : Submodule R X.L.FormField) := by
  intro n f hf hm
  have h1 := h n f (subset_span ⟨f, hf, 1, one_mem R, (mul_one f).symm⟩) (by rwa [div_one])
  refine (Submodule.span_le.2 ?_) h1
  rintro _ ⟨a, ha, b, hb, rfl⟩
  refine Submodule.mul_mem_mul ha ((Submodule.span_le.2 ?_) hb)
  rintro _ ⟨i, hi, r, hr, rfl⟩
  rw [mul_comm]
  exact mul_mem_span hr (subset_span hi)

theorem firstBlowupRingOfArtinRees [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : FirstBlowupRingOfArtinRees g := by
  intro X D _ hX P c M hP hk hc
  obtain ⟨h1, h2, h3⟩ := nonunits_centerOn_eq_span_idealQuotient_of_artinRees (O' := P.blowupChartAlgebra) (C1 := P.adjoinIdealQuotient) (Ij := P.idealQuotient) rfl rfl rfl hX.isLocalSubalgebra_centerAlgebra hP.isLocalSubalgebra_blowupPoint hP.le hP.jmem hP.generator_mem_point hP.ju hP.generators_subset_nonunitsIn hP.chartAlgebra_le_blowupPoint hk.mem_span_pow_mul_closureIdeal_of_mem_nonunitsIn hc
  exact ⟨h1, h2, h3⟩

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
