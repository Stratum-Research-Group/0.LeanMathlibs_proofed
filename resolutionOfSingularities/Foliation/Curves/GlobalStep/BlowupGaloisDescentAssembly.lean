import Foliation.Curves.GlobalStep.BlowupGaloisDescentComponents

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra GlobalStep

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem algebraMap_mem_integralClosureInField (A : Subalgebra k K) {a : K} (ha : a ∈ A) : algebraMap K L a ∈ (integralClosureInField A : Set L) := by
  refine ⟨Polynomial.X - Polynomial.C a, Polynomial.monic_X_sub_C a, fun j => ?_, by simp⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> simp_all [A.one_mem, A.zero_mem, A.neg_mem]

theorem algebraMap_mem_span_image_of_mem_spanIn (A : Subalgebra k K) (At : Subalgebra k L) (hAAt : ∀ a ∈ A, algebraMap K L a ∈ At)
    {S : Set K} {y : K} (hy : y ∈ spanIn A S) :
    algebraMap K L y ∈ (Submodule.span At (algebraMap K L '' S) : Set L) := by
  unfold spanIn at hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : algebraMap K L (a • x) = (⟨algebraMap K L (a : K), hAAt a a.2⟩ : At) • algebraMap K L x := by
      simp [Algebra.smul_def]
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem mem_of_mem_spanIn_of_subset (R : Subalgebra k K) {S : Set K} (hS : S ⊆ R) {y : K} (hy : y ∈ spanIn R S) : y ∈ R := by
  unfold spanIn at hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Algebra.smul_def]; exact R.mul_mem a.2 hx

end

theorem exists_galoisStableIdeal_blowup_descent_of_chart_descent_centre (hC : ExistsGaloisStableBlowupThroughPoint.{u}) (hI : GaloisStableBlowupEqBaseIdealBlowup.{u}) (hD : BlowupExtendedIdealGaloisDescent.{u}) (hCen : ContractionOfPointIsCentre.{u}) : ExistsGaloisStableBlowupOverChart.{u} := by
  intro k K _ _ _ _ W hW β hβ w hwL A hA hAW hcen L _ _ _ _ _ _ At hAt S hSloc hSfrac Co r x' α s hCo hx'
    hSint hAtS h2 h3 h4 h5 h6
  have := perfectBaseField_of_charZero' k
  have hAAt : ∀ a ∈ A, algebraMap K L a ∈ At := fun a ha => by
    rw [← SetLike.mem_coe, hAt]; exact algebraMap_mem_integralClosureInField A ha

  obtain ⟨Sβ, hSβfin, hSβA, -, hSβ⟩ := hβ A hA hAW
  have hSβsec : ∀ g ∈ Sβ, g ∈ A ∧ ∀ R ∈ spec A, g ∈ β R := fun g hg =>
    ⟨hSβA hg, fun R hR => by rw [hSβ R hR]; exact Submodule.subset_span hg⟩
  have h5' : ∀ g ∈ Sβ, ∃ c ∈ S, algebraMap K L g = (∏ i, x' i) * c := fun g hg =>
    h5 g (hSβA hg) (hSβsec g hg).2
  obtain ⟨vt, hv1, hvS, hvmul, hvnon, hvA⟩ := h6

  have hvg : ∃ g ∈ Sβ, vt (algebraMap K L g) ≠ 0 := by
    obtain ⟨⟨hwRW, h1β, -⟩, -⟩ := hwL
    obtain ⟨R0, hR0, hcR0⟩ := hcen
    have hwA : w.R ∈ spec A :=
      Localizations.mem_spec_trans hR0 (((ChartProperties.normalVarietyProperties k).gen hW (hAW hR0)).2 ⟨hwRW, hcR0.1⟩)
    have hAw : A ≤ w.R := Localizations.le_of_mem_spec hwA
    change (1 : K) ∈ β w.R at h1β
    rw [hSβ _ hwA] at h1β
    by_contra hno
    simp only [not_exists, not_and, ne_eq, not_not] at hno
    have hsub : Sβ ⊆ nonUnits w.R := fun g hg => by
      refine ⟨hAw (hSβA hg), ?_⟩
      have h0 : w.v g = 0 := by rw [← hvA g (hSβA hg)]; exact hno g hg
      exact (w.supp g (hAw (hSβA hg))).1 h0
    have h1 : (1 : K) ∈ nonUnits w.R := by
      rw [← Localizations.spanIn_nonUnits_eq ((ChartProperties.valuationPointAxioms k).loc w)]
      exact Submodule.span_mono hsub h1β
    exact h1.2 ⟨w.R.one_mem, one_ne_zero, by simp [w.R.one_mem]⟩
  obtain ⟨G, hGfin, hGAt, hG0, hGσ, hSG, ⟨M, hM⟩, hSQ⟩ :=
    hC k K A hA L At hAt S hSloc hSfrac Co r x' α s hCo hx' hSint hAtS h2 h3 h4 Sβ hSβfin hSβA h5' vt hv1 hvS
      hvmul hvnon hvg
  obtain ⟨SA, n, hSAfin, hSAA, hSA0, hnbl, hprod⟩ := hI k K A hA L At hAt G hGfin hGAt hG0 hGσ
  obtain ⟨hD1, hD2, hD3⟩ := hD k K A hA L At hAt SA hSAfin hSAA hSA0
  have hcen' := hCen k K A hA L At hAt w hcen S hAtS vt hv1 hvS hvmul hvnon hvA hSQ

  have hpw : ∀ f : Fin (M * n) → K, (∀ i, f i ∈ spanIn A Sβ) → ∏ i, f i ∈ spanIn A SA := by
    intro f hf
    rw [← (finProdFinEquiv).prod_comp, Fintype.prod_prod_type_right]
    refine hprod (fun v => ∏ u, f (finProdFinEquiv (u, v))) fun v => ⟨?_, ?_⟩
    · exact A.prod_mem fun u _ => mem_of_mem_spanIn_of_subset A hSβA (hf _)
    · exact hM _ fun u => hf _

  let JA : IdealSheaf k K := fun R => spanIn R SA
  have hAle : ∀ A', spec A' ⊆ spec A → A ≤ A' := fun A' h x hx =>
    Localizations.mem_iff_forall_mem_spec.2 (fun R hR => Localizations.le_of_mem_spec (h hR) hx)
  have hJA : IsCoherentIdeal (spec A) JA := fun A' _ hsub =>
    ⟨SA, hSAfin, fun x hx => hAle A' hsub (hSAA hx), hSA0, fun R _ => rfl⟩
  have hvarA : IsNormalVariety (spec A) := (ChartProperties.normalVarietyProperties k).spec_var hA
  obtain ⟨hJidl, hJeq, hJcos, -⟩ := (ChartProperties.closureExtensionProperties k) hW hvarA hJA
  have hcosA : IsCosupportedIn (spec A) JA (pullback W β) := by
    intro R hR
    rw [(ChartProperties.idealSheafAxioms k).pull_self hW hβ (hAW hR), hSβ R hR]
    intro z hz
    have hAR : A ≤ R := Localizations.le_of_mem_spec hR
    refine ⟨mem_of_mem_spanIn_of_subset R (fun x hx => hAR (hSβA hx)) hz, M * n, ?_⟩
    have hz' : z ^ (M * n) ∈ Submodule.span R Sβ ^ (M * n) := Submodule.pow_mem_pow _ hz _
    rw [Submodule.span_pow] at hz'
    refine (Submodule.span_le.2 ?_) hz'
    intro y hy
    obtain ⟨f, rfl⟩ := Set.mem_pow.1 hy
    rw [List.prod_ofFn]
    exact Submodule.subset_span (Localizations.mem_span_of_le hAR (hpw (fun i => (f i : K)) fun i => Submodule.subset_span (f i).2))
  have hJcos' := hJcos β hβ hcosA
  have hopen : IsOpenSubspace (spec A) W := ⟨hAW, fun R hR => ⟨A, hA, hR, subset_rfl⟩⟩
  have hres := ((ChartProperties.normalizedBlowupChartDescription k).res hW hJidl hopen).1
  have hcong : normalizedBlowup (spec A) (extendByClosure (spec A) JA) = normalizedBlowup (spec A) JA :=
    (ChartProperties.normalizedBlowupChartDescription k).congr (fun R hR => hJeq R hR)
  have hSa : S ∈ normalizedBlowup (spec At) (fun R => spanIn R (algebraMap K L '' SA)) := by rw [hnbl]; exact hSG
  refine ⟨algebraMap K L '' SA, extendByClosure (spec A) JA, hSAfin.image _, ?_, ?_, ⟨M * n, ?_⟩, hJidl, hJcos',
    hSa, ?_, ?_, hcen', ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact hAAt a (hSAA ha)
  · rintro σ _ ⟨a, ha, rfl⟩
    rw [AlgEquiv.commutes]; exact Submodule.subset_span ⟨a, ha, rfl⟩
  · intro f hf
    refine algebraMap_mem_span_image_of_mem_spanIn A At hAAt (hpw f fun i => ?_)
    exact Localizations.mem_spanIn_iff_forall_mem_spec.2 fun R hR => by rw [← hSβ R hR]; exact (hf i).2 R hR
  · intro R hR
    constructor
    · rintro ⟨R0, hR0, hdom⟩
      have h' : R ∈ normalizedBlowup (spec A) (extendByClosure (spec A) JA) := by rw [hres]; exact ⟨hR, R0, hR0, hdom⟩
      rw [hcong] at h'
      exact hD2 R h'
    · rintro ⟨p, hp, rfl⟩
      have h' := hD1 p hp
      rw [← hcong, hres] at h'
      exact h'.2
  · have h' := hD1 S hSa
    rw [← hcong, hres] at h'
    exact h'.1
  · intro p hp he
    exact hD3 S hSa p hp he.symm

end Foliation.Curves.GlobalStep
