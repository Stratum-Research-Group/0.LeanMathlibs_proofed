import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.SeriesPoleEvalNormBounds
import Desingularization.SemistableReduction.StableCharts.HenselizationPointExtension
import Desingularization.SemistableReduction.StableCharts.ResidueProductChart
import Desingularization.SemistableReduction.StableCharts.ChartHenselizationClosed
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem normValuation_algebraMap_eq_one_of_largeField (hB : LargeField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
  have h := hB.triv c hc
  show ‖algebraMap k Ω c‖₊ = 1
  exact NNReal.coe_injective (by simpa using h)

theorem exists_intermediateField_trdeg_finite_containing_range (C : MonomialChart (normValuation Ω) L) (Q : C.R →ₐ[k] Ω) (hQ : ∀ f : C.R, ‖Q f - f‖ < 1) :
    ∃ M : IntermediateField k Ω, Algebra.trdeg k M < Cardinal.aleph0 ∧ ∀ f, Q f ∈ M := by
  classical
  obtain ⟨B, hB, hR⟩ := C.aff
  obtain ⟨s, hs⟩ := hB.1
  have hBR : ∀ x ∈ B, x ∈ C.R := fun x hx => by
    have : x ∈ localizationSetAtCenter (normValuation Ω) B := ⟨x, hx, 1, one_mem _, by simp, by simp⟩
    rw [← hR] at this; exact this
  have hsR : ∀ x : s, (x : Ω) ∈ C.R := fun x =>
    hBR x (hs ▸ Algebra.subset_adjoin (Finset.mem_coe.2 x.2))
  let gen : s → Ω := fun x => Q ⟨x, hsR x⟩
  let M : IntermediateField k Ω := IntermediateField.adjoin k (Set.range gen)
  have hfg : M.FG := IntermediateField.fg_adjoin_of_finite (Set.finite_range gen)
  have : Algebra.EssFiniteType k M := IntermediateField.essFiniteType_iff.2 hfg
  refine ⟨M, trdeg_lt_aleph0 k M, ?_⟩
  have hA : ∀ x (hx : x ∈ Algebra.adjoin k (s : Set Ω)) (hxR : x ∈ C.R), Q ⟨x, hxR⟩ ∈ M := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      intro hxR
      exact IntermediateField.subset_adjoin k _ ⟨⟨x, Finset.mem_coe.1 hx⟩, rfl⟩
    | algebraMap c =>
      intro hxR
      have e : (⟨algebraMap k Ω c, hxR⟩ : C.R) = algebraMap k C.R c := rfl
      rw [e, AlgHom.commutes]; exact M.algebraMap_mem c
    | add x y hx hy ihx ihy =>
      intro hxR
      have hx' := hBR x (hs ▸ hx)
      have hy' := hBR y (hs ▸ hy)
      have e : (⟨x + y, hxR⟩ : C.R) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
      rw [e, map_add]; exact M.add_mem (ihx hx') (ihy hy')
    | mul x y hx hy ihx ihy =>
      intro hxR
      have hx' := hBR x (hs ▸ hx)
      have hy' := hBR y (hs ▸ hy)
      have e : (⟨x * y, hxR⟩ : C.R) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
      rw [e, map_mul]; exact M.mul_mem (ihx hx') (ihy hy')
  intro f
  have hf : (f : Ω) ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hR]; exact f.2
  obtain ⟨g, hg, h, hh, h1, e⟩ := hf
  have h1' : ‖h‖ = 1 := by
    have h2 : ‖h‖₊ = 1 := h1
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h2; simpa using this
  have h0 : h ≠ 0 := by rintro rfl; simp at h1'
  have hgR := hBR g hg
  have hhR := hBR h hh
  have em : f * ⟨h, hhR⟩ = ⟨g, hgR⟩ := Subtype.ext (by
    change (f : Ω) * h = g
    rw [e, div_mul_cancel₀ _ h0])
  have eQ := congrArg Q em
  rw [map_mul] at eQ
  have hQh : Q ⟨h, hhR⟩ ≠ 0 := by
    intro h0'
    have := norm_eq_one_of_norm_sub_lt_one h1' (hQ ⟨h, hhR⟩)
    rw [h0', norm_zero] at this; exact zero_ne_one this
  have : Q f = Q ⟨g, hgR⟩ / Q ⟨h, hhR⟩ := by rw [← eQ, mul_div_cancel_right₀ _ hQh]
  rw [this]
  exact M.div_mem (hA g (hs ▸ hg) hgR) (hA h (hs ▸ hh) hhR)

theorem exists_algHom_localHenselization_extending [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k]
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (C : MonomialChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω}
    (hGa : IsGaussTuple (normValuation Ω) L.val a 1) (Q : C.R →ₐ[k] Ω) (hQ : ∀ f : C.R, ‖Q f - f‖ < 1)
    (M : IntermediateField k Ω) (hQM : ∀ f, Q f ∈ M) {b : Fin N → Ω} (hb : IsGaussTuple (normValuation Ω) M.val b 1) :
    ∃ (S : Subalgebra k Ω) (hRS : C.R ≤ S),
      (S : Set Ω) = localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) ∧ (∀ l, a l ∈ S) ∧
      ∃ π : S →ₐ[k] Ω, (∀ f, ‖π f‖ ≤ 1) ∧ (∀ f : C.R, π (Subalgebra.inclusion hRS f) = Q f) ∧
        ∀ l (f : S), (f : Ω) = a l → π f = b l := by
  obtain ⟨C', hC', -⟩ := existsProductChart hw L C N a hGa
  obtain ⟨⟨S, hS', hCS, -, -⟩, -⟩ := chartHenselizationClosed_of_chartsIntegrallyClosed hw (Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw) (adjoinTuple L a) C'
  have hSe : (S : Set Ω) = localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) := by
    rw [hS', hC']; exact StableToricRefinement.localHenselization_centerSubalgebra _ _
  have hRC : C.R ≤ C'.R := by rw [hC']; exact MonomialElements.localRing_le_productChartRing C a
  have hRS : C.R ≤ S := hRC.trans hCS
  have haC : ∀ l, a l ∈ C'.R := fun l => by
    rw [hC']
    exact MonomialElements.le_centerSubalgebra _ ((show Algebra.adjoin k (Set.range a) ≤ C.R ⊔ Algebra.adjoin k (Set.range a) from
      le_sup_right) (Algebra.subset_adjoin ⟨l, rfl⟩))
  obtain ⟨π1, h1, h2, h3⟩ := exists_algHom_productChartRing_extending C hGa Q hQ M hQM hb
  let π1' : C'.R →ₐ[k] Ω := π1.comp (Subalgebra.inclusion hC'.le)
  have hpt : IsCentredPoint C'.R ![] π1' := ⟨fun f => h3 _, fun i => Fin.elim0 i⟩
  obtain ⟨π2, ⟨hπ2, hπ2c⟩, -⟩ := (pointsExtendToHenselization hw (adjoinTuple L a) C' S hCS hS').1 π1' hpt
  refine ⟨S, hRS, hSe, fun l => hCS (haC l), π2, fun f => (hπ2.1 f).1, fun f => ?_, fun l f hf => ?_⟩
  · have e1 : Subalgebra.inclusion hRS f =
        Subalgebra.inclusion hCS (Subalgebra.inclusion hRC f) := rfl
    rw [e1, ← AlgHom.comp_apply, hπ2c]
    show π1 (Subalgebra.inclusion hC'.le (Subalgebra.inclusion hRC f)) = Q f
    rw [← h1 f]; rfl
  · have e1 : f = Subalgebra.inclusion hCS ⟨a l, haC l⟩ := Subtype.ext hf
    rw [e1, ← AlgHom.comp_apply, hπ2c]
    exact h2 l _ rfl

end Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension
