import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.SameElements
import Desingularization.SemistableReduction.StableCharts.WordRelations
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseAtlas
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem mem_of_mem_localRing (C : MonomialChart (normValuation Ω) K) : ∀ f ∈ C.R, f ∈ K := by
  obtain ⟨B, ⟨-, -, hB⟩, hR⟩ := C.aff
  intro f hf
  have hf' : f ∈ (C.R : Set Ω) := hf
  rw [hR] at hf'
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  have hBK : ∀ b ∈ B, b ∈ K := fun b hb => (hB b).2 ⟨b, hb, 1, one_mem _, by simp⟩
  exact div_mem (hBK g hg) (hBK h hh)

theorem mem_adjoinTuple_of_mem_productChartRing (C : MonomialChart (normValuation Ω) K) : ∀ x ∈ productChartRing C a, x ∈ adjoinTuple K a := by
  have h1 : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ (adjoinTuple K a).toSubalgebra := by
    refine sup_le (fun f hf => ?_) ?_
    · exact (le_sup_left : K ≤ adjoinTuple K a) (mem_of_mem_localRing C f hf)
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact (le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)
  rintro x ⟨g, hg, h, hh, -, rfl⟩
  exact div_mem (h1 hg) (h1 hh)

theorem localRing_le_productChartRing (C : MonomialChart (normValuation Ω) K) : C.R ≤ productChartRing C a := fun f hf =>
  ⟨f, Algebra.mem_sup_left hf, 1, one_mem _, by simp, by simp⟩

structure ProductChartAtlas (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) where
  𝒜 : Atlas k (adjoinTuple K a) (adjoinValuation K a)
  eA : 𝒜.ι ≃ MonomialChart (normValuation Ω) K
  same : ∀ i, SameElements (𝒜.R i) (productChartRing (eA i) a)
  memX : ∀ i (x : adjoinTuple K a), x ∈ 𝒜.X i ↔ (x : Ω) ∈ Set.range (eA i).x
  le_iff : ∀ i j, 𝒜.le i j ↔ (eA i).IsDominatedBy (eA j)

theorem nonempty_productChartAtlas [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hV : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K)) (hE : HasLocalMonomialization (normValuation Ω) K)
    (hG : IsGaussTuple (normValuation Ω) K.val a 1) : Nonempty (ProductChartAtlas K a) := by
  obtain ⟨𝒜, eA, hR, hX, hle⟩ := Desingularization.SemistableReduction.Charts.TrivialOnBase.existsAtlasAdjoinGaussTuple k Ω (normValuation Ω) K N a hV hE hG
  exact ⟨⟨𝒜, eA, fun i => ⟨fun f => hR i f, fun x hx => mem_adjoinTuple_of_mem_productChartRing (eA i) x hx⟩, hX, hle⟩⟩

namespace ProductChartAtlas
variable (S : ProductChartAtlas K a)

theorem isDominatedBy_refl (S : ProductChartAtlas K a) (C : MonomialChart (normValuation Ω) K) : C.IsDominatedBy C := by
  have := (S.le_iff (S.eA.symm C) (S.eA.symm C)).1 (S.𝒜.le_refl _)
  simpa using this

theorem isDominatedBy_trans (S : ProductChartAtlas K a) {C₁ C₂ C₃ : MonomialChart (normValuation Ω) K} (h₁ : C₁.IsDominatedBy C₂) (h₂ : C₂.IsDominatedBy C₃) : C₁.IsDominatedBy C₃ := by
  have e : ∀ C, S.eA (S.eA.symm C) = C := S.eA.apply_symm_apply
  have h₁' := (S.le_iff (S.eA.symm C₁) (S.eA.symm C₂)).2 (by rw [e, e]; exact h₁)
  have h₂' := (S.le_iff (S.eA.symm C₂) (S.eA.symm C₃)).2 (by rw [e, e]; exact h₂)
  have := (S.le_iff _ _).1 (S.𝒜.le_trans _ _ _ h₁' h₂')
  rwa [e, e] at this

theorem sameElements_chartRing_productChartRing (C : MonomialChart (normValuation Ω) K) : SameElements (S.𝒜.R (S.eA.symm C)) (productChartRing C a) := by
  have h := S.same (S.eA.symm C)
  rw [S.eA.apply_symm_apply] at h
  exact h

theorem mem_monomialCoordinates_iff (C : MonomialChart (normValuation Ω) K) (x : adjoinTuple K a) : x ∈ S.𝒜.X (S.eA.symm C) ↔ (x : Ω) ∈ Set.range C.x := by
  rw [S.memX, S.eA.apply_symm_apply]

theorem atlas_isDominatedBy_of_isDominatedBy {i j : S.𝒜.ι} (h : (S.eA i).IsDominatedBy (S.eA j)) : S.𝒜.le i j := (S.le_iff i j).2 h

theorem mem_centredPoints_iff_isCentredPoint (i : S.𝒜.ι) (Q : productChartRing (S.eA i) a →ₐ[k] Ω) :
    pointRingHom (S.same i) Q ∈ S.𝒜.centredPoints Ω i ↔ IsCentredPoint (productChartRing (S.eA i) a) (S.eA i).x Q := by
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun f => ?_, fun l f hf => ?_⟩
    · have := h2 ((S.same i).ringEquiv.symm f)
      refine ⟨this.1, fun hf1 => this.2 ?_⟩
      change ‖(f : Ω)‖₊ < 1; exact_mod_cast hf1
    · have hx : ((S.same i).ringEquiv.symm f : adjoinTuple K a) ∈ S.𝒜.X i := (S.memX i _).2 ⟨l, hf.symm⟩
      have := h3 _ hx
      have e : (⟨_, (S.𝒜.X_mem i _ hx).1⟩ : S.𝒜.R i) = (S.same i).ringEquiv.symm f := rfl
      rw [e, pointRingHom_apply, RingEquiv.apply_symm_apply] at this
      have h5 : adjoinValuation K a ((S.same i).ringEquiv.symm f : adjoinTuple K a) = ‖(f : Ω)‖₊ := rfl
      rw [← hf]
      have h6 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (this.trans h5)
      simpa using h6
  · rintro ⟨h1, h2⟩
    refine ⟨fun c => ?_, fun f => ?_, fun x hx => ?_⟩
    · exact isScalarCompatible_pointRingHom (S.same i) Q c _ (by simp)
    · have := h1 ((S.same i).ringEquiv f)
      refine ⟨this.1, fun hf1 => this.2 ?_⟩
      have : ‖((f : adjoinTuple K a) : Ω)‖₊ < 1 := hf1
      exact_mod_cast this
    · obtain ⟨l, hl⟩ := (S.memX i x).1 hx
      have := h2 l ((S.same i).ringEquiv ⟨x, (S.𝒜.X_mem i x hx).1⟩) (by simp [hl])
      rw [pointRingHom_apply]
      change ‖Q _‖₊ = ‖(x : Ω)‖₊
      rw [← hl]; exact NNReal.eq (by simpa using this)

end ProductChartAtlas
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
