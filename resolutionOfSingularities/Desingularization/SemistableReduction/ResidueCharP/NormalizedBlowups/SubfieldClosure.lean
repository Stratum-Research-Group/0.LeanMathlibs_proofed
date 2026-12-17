import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ComponentModelDefs
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.BaseChangeMap
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
open Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.SemistableCharts.ChartSections Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_eq_sum_mul_of_subfield_closure_eq_top {K : Type u} [Field K] [Algebra g.Eb K] (F : Subfield K) (hF₀ : ∀ x ∈ g.F₀, algebraMap g.Eb K x ∈ F)
    (htop : Subfield.closure ((F : Set K) ∪ Set.range (algebraMap g.Eb K)) = ⊤) (x : K) :
    ∃ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → F), x = ∑ i, algebraMap g.Eb K (c i) * F.subtype (f i) := by
  let φ : g.F₀ →+* F := ((algebraMap g.Eb K).comp (algebraMap g.F₀ g.Eb)).codRestrict F (fun x => hF₀ x x.2)
  have hint : Set.range (algebraMap g.Eb K) ⊆ (integralClosure F K : Set K) := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨P, hPm, hP⟩ := (g.algc c).isIntegral
    refine ⟨P.map φ, hPm.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap F K).comp φ = (algebraMap g.Eb K).comp (algebraMap g.F₀ g.Eb) := RingHom.ext fun _ => rfl
    rw [hcomp, ← Polynomial.hom_eval₂, hP, map_zero]
  set T : Subalgebra F K := Algebra.adjoin F (Set.range (algebraMap g.Eb K)) with hT
  have hTint : ∀ y ∈ T, IsIntegral F y := fun y hy => (Algebra.adjoin_le hint) hy
  let T' : Subfield K :=
    { T.toSubring with
      inv_mem' := fun y hy => T.inv_mem_of_algebraic (x := ⟨y, hy⟩) (hTint y hy).isAlgebraic }
  have hle : (⊤ : Subfield K) ≤ T' := by
    rw [← htop]
    refine Subfield.closure_le.mpr ?_
    rintro y (hy | hy)
    · exact T.algebraMap_mem (⟨y, hy⟩ : F)
    · exact Algebra.subset_adjoin hy
  have hx : x ∈ T := hle (Subfield.mem_top x)
  have h1 : x ∈ Subalgebra.toSubmodule T := hx
  rw [hT, Algebra.adjoin_eq_span] at h1
  have hcl : ∀ y ∈ Submonoid.closure (Set.range (algebraMap g.Eb K)), y ∈ Set.range (algebraMap g.Eb K) := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem y hy => exact hy
    | one => exact ⟨1, map_one _⟩
    | mul a b _ _ ha hb =>
      obtain ⟨c, rfl⟩ := ha
      obtain ⟨d, rfl⟩ := hb
      exact ⟨c * d, map_mul _ _ _⟩
  obtain ⟨n, f, gg, hsum⟩ := Submodule.mem_span_set'.mp h1
  choose c hc using fun i => hcl _ (gg i).2
  refine ⟨n, c, f, ?_⟩
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc, Algebra.smul_def, mul_comm]
  rfl

theorem mem_of_inclusion_eq_sum_mul (L : FunctionFieldFormOverFracField g K) (F : Subfield L.FormField)
    (hE : ∀ y : L.FormField, (∃ x ∈ L.E, L.incl y = algebraMap g.Eb K x) → y ∈ F) :
    ∀ (n : ℕ) (x : L.FormField) (c : Fin n → g.Eb) (f : Fin n → L.FormField), (∀ i, f i ∈ F) →
      L.incl x = ∑ i, algebraMap g.Eb K (c i) * L.incl (f i) → x ∈ F := by
  intro n
  induction n with
  | zero =>
    intro x c f _ hx
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hx
    rw [(map_eq_zero L.incl).1 hx]; exact F.zero_mem
  | succ n ih =>
    intro x c f hf hx
    obtain ⟨e, heE, ⟨i₁, hi₁⟩, hrel⟩ := L.ld (n + 2) (Fin.cons x f) (Fin.cons (-1) c) (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hx]; simp) ⟨0, by simp⟩
    rw [Fin.sum_univ_succ] at hrel
    simp only [Fin.cons_zero, Fin.cons_succ] at hrel
    choose y hy using fun i => L.exists_inclusion_eq_algebraMap_of_mem_subfield (e i) (heE i)
    have hyF : ∀ i, y i ∈ F := fun i => hE _ ⟨e i, heE i, hy i⟩
    by_cases h0 : e 0 = 0
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 1), e i₀.succ ≠ 0 := by
        refine Fin.cases (fun h => absurd h0 h) (fun i h => ⟨i, h⟩) i₁ hi₁
      rw [h0, map_zero, zero_mul, zero_add, Fin.sum_univ_succAbove _ i₀] at hrel
      have ha : algebraMap g.Eb K (e i₀.succ) ≠ 0 := (map_ne_zero _).2 hi₀
      have hfi : L.incl (f i₀) = - ∑ l, algebraMap g.Eb K (e (i₀.succAbove l).succ / e i₀.succ) * L.incl (f (i₀.succAbove l)) := by
        have h1 : algebraMap g.Eb K (e i₀.succ) * L.incl (f i₀) =
            - ∑ l, algebraMap g.Eb K (e (i₀.succAbove l).succ) * L.incl (f (i₀.succAbove l)) := eq_neg_of_add_eq_zero_left hrel
        rw [← mul_right_inj' ha, h1, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_div₀]; field_simp
      refine ih x (fun l => c (i₀.succAbove l) - c i₀ * (e (i₀.succAbove l).succ / e i₀.succ)) (fun l => f (i₀.succAbove l))
        (fun l => hf _) ?_
      rw [hx, Fin.sum_univ_succAbove _ i₀, hfi, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_sub, map_mul]; ring
    · have hy0 : y 0 ≠ 0 := fun h => h0 (by
        have := hy 0; rw [h, map_zero] at this; exact ((map_eq_zero _).1 this.symm))
      have hz : y 0 * x + ∑ i : Fin (n + 1), y i.succ * f i = 0 := by
        apply L.incl.injective
        rw [map_zero, map_add, map_mul, map_sum, hy 0, ← hrel]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hy]
      have hx' : x = - (∑ i : Fin (n + 1), y i.succ * f i) / y 0 := by
        rw [eq_div_iff hy0, mul_comm]; exact eq_neg_of_add_eq_zero_left hz
      rw [hx']
      exact F.div_mem (F.neg_mem (F.sum_mem fun i _ => F.mul_mem (hyF _) (hf i))) (hyF 0)

theorem subfield_eq_top_of_closure_eq_top (L : FunctionFieldFormOverFracField g K) (F : Subfield L.FormField)
    (hE : ∀ y : L.FormField, (∃ x ∈ L.E, L.incl y = algebraMap g.Eb K x) → y ∈ F)
    (htop : Subfield.closure ((F.map L.incl : Set K) ∪ Set.range (algebraMap g.Eb K)) = ⊤) : F = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hE₀ : ∀ z ∈ g.F₀, algebraMap g.Eb K z ∈ F.map L.incl := fun z hz => by
    obtain ⟨y, hy⟩ := L.exists_inclusion_eq_algebraMap_of_mem_subfield z (L.le hz)
    exact ⟨y, hE y ⟨z, L.le hz, hy⟩, hy⟩
  obtain ⟨n, c, f, hx⟩ := exists_eq_sum_mul_of_subfield_closure_eq_top (F.map L.incl) hE₀ htop (L.incl x)
  choose f' hf'F hf' using fun i => (f i).2
  exact mem_of_inclusion_eq_sum_mul L F hE n x c f' hf'F (by
    rw [hx]; exact Finset.sum_congr rfl fun i _ => by rw [hf' i]; rfl)

end Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
