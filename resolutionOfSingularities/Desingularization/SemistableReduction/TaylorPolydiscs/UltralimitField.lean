import Desingularization.SemistableReduction.TaylorPolydiscs.GraphPointWitnessDefs
import Desingularization.CompleteValuedFields.AmalgamationDefs
import Desingularization.CompleteValuedFields.EvalTsum
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates

structure Ultralimit {ι : Type u} (H : ι → Type u) [∀ a, NormedField (H a)] (U : Ultrafilter ι) where
  S : Type u
  [instNormedFieldLimitField : NormedField S]
  [um : IsUltrametricDist S]
  [cs : CompleteSpace S]
  [ac : IsAlgClosed S]
  R : Subring (∀ a, H a)
  mem : ∀ x, x ∈ R ↔ ∃ C : ℝ, ∀ a, ‖x a‖ ≤ C
  φ : R →+* S
  lim : ∀ x : R, Tendsto (fun a => ‖(x : ∀ a, H a) a‖) (U : Filter ι) (𝓝 ‖φ x‖)
attribute [instance] Ultralimit.instNormedFieldLimitField Ultralimit.um Ultralimit.cs Ultralimit.ac

theorem nonempty_ultralimit (hU : ExistsUltralimit.{u}) (hA : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) {ι : Type u} (H : ι → Type u)
    [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)] (U : Ultrafilter ι) : Nonempty (Ultralimit H U) := by
  obtain ⟨K, _, _, R, pr, -, hmem, hlim⟩ := hU ι H U
  obtain ⟨S, _, _, _, _, f, hf⟩ := hA K
  refine ⟨{ S := S, R := R, mem := hmem, φ := f.comp pr, lim := fun x => ?_ }⟩
  simpa [RingHom.comp_apply, hf] using hlim x

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] {U : Ultrafilter ι} (D : Ultralimit H U)

def Ultralimit.mkBounded (x : ∀ a, H a) (hx : ∃ C : ℝ, ∀ a, ‖x a‖ ≤ C) : D.R := ⟨x, (D.mem x).2 hx⟩

@[simp] lemma Ultralimit.coe_mkBounded (x : ∀ a, H a) (hx : ∃ C : ℝ, ∀ a, ‖x a‖ ≤ C) :
    ((D.mkBounded x hx : D.R) : ∀ a, H a) = x := rfl

lemma Ultralimit.norm_toLimit_eq_of_tendsto {x : D.R} {c : ℝ} (h : Tendsto (fun a => ‖(x : ∀ a, H a) a‖) (U : Filter ι) (𝓝 c)) :
    ‖D.φ x‖ = c := tendsto_nhds_unique (D.lim x) h

lemma Ultralimit.norm_toLimit_le_of_eventually {x : D.R} {c : ℝ} (h : ∀ᶠ a in (U : Filter ι), ‖(x : ∀ a, H a) a‖ ≤ c) :
    ‖D.φ x‖ ≤ c := le_of_tendsto (D.lim x) h

lemma Ultralimit.le_norm_toLimit_of_eventually {x : D.R} {c : ℝ} (h : ∀ᶠ a in (U : Filter ι), c ≤ ‖(x : ∀ a, H a) a‖) :
    c ≤ ‖D.φ x‖ := ge_of_tendsto (D.lim x) h

lemma Ultralimit.eventually_norm_lt_of_norm_toLimit_lt {x : D.R} {c : ℝ} (h : ‖D.φ x‖ < c) : ∀ᶠ a in (U : Filter ι), ‖(x : ∀ a, H a) a‖ < c :=
  (D.lim x).eventually (gt_mem_nhds h)

lemma Ultralimit.eventually_lt_norm_of_lt_norm_toLimit {x : D.R} {c : ℝ} (h : c < ‖D.φ x‖) : ∀ᶠ a in (U : Filter ι), c < ‖(x : ∀ a, H a) a‖ :=
  (D.lim x).eventually (lt_mem_nhds h)

lemma Ultralimit.toLimit_eq_of_eventuallyEq {x y : D.R} (h : ∀ᶠ a in (U : Filter ι), (x : ∀ a, H a) a = (y : ∀ a, H a) a) :
    D.φ x = D.φ y := by
  have : ‖D.φ (x - y)‖ ≤ 0 := D.norm_toLimit_le_of_eventually (h.mono fun a ha => by simp [ha])
  rw [map_sub] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma Ultralimit.norm_toLimit_of_norm_const {x : D.R} {c : ℝ} (h : ∀ a, ‖(x : ∀ a, H a) a‖ = c) : ‖D.φ x‖ = c :=
  D.norm_toLimit_eq_of_tendsto (by simp only [h]; exact tendsto_const_nhds)

lemma norm_le_of_hasSum {κ : Type*} {E : Type u} [NormedField E] [IsUltrametricDist E] {t : κ → E} {s : E}
    {C : ℝ} (hC : 0 ≤ C) (hs : HasSum t s) (h : ∀ i, ‖t i‖ ≤ C) : ‖s‖ ≤ C := by
  have hcl : IsClosed {x : E | ‖x‖ ≤ C} := isClosed_le continuous_norm continuous_const
  exact hcl.mem_of_tendsto hs (Eventually.of_forall fun n =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i)

lemma norm_sub_finset_sum_le_of_hasSum {κ : Type*} {E : Type u} [NormedField E] [IsUltrametricDist E] {t : κ → E} {s : E}
    {C : ℝ} (hC : 0 ≤ C) (hs : HasSum t s) (n : Finset κ) (h : ∀ i ∉ n, ‖t i‖ ≤ C) :
    ‖s - ∑ i ∈ n, t i‖ ≤ C := by
  classical
  have h1 : HasSum (fun i => if i ∈ n then t i else 0) (∑ i ∈ n, t i) := by
    have : HasSum (fun i => if i ∈ n then t i else 0) (∑ i ∈ n, if i ∈ n then t i else 0) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => by simp [hi])
    rwa [Finset.sum_congr rfl (fun i hi => if_pos hi)] at this
  refine norm_le_of_hasSum hC (hs.sub h1) fun i => ?_
  by_cases hi : i ∈ n
  · simp [hi, hC]
  · simpa [hi] using h i hi

variable [∀ a, IsUltrametricDist (H a)]

theorem Ultralimit.hasSum_toLimit {κ : Type*} (t : κ → D.R) (s : D.R)
    (hs : ∀ a, HasSum (fun i => (t i : ∀ a, H a) a) ((s : ∀ a, H a) a))
    (hsm : ∀ ε : ℝ, 0 < ε → ∃ F : Finset κ, ∀ i ∉ F, ∀ a, ‖(t i : ∀ a, H a) a‖ ≤ ε) :
    HasSum (fun i => D.φ (t i)) (D.φ s) := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := hsm (ε / 2) (half_pos hε)
  refine ⟨F, fun n hn => ?_⟩
  rw [dist_eq_norm, ← map_sum, ← map_sub, ← norm_neg, ← map_neg, neg_sub]
  refine lt_of_le_of_lt (D.norm_toLimit_le_of_eventually (Eventually.of_forall fun a => ?_)) (half_lt_self hε)
  have hc : ((s - ∑ i ∈ n, t i : D.R) : ∀ a, H a) a = (s : ∀ a, H a) a - ∑ i ∈ n, (t i : ∀ a, H a) a := by
    simp [Finset.sum_apply]
  rw [hc]
  exact norm_sub_finset_sum_le_of_hasSum (half_pos hε).le (hs a) n fun i hi => hF i (fun h => hi (hn h)) a

end Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates
