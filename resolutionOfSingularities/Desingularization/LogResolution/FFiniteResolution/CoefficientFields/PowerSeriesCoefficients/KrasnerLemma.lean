import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HassePartialSums
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.AbhyankarInequality.IsometricConjugatesComplete
import Desingularization.LogResolution.AbhyankarInequality.KrasnerLemma
import Desingularization.LogResolution.AbhyankarInequality.IsometricConjugatesIntegral
open scoped NNReal IntermediateField
open Polynomial Finset

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ExistsRecentreStep : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    0 < σ.potential → ¬ StableDiscsNear w (closureSubfield w (σ.l : Set Ω)) σ.U (infDist w σ.U σ.l) → RecentreStepData p w σ rc →
    ∃ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ, IsRecentreStepFull p w σ σ' rc ∧
      ∀ k, ValuationHasSum w (fun j => (j.choose k : Ω) * σ.Ψ j * rc.c ^ (j - k)) (σ'.Ψ k)

def RecentreStepDecreasesPotential : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    0 < σ.potential → RecentreStepData p w σ rc → IsRecentreStepFull p w σ σ' rc →
    (∀ k, ValuationHasSum w (fun j => (j.choose k : Ω) * σ.Ψ j * rc.c ^ (j - k)) (σ'.Ψ k)) →
    σ'.potential ≤ σ.potential ∧ (σ'.potential < σ.potential ∨ σ'.degree < σ.degree)

def TaylorShiftZeroOrder : Prop :=
  ∀ (Ω : Type u) [Field Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (Ψ Ψ' : ℕ → Ω) (c z : Ω), (∀ j, w (Ψ j) ≤ 1) → w c < 1 → w z < 1 →
      (∀ k, ValuationHasSum w (fun j => (j.choose k : Ω) * Ψ j * c ^ (j - k)) (Ψ' k)) →
      ∀ m, IsZeroOfOrderAtLeast w Ψ' z m → IsZeroOfOrderAtLeast w Ψ (z + c) m

def ZerosAreAlgebraic : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (Ψ : ℕ → Ω) (z : Ω), (∀ j, Ψ j ∈ closureSubfield w (l : Set Ω)) →
      (∀ j, w (Ψ j) ≤ 1) → (∃ j, Ψ j ≠ 0) → w z < 1 → IsZeroOfOrderAtLeast w Ψ z 1 → IsIntegral (closureSubfield w (l : Set Ω)) z

def KrasnerDegreeDrop : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (E' : Subfield Ω), closureSubfield w (l : Set Ω) ≤ E' →
    ∀ c z : Ω, c ∈ E' → c ∉ closureSubfield w (l : Set Ω) → IsIntegral (closureSubfield w (l : Set Ω)) c →
      (derivative ((minpoly (closureSubfield w (l : Set Ω)) c).map (closureSubfield w (l : Set Ω)).subtype)).eval c ≠ 0 →
      IsIntegral (closureSubfield w (l : Set Ω)) z →
      (∀ c'', aeval c'' (minpoly (closureSubfield w (l : Set Ω)) c) = 0 → c'' ≠ c → w (z - c) < w (c - c'')) →
      (minpoly E' (z - c)).natDegree < (minpoly (closureSubfield w (l : Set Ω)) z).natDegree

def KrasnerLemma : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (c z : Ω), IsIntegral (closureSubfield w (l : Set Ω)) c →
      (derivative ((minpoly (closureSubfield w (l : Set Ω)) c).map (closureSubfield w (l : Set Ω)).subtype)).eval c ≠ 0 →
      IsIntegral (closureSubfield w (l : Set Ω)) z →
      (∀ c'', aeval c'' (minpoly (closureSubfield w (l : Set Ω)) c) = 0 → c'' ≠ c → w (z - c) < w (c - c'')) →
      c ∈ IntermediateField.adjoin (closureSubfield w (l : Set Ω)) ({z} : Set Ω)

variable {p}

theorem unstableDiscsSuccessor_of_recentreStepDecreasesPotential (hB : ExistsRecentreStep.{u} p) (hC : RecentreStepDecreasesPotential.{u} p) : UnstableDiscsSuccessor.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ rc hpos hns hrc
  obtain ⟨σ', hR, hT⟩ := hB Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ rc hpos hns hrc
  exact ⟨σ', hR, hC Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σ' rc hpos hrc hR hT⟩

namespace TaylorShiftSummability

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem coordinateChart_valuation_le_one [CharP Ω p] {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) :
    ∀ x : C.ambientSubring, w (x : Ω) ≤ 1 := by
  rintro ⟨x, hx⟩
  obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 hx
  obtain ⟨_, _, _, h1, _⟩ := C.regm
  exact h1 ⟨s, hs⟩

theorem valuation_le_one_of_mem_adicCompletion [CharP Ω p] {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) {f : Ω}
    (hf : f ∈ adicCompletion w C.ambientSubring) : w f ≤ 1 :=
  Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w C.ambientSubring (coordinateChart_valuation_le_one C) hf

theorem mem_closureSubfield_of_mem_adicCompletion [CharP Ω p] {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) {f : Ω}
    (hf : f ∈ adicCompletion w C.ambientSubring) : f ∈ closureSubfield w (l : Set Ω) := by
  apply Subfield.subset_closure
  intro ε hε
  obtain ⟨r, -, hrl⟩ := hf
  obtain ⟨N, hN⟩ := hrl ε hε
  refine ⟨r N, ?_, hN N le_rfl⟩
  obtain ⟨s, -, hse⟩ := Subalgebra.mem_map.1 (r N).2
  rw [← hse]; exact s.2

theorem closureSubfield_mono {S T : Set Ω} (h : S ⊆ T) : closureSubfield w S ≤ closureSubfield w T := by
  unfold closureSubfield
  apply Subfield.closure_mono
  intro f hf ε hε
  obtain ⟨g, hg, h'⟩ := hf ε hε
  exact ⟨g, h hg, h'⟩

theorem mem_closureSubfield_of_mem {S : Set Ω} {c : Ω} (h : c ∈ S) : c ∈ closureSubfield w S :=
  Subfield.subset_closure fun ε hε => ⟨c, h, by simpa using hε⟩

end TaylorShiftSummability

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace TaylorShiftSummability

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem inPotentialRegion_add_of_inPotentialRegion_sub {L L' : Set Ω} {U c z : Ω} (hz : InPotentialRegion w L' (U - c) z) (hc : w c < 1)
    (h0 : (0 : Ω) ∈ L') (hL : ∀ g ∈ L, g - c ∈ L') :
    InPotentialRegion w L U (z + c) ∧ w (U - (z + c)) < w (U - c) ∧ w z < 1 := by
  have e : U - (z + c) = (U - c) - z := by ring
  refine ⟨⟨lt_of_le_of_lt (w.map_add _ _) (max_lt hz.1 hc), fun g hg => ?_⟩, ?_, hz.1⟩
  · have := hz.2 (g - c) (hL g hg)
    rw [e]
    have e2 : U - c - (g - c) = U - g := by ring
    rwa [e2] at this
  · have := hz.2 0 h0
    rw [e]; simpa using this

theorem isZeroOfOrderAtLeast_one_of_le {Ψ : ℕ → Ω} {z : Ω} {m : ℕ} (h : IsZeroOfOrderAtLeast w Ψ z m) (hm : 1 ≤ m) : IsZeroOfOrderAtLeast w Ψ z 1 :=
  fun i hi => h i (lt_of_lt_of_le hi hm)

theorem exists_ne_zero_of_valuationHasSum_ne_zero {Ψ : ℕ → Ω} {U ψ : Ω} (hψ : ψ ≠ 0) (h : ValuationHasSum w (fun j => Ψ j * U ^ j) ψ) :
    ∃ j, Ψ j ≠ 0 := by
  by_contra hall
  push Not at hall
  have hpos : 0 < w ψ := pos_iff_ne_zero.2 ((map_ne_zero w).2 hψ)
  obtain ⟨N, hN⟩ := h (w ψ) hpos
  have := hN N le_rfl
  simp [hall] at this

end TaylorShiftSummability

variable {p : ℕ} [Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TaylorShiftSummability in
theorem recentreStepDecreasesPotential_of_krasnerDegreeDrop (hT : TaylorShiftZeroOrder.{u}) (hZ : ZerosAreAlgebraic.{u}) (hK : KrasnerDegreeDrop.{u} p) : RecentreStepDecreasesPotential.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σ' rc hpos hrc hR hΨ'
  classical
  obtain ⟨-, -, hκ, -, ⟨lam, hlam, hf⟩, -, hd, hroots, hlt, hl', hU', -⟩ := hR
  set c := rc.c with hcdef
  set E := closureSubfield w (σ.l : Set Ω) with hEdef
  set E' := closureSubfield w (σ'.l : Set Ω) with hE'def
  have hcl' : c ∈ (σ'.l : Set Ω) := by
    rw [hl']; exact IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hll' : (σ.l : Set Ω) ⊆ σ'.l := by
    rw [hl']; exact fun g hg => IntermediateField.subset_adjoin _ _ (Or.inl hg)
  have hdist : infDist w σ.U σ.l ≤ w σ.U := by
    have := ciInf_le (OrderBot.bddBelow (Set.range fun c : (σ.l : Set Ω) => w (σ.U - c))) ⟨0, σ.l.zero_mem⟩
    simpa [infDist] using this
  have hwc : w c < 1 := by
    have e : c = σ.U - (σ.U - c) := by ring
    rw [e]
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt σ.hU (lt_of_lt_of_le hlt hdist |>.trans σ.hU))
  have hL : ∀ g ∈ (σ.l : Set Ω), g - c ∈ (σ'.l : Set Ω) := fun g hg => sub_mem (hll' hg) hcl'
  have hreg : ∀ z, InPotentialRegion w (σ'.l : Set Ω) σ'.U z →
      InPotentialRegion w (σ.l : Set Ω) σ.U (z + c) ∧ w (σ.U - (z + c)) < w (σ.U - c) ∧ w z < 1 := by
    intro z hz; rw [hU'] at hz; exact inPotentialRegion_add_of_inPotentialRegion_sub hz hwc σ'.l.zero_mem hL
  have hΨ1 : ∀ j, w (σ.Ψ j) ≤ 1 := fun j => valuation_le_one_of_mem_adicCompletion σ.ch (σ.hΨ j)
  have hzo : ∀ z m, InPotentialRegion w (σ'.l : Set Ω) σ'.U z → IsZeroOfOrderAtLeast w σ'.Ψ z m → IsZeroOfOrderAtLeast w σ.Ψ (z + c) m :=
    fun z m hz h => hT Ω w hc σ.Ψ σ'.Ψ c z hΨ1 hwc (hreg z hz).2.2 hΨ' m h
  have hinj : Set.InjOn (fun z : Ω => z + c) (↑(∅ : Finset Ω)) := by simp
  refine ⟨?_, Or.inr ?_⟩
  · unfold UniformizationState.potential potential
    refine iSup_le fun Z => iSup_le fun m => iSup_le fun hZ => ?_
    refine le_trans ?_ (le_iSup_of_le (Z.image (· + c)) (le_iSup_of_le (fun z => m (z - c))
      (le_iSup_of_le ?_ le_rfl)))
    · rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
      simp
    · intro z hz
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
      simp only [add_sub_cancel_right]
      exact ⟨(hreg z' (hZ z' hz').1).1, hzo z' _ (hZ z' hz').1 (hZ z' hz').2⟩
  · have hfin := (potentialAndDegree_finite p Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE σ.toUniformizationState).2
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hfin.ne
    have hne := exists_ne_zero_of_valuationHasSum_ne_zero hψ σ.hψ
    have hΨE : ∀ j, σ.Ψ j ∈ E := fun j => mem_closureSubfield_of_mem_adicCompletion σ.ch (σ.hΨ j)
    have halg : ∀ z, InPotentialRegion w (σ.l : Set Ω) σ.U z → IsZeroOfOrderAtLeast w σ.Ψ z 1 → IsIntegral E z :=
      fun z hz h0 => hZ Ω w hc σ.κ σ.l σ.Ψ z hΨE hΨ1 hne hz.1 h0
    have hN1 : 1 ≤ N := by
      unfold UniformizationState.potential potential at hpos
      obtain ⟨Z, hZ1⟩ := lt_iSup_iff.1 hpos
      obtain ⟨m, hm1⟩ := lt_iSup_iff.1 hZ1
      obtain ⟨hZm, hs⟩ := lt_iSup_iff.1 hm1
      have hs' : (∑ z ∈ Z, m z) ≠ 0 := by
        intro h0; rw [h0] at hs; simp at hs
      obtain ⟨z, hz, hmz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs'
      have hz1 := isZeroOfOrderAtLeast_one_of_le (hZm z hz).2 (Nat.one_le_iff_ne_zero.2 hmz)
      have hint := halg z (hZm z hz).1 hz1
      have hdeg := minpoly.natDegree_pos hint
      have h2 : ((∑ z' ∈ ({z} : Finset Ω), (minpoly E z').natDegree : ℕ) : ℕ∞) ≤ σ.degree := by
        unfold UniformizationState.degree zeroDegreeSum
        refine le_iSup_of_le {z} (le_iSup_of_le ?_ le_rfl)
        intro z' hz'
        rw [Finset.mem_singleton.1 hz']
        exact ⟨(hZm z hz).1, hz1⟩
      rw [← hN] at h2
      simp only [Finset.sum_singleton, Nat.cast_le] at h2
      omega
    have hcE : c ∉ E := by
      intro hmem
      have h1 : infDist w σ.U (E : Set Ω) ≤ w (σ.U - c) := by
        unfold infDist; exact ciInf_le (OrderBot.bddBelow _) (⟨c, hmem⟩ : (E : Set Ω))
      have h2 := StrassmannPreparation.infDist_closureSubfield w σ.l σ.U
      rw [← hEdef] at h2
      rw [h2] at h1
      exact absurd hlt (not_lt.2 h1)
    have hcint : IsIntegral E c := by
      by_contra hni
      apply hd
      rw [hf, minpoly.eq_zero hni]; simp
    have hsep : (derivative ((minpoly E c).map E.subtype)).eval c ≠ 0 := by
      intro h0; apply hd; rw [hf, derivative_C_mul, eval_mul, eval_C, h0, mul_zero]
    have hle : σ'.degree ≤ ((N - 1 : ℕ) : ℕ∞) := by
      unfold UniformizationState.degree zeroDegreeSum
      refine iSup_le fun Z => iSup_le fun hZ' => ?_
      rcases Z.eq_empty_or_nonempty with h0 | hne'
      · subst h0; simp
      · have hlt2 : ∑ z ∈ Z, (minpoly E' z).natDegree < ∑ z ∈ Z, (minpoly E (z + c)).natDegree := by
          apply Finset.sum_lt_sum_of_nonempty hne'
          intro z hz
          have hz := hZ' z hz
          obtain ⟨hr, hclose, hw1⟩ := hreg z hz.1
          have hint := halg (z + c) hr (hzo z 1 hz.1 hz.2)
          have hconj : ∀ c'', aeval c'' (minpoly E c) = 0 → c'' ≠ c → w (z + c - c) < w (c - c'') := by
            intro c'' h0 hne''
            have hev : ((minpoly E c).map E.subtype).eval c'' = aeval c'' (minpoly E c) := by
              rw [eval_map, aeval_def]; rfl
            have hfe : rc.f.eval c'' = 0 := by rw [hf, eval_mul, hev, h0, mul_zero]
            have h2 := hroots c'' hfe hne''
            have e : z + c - c = (σ.U - c) - (σ.U - (z + c)) := by ring
            rw [e]
            exact lt_of_le_of_lt ((w.map_sub _ _).trans (max_le le_rfl hclose.le)) h2
          have := hK Ω w hc σ.κ σ.l E' (closureSubfield_mono hll') c (z + c) (mem_closureSubfield_of_mem hcl') hcE hcint hsep hint hconj
          simpa using this
        have hsum : ((∑ z ∈ Z.image (· + c), (minpoly E z).natDegree : ℕ) : ℕ∞) ≤ σ.degree := by
          unfold UniformizationState.degree zeroDegreeSum
          refine le_iSup_of_le (Z.image (· + c)) (le_iSup_of_le ?_ le_rfl)
          intro z hz
          obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
          exact ⟨(hreg z' (hZ' z' hz').1).1, hzo z' 1 (hZ' z' hz').1 (hZ' z' hz').2⟩
        rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h), ← hN, Nat.cast_le] at hsum
        exact_mod_cast (by omega : ∑ z ∈ Z, (minpoly E' z).natDegree ≤ N - 1)
    refine lt_of_le_of_lt hle ?_
    rw [← hN]
    exact_mod_cast (by omega : N - 1 < N)
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace TaylorShiftSummability

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem sum_choose_mul_pow_eq (Ψj c z : Ω) (i j : ℕ) :
    ∑ k ∈ range (j + 1), (k.choose i : Ω) * ((j.choose k : Ω) * Ψj * c ^ (j - k)) * z ^ (k - i)
      = (j.choose i : Ω) * Ψj * (z + c) ^ (j - i) := by
  rcases lt_or_ge j i with hji | hij
  · rw [Nat.choose_eq_zero_of_lt hji]; simp only [Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero; intro k hk
    rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega : k < i)]; simp
  · have e : j + 1 = i + (j - i + 1) := by omega
    rw [e, Finset.sum_range_add]
    have h0 : ∑ k ∈ range i, (k.choose i : Ω) * ((j.choose k : Ω) * Ψj * c ^ (j - k)) * z ^ (k - i) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hk)]; simp
    rw [h0, zero_add, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ j - i := by simp at hm; omega
    have hc := Nat.choose_mul (n := j) (k := i + m) (s := i) (by omega)
    have e1 : i + m - i = m := by omega
    have e2 : j - (i + m) = j - i - m := by omega
    rw [e1] at hc
    rw [e1, e2]
    have hc' : (j.choose (i + m) : Ω) * ((i + m).choose i : Ω) = (j.choose i : Ω) * ((j - i).choose m : Ω) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hc]
    linear_combination (Ψj * c ^ (j - i - m) * z ^ m) * hc'

theorem valuation_sub_sum_range_le_of_valuationHasSum {a : ℕ → Ω} {s : Ω} {B : ℝ≥0} (h : ValuationHasSum w a s) (M : ℕ) (hB : ∀ j, M ≤ j → w (a j) ≤ B) :
    w (s - ∑ j ∈ range M, a j) ≤ B := by
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := h _ (lt_of_le_of_lt zero_le hlt)
  have h1 := hN (max N M) (le_max_left _ _)
  have h2 : w (∑ j ∈ range (max N M), a j - ∑ j ∈ range M, a j) ≤ B := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_right N M)]
    simp only [add_sub_cancel_left]
    exact Valuation.map_sum_le w fun j hj => hB j (Finset.mem_Ico.1 hj).1
  have e : s - ∑ j ∈ range M, a j = (s - ∑ j ∈ range (max N M), a j) +
      (∑ j ∈ range (max N M), a j - ∑ j ∈ range M, a j) := by ring
  have := w.map_add_lt h1 (lt_of_le_of_lt h2 hlt)
  rw [← e] at this
  exact lt_irrefl _ this

theorem valuation_natCast_le_one (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

end TaylorShiftSummability

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TaylorShiftSummability in
theorem taylorShiftZeroOrder : TaylorShiftZeroOrder.{u} := by
  intro Ω _ w hcw Ψ Ψ' c z hΨ hc hz hT m hZ i hi
  classical
  set r := max (w c) (w z) with hr
  have hr1 : r < 1 := max_lt hc hz
  have hcr : w c ≤ r := le_max_left _ _
  have hzr : w z ≤ r := le_max_right _ _
  have hT0 := hZ i hi
  have hB : ∀ M, ∑ j ∈ range M, (j.choose i : Ω) * Ψ j * (z + c) ^ (j - i) =
      ∑ k ∈ range M, (k.choose i : Ω) * (∑ j ∈ range M, (j.choose k : Ω) * Ψ j * c ^ (j - k)) * z ^ (k - i) := by
    intro M
    have : ∀ j ∈ range M, (j.choose i : Ω) * Ψ j * (z + c) ^ (j - i) =
        ∑ k ∈ range M, (k.choose i : Ω) * ((j.choose k : Ω) * Ψ j * c ^ (j - k)) * z ^ (k - i) := by
      intro j hj
      rw [← sum_choose_mul_pow_eq]
      apply Finset.sum_subset (fun x hx => by simp at hx hj ⊢; omega)
      intro k _ hkj
      simp at hkj
      simp [Nat.choose_eq_zero_of_lt (by omega : j < k)]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hdiff : ∀ M, w (∑ k ∈ range M, (k.choose i : Ω) * Ψ' k * z ^ (k - i) -
      ∑ k ∈ range M, (k.choose i : Ω) * (∑ j ∈ range M, (j.choose k : Ω) * Ψ j * c ^ (j - k)) * z ^ (k - i))
      ≤ r ^ (M - i) := by
    intro M
    rw [← Finset.sum_sub_distrib]
    apply Valuation.map_sum_le
    intro k hk
    have hkM : k < M := Finset.mem_range.1 hk
    rcases lt_or_ge k i with hki | hik
    · simp [Nat.choose_eq_zero_of_lt hki]
    have e : (k.choose i : Ω) * Ψ' k * z ^ (k - i) -
        (k.choose i : Ω) * (∑ j ∈ range M, (j.choose k : Ω) * Ψ j * c ^ (j - k)) * z ^ (k - i) =
        (k.choose i : Ω) * (Ψ' k - ∑ j ∈ range M, (j.choose k : Ω) * Ψ j * c ^ (j - k)) * z ^ (k - i) := by ring
    rw [e, map_mul, map_mul, map_pow]
    have htail := valuation_sub_sum_range_le_of_valuationHasSum (hT k) M (B := r ^ (M - k)) (fun j hj => by
      rw [map_mul, map_mul, map_pow]
      calc w (j.choose k : Ω) * w (Ψ j) * w c ^ (j - k) ≤ 1 * 1 * r ^ (j - k) :=
            mul_le_mul' (mul_le_mul' (valuation_natCast_le_one _) (hΨ j)) (pow_le_pow_left₀ zero_le hcr _)
        _ ≤ r ^ (M - k) := by rw [one_mul, one_mul]; exact pow_le_pow_of_le_one zero_le hr1.le (by omega))
    calc w (k.choose i : Ω) * w (Ψ' k - ∑ j ∈ range M, (j.choose k : Ω) * Ψ j * c ^ (j - k)) * w z ^ (k - i)
        ≤ 1 * r ^ (M - k) * r ^ (k - i) :=
          mul_le_mul' (mul_le_mul' (valuation_natCast_le_one _) htail) (pow_le_pow_left₀ zero_le hzr _)
      _ = r ^ (M - i) := by rw [one_mul, ← pow_add]; congr 1; omega
  intro ε hε
  obtain ⟨N1, hN1⟩ := hT0 ε hε
  obtain ⟨N2, hN2⟩ := exists_pow_lt_of_lt_one hε hr1
  refine ⟨max N1 (N2 + i), fun M hM => ?_⟩
  rw [hB M]
  have h1 := hN1 M (le_of_max_le_left hM)
  have h2 := lt_of_le_of_lt (hdiff M)
    (lt_of_le_of_lt (pow_le_pow_of_le_one zero_le hr1.le (by have := le_of_max_le_right hM; omega)) hN2)
  have e : (0 : Ω) - ∑ k ∈ range M, (k.choose i : Ω) * (∑ j ∈ range M, (j.choose k : Ω) * Ψ j * c ^ (j - k)) *
      z ^ (k - i) = (0 - ∑ k ∈ range M, (k.choose i : Ω) * Ψ' k * z ^ (k - i)) +
      (∑ k ∈ range M, (k.choose i : Ω) * Ψ' k * z ^ (k - i) -
      ∑ k ∈ range M, (k.choose i : Ω) * (∑ j ∈ range M, (j.choose k : Ω) * Ψ j * c ^ (j - k)) * z ^ (k - i)) := by ring
  rw [e]
  exact w.map_add_lt h1 h2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace TaylorShiftSummability

variable {Ω : Type u} [Field Ω]

theorem natDegree_minpoly_sub_lt {E E' : Subfield Ω} (hEE : E ≤ E') {c z : Ω} (hcE' : c ∈ E') (hcE : c ∉ E)
    (hci : IsIntegral E c) (hzi : IsIntegral E z) (hcz : c ∈ IntermediateField.adjoin E ({z} : Set Ω)) :
    (minpoly E' (z - c)).natDegree < (minpoly E z).natDegree := by
  classical
  set L := IntermediateField.adjoin E ({z} : Set Ω) with hLdef
  set K := IntermediateField.adjoin E ({c} : Set Ω) with hKdef
  have hKL : K ≤ L := IntermediateField.adjoin_simple_le_iff.2 hcz
  haveI : FiniteDimensional E L := IntermediateField.adjoin.finiteDimensional hzi
  have hL : Module.finrank E L = (minpoly E z).natDegree := IntermediateField.adjoin.finrank hzi
  have hK : Module.finrank E K = (minpoly E c).natDegree := IntermediateField.adjoin.finrank hci
  have hK2 : 2 ≤ (minpoly E c).natDegree := by
    have h1 := minpoly.natDegree_pos hci
    by_contra h
    have h1' : (minpoly E c).natDegree = 1 := by omega
    obtain ⟨x, hx⟩ := minpoly.natDegree_eq_one_iff.1 h1'
    exact hcE (by rw [← hx]; exact x.2)
  letI : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  haveI : IsScalarTower E K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional K L := FiniteDimensional.right E K L
  haveI : Module.Free K L := Module.Free.of_divisionRing K L
  haveI : Module.Free E K := Module.Free.of_divisionRing E K
  have htower := Module.finrank_mul_finrank E K L
  have hzL : z ∈ L := IntermediateField.mem_adjoin_simple_self E z
  haveI : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hdegK : (minpoly K z).natDegree ≤ Module.finrank K L := by
    have := minpoly.natDegree_le (A := K) (⟨z, hzL⟩ : L)
    rwa [← minpoly.algebraMap_eq (algebraMap L Ω).injective] at this
  let E'I : IntermediateField E Ω := Subfield.toIntermediateField E' (fun x => hEE x.2)
  have hKE' : K ≤ E'I := IntermediateField.adjoin_simple_le_iff.2 hcE'
  let φ : K →+* E' :=
    { toFun := fun x => ⟨x, hKE' x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  letI : Algebra K E' := φ.toAlgebra
  haveI : IsScalarTower K E' Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hzK : IsIntegral K z := hzi.tower_top
  have hzE' : IsIntegral E' z := hzK.tower_top
  have hle1 : (minpoly E' z).natDegree ≤ (minpoly K z).natDegree := by
    have hdvd := minpoly.dvd_map_of_isScalarTower K E' z
    have := Polynomial.natDegree_le_of_dvd hdvd ((minpoly.monic hzK).map _).ne_zero
    rwa [natDegree_map] at this
  have hsub : (minpoly E' (z - c)).natDegree = (minpoly E' z).natDegree := by
    have := minpoly.sub_algebraMap (A := E') z (⟨c, hcE'⟩ : E')
    have e : z - algebraMap E' Ω ⟨c, hcE'⟩ = z - c := rfl
    rw [e] at this
    rw [this, natDegree_comp]
    simp
  have hpos : 0 < (minpoly E z).natDegree := minpoly.natDegree_pos hzi
  rw [hsub]
  rw [hK, hL] at htower
  have hb : 1 ≤ Module.finrank K L := by
    rcases Nat.eq_zero_or_pos (Module.finrank K L) with h | h
    · rw [h, mul_zero] at htower; omega
    · exact h
  calc (minpoly E' z).natDegree ≤ Module.finrank K L := hle1.trans hdegK
    _ < 2 * Module.finrank K L := by omega
    _ ≤ (minpoly E c).natDegree * Module.finrank K L := Nat.mul_le_mul_right _ hK2
    _ = (minpoly E z).natDegree := htower

end TaylorShiftSummability


variable {p : ℕ} [Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TaylorShiftSummability in
theorem krasnerDegreeDrop_of_krasnerLemma (hK : KrasnerLemma.{u} p) : KrasnerDegreeDrop.{u} p :=
  fun Ω _ _ _ w hw κ l E' hEE c z hcE' hcE hci hsep hzi hconj =>
    natDegree_minpoly_sub_lt hEE hcE' hcE hci hzi (hK Ω w hw κ l c z hci hsep hzi hconj)

theorem krasnerLemma : KrasnerLemma.{u} p := by
  intro Ω _ _ _ w hw κ l c z hci hsep hzi hconj
  classical
  set E := closureSubfield w (l : Set Ω) with hEdef
  have hlE : ∀ x ∈ l, x ∈ E := fun x hx => TaylorShiftSummability.mem_closureSubfield_of_mem (w := w) (S := (l : Set Ω)) hx
  let F : IntermediateField κ Ω := Subfield.toIntermediateField E (fun x => hlE _ (l.algebraMap_mem x))
  haveI : CharP κ p := (RingHom.charP_iff (algebraMap κ Ω) (algebraMap κ Ω).injective p).2 inferInstance
  have hFh : Desingularization.henselization w F = (F : Set Ω) := by
    ext a; constructor
    · rintro ⟨-, hlim⟩
      apply Subfield.subset_closure
      intro ε hε
      obtain ⟨b, hb, hab⟩ := hlim ε hε
      obtain ⟨g, hg, hbg⟩ := StrassmannPreparation.exists_mem_sub_lt_of_mem_closureSubfield w l hb ε hε
      refine ⟨g, hg, ?_⟩
      have e : a - g = (a - b) + (b - g) := by ring
      rw [e]; exact w.map_add_lt hab hbg
    · intro ha
      exact ⟨isSeparable_algebraMap (⟨a, ha⟩ : F), fun ε hε => ⟨a, ha, by simpa using hε⟩⟩
  have hiso := Desingularization.LogResolution.Henselization.IsometricConjugates.hasIsometricConjugates_of_henselization_eq w F p hFh
  have hzF : IsIntegral F z := hzi
  have hciF : IsIntegral F c := hci
  let L0 : IntermediateField F Ω := IntermediateField.adjoin F ({z} : Set Ω)
  let L : IntermediateField κ Ω := L0.restrictScalars κ
  have hFL : F ≤ L := fun x hx => (IntermediateField.mem_restrictScalars κ).2 (L0.algebraMap_mem ⟨x, hx⟩)
  have hLint : ∀ a ∈ L, IsIntegral F a := by
    intro a ha
    haveI : FiniteDimensional F L0 := IntermediateField.adjoin.finiteDimensional hzF
    have := IsIntegral.of_finite F (⟨a, (IntermediateField.mem_restrictScalars κ).1 ha⟩ : L0)
    exact this.map (IsScalarTower.toAlgHom F L0 Ω)
  have hisoL := Desingularization.LogResolution.Henselization.IsometricConjugates.hasIsometricConjugates_of_isIntegral hiso hFL hLint
  have hsepF : IsSeparable F c := by
    rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hciF)]
    intro h0
    apply hsep
    have h0' : derivative (minpoly E c) = 0 := h0
    rw [derivative_map, h0', Polynomial.map_zero, eval_zero]
  have hzL : z ∈ L := (IntermediateField.mem_restrictScalars κ).2 (IntermediateField.mem_adjoin_simple_self F z)
  have hcL := Desingularization.LogResolution.Henselization.HenselLemma.krasnerLemma (k := κ) (w := w) F L c z hFL hisoL hsepF hzL (by
    intro a' ha' hne
    rw [Valuation.map_sub_swap]
    exact hconj a' ha' hne)
  have h2 : c ∈ L0 := (IntermediateField.mem_restrictScalars κ).1 hcL
  exact h2

theorem unstableDiscsSuccessor_of_zerosAreAlgebraic (hB : ExistsRecentreStep.{u} p) (hZ : ZerosAreAlgebraic.{u}) : UnstableDiscsSuccessor.{u} p :=
  unstableDiscsSuccessor_of_recentreStepDecreasesPotential hB (recentreStepDecreasesPotential_of_krasnerDegreeDrop taylorShiftZeroOrder hZ (krasnerDegreeDrop_of_krasnerLemma krasnerLemma))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace TaylorShiftSummability

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_taylor_partialSum_sub_le {Ψ Ψ' : ℕ → Ω} {c z : Ω} (hΨ : ∀ j, w (Ψ j) ≤ 1) (hc : w c < 1) (hz : w z < 1)
    (hT : ∀ k, ValuationHasSum w (fun j => (j.choose k : Ω) * Ψ j * c ^ (j - k)) (Ψ' k)) (i M : ℕ) :
    w (∑ k ∈ range M, (k.choose i : Ω) * Ψ' k * z ^ (k - i) -
      ∑ j ∈ range M, (j.choose i : Ω) * Ψ j * (z + c) ^ (j - i)) ≤ (max (w c) (w z)) ^ (M - i) := by
  classical
  set r := max (w c) (w z) with hr
  have hr1 : r < 1 := max_lt hc hz
  have hcr : w c ≤ r := le_max_left _ _
  have hzr : w z ≤ r := le_max_right _ _
  have hB : ∑ j ∈ range M, (j.choose i : Ω) * Ψ j * (z + c) ^ (j - i) =
      ∑ k ∈ range M, (k.choose i : Ω) * (∑ j ∈ range M, (j.choose k : Ω) * Ψ j * c ^ (j - k)) * z ^ (k - i) := by
    have : ∀ j ∈ range M, (j.choose i : Ω) * Ψ j * (z + c) ^ (j - i) =
        ∑ k ∈ range M, (k.choose i : Ω) * ((j.choose k : Ω) * Ψ j * c ^ (j - k)) * z ^ (k - i) := by
      intro j hj
      rw [← sum_choose_mul_pow_eq]
      apply Finset.sum_subset (fun x hx => by simp at hx hj ⊢; omega)
      intro k _ hkj
      simp at hkj
      simp [Nat.choose_eq_zero_of_lt (by omega : j < k)]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hB, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro k hk
  have hkM : k < M := Finset.mem_range.1 hk
  rcases lt_or_ge k i with hki | hik
  · simp [Nat.choose_eq_zero_of_lt hki]
  have e : (k.choose i : Ω) * Ψ' k * z ^ (k - i) -
      (k.choose i : Ω) * (∑ j ∈ range M, (j.choose k : Ω) * Ψ j * c ^ (j - k)) * z ^ (k - i) =
      (k.choose i : Ω) * (Ψ' k - ∑ j ∈ range M, (j.choose k : Ω) * Ψ j * c ^ (j - k)) * z ^ (k - i) := by ring
  rw [e, map_mul, map_mul, map_pow]
  have htail := valuation_sub_sum_range_le_of_valuationHasSum (hT k) M (B := r ^ (M - k)) (fun j hj => by
    rw [map_mul, map_mul, map_pow]
    calc w (j.choose k : Ω) * w (Ψ j) * w c ^ (j - k) ≤ 1 * 1 * r ^ (j - k) :=
          mul_le_mul' (mul_le_mul' (valuation_natCast_le_one _) (hΨ j)) (pow_le_pow_left₀ zero_le hcr _)
      _ ≤ r ^ (M - k) := by rw [one_mul, one_mul]; exact pow_le_pow_of_le_one zero_le hr1.le (by omega))
  calc w (k.choose i : Ω) * w (Ψ' k - ∑ j ∈ range M, (j.choose k : Ω) * Ψ j * c ^ (j - k)) * w z ^ (k - i)
      ≤ 1 * r ^ (M - k) * r ^ (k - i) :=
        mul_le_mul' (mul_le_mul' (valuation_natCast_le_one _) htail) (pow_le_pow_left₀ zero_le hzr _)
    _ = r ^ (M - i) := by rw [one_mul, ← pow_add]; congr 1; omega

theorem valuationHasSum_taylor_shift_iff {Ψ Ψ' : ℕ → Ω} {c z : Ω} (hΨ : ∀ j, w (Ψ j) ≤ 1) (hc : w c < 1) (hz : w z < 1)
    (hT : ∀ k, ValuationHasSum w (fun j => (j.choose k : Ω) * Ψ j * c ^ (j - k)) (Ψ' k)) (i : ℕ) (s : Ω) :
    ValuationHasSum w (fun k => (k.choose i : Ω) * Ψ' k * z ^ (k - i)) s ↔
      ValuationHasSum w (fun j => (j.choose i : Ω) * Ψ j * (z + c) ^ (j - i)) s := by
  have hr1 : max (w c) (w z) < 1 := max_lt hc hz
  have key : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ M, N ≤ M → w (∑ k ∈ range M, (k.choose i : Ω) * Ψ' k * z ^ (k - i) -
      ∑ j ∈ range M, (j.choose i : Ω) * Ψ j * (z + c) ^ (j - i)) < ε := by
    intro ε hε
    obtain ⟨N2, hN2⟩ := exists_pow_lt_of_lt_one hε hr1
    exact ⟨N2 + i, fun M hM => lt_of_le_of_lt (valuation_taylor_partialSum_sub_le hΨ hc hz hT i M)
      (lt_of_le_of_lt (pow_le_pow_of_le_one zero_le hr1.le (by omega)) hN2)⟩
  constructor
  · intro h ε hε
    obtain ⟨N1, hN1⟩ := h ε hε
    obtain ⟨N2, hN2⟩ := key ε hε
    refine ⟨max N1 N2, fun M hM => ?_⟩
    have e : s - ∑ j ∈ range M, (j.choose i : Ω) * Ψ j * (z + c) ^ (j - i) =
        (s - ∑ k ∈ range M, (k.choose i : Ω) * Ψ' k * z ^ (k - i)) +
        (∑ k ∈ range M, (k.choose i : Ω) * Ψ' k * z ^ (k - i) -
          ∑ j ∈ range M, (j.choose i : Ω) * Ψ j * (z + c) ^ (j - i)) := by ring
    rw [e]
    exact w.map_add_lt (hN1 M (le_of_max_le_left hM)) (hN2 M (le_of_max_le_right hM))
  · intro h ε hε
    obtain ⟨N1, hN1⟩ := h ε hε
    obtain ⟨N2, hN2⟩ := key ε hε
    refine ⟨max N1 N2, fun M hM => ?_⟩
    have e : s - ∑ k ∈ range M, (k.choose i : Ω) * Ψ' k * z ^ (k - i) =
        (s - ∑ j ∈ range M, (j.choose i : Ω) * Ψ j * (z + c) ^ (j - i)) -
        (∑ k ∈ range M, (k.choose i : Ω) * Ψ' k * z ^ (k - i) -
          ∑ j ∈ range M, (j.choose i : Ω) * Ψ j * (z + c) ^ (j - i)) := by ring
    rw [e]
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt (hN1 M (le_of_max_le_left hM)) (hN2 M (le_of_max_le_right hM)))

theorem exists_valuationHasSum_of_tendsto_zero (hcw : ThickLocalUniformization.IsCompleteValuation w) {a : ℕ → Ω}
    (ha : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ j, N ≤ j → w (a j) < ε) : ∃ s, ValuationHasSum w a s := by
  have hcau : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      w (∑ j ∈ range m, a j - ∑ j ∈ range n, a j) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := ha ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hgen : ∀ m n, N ≤ n → n ≤ m → w (∑ j ∈ range m, a j - ∑ j ∈ range n, a j) < ε := by
      intro m n hn hnm
      rw [← Finset.sum_range_add_sum_Ico _ hnm, add_sub_cancel_left]
      rcases Nat.eq_or_lt_of_le hnm with h | h
      · subst h; simpa using hε
      · obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.Ico n m) (fun j => w (a j))
          ⟨n, Finset.mem_Ico.2 ⟨le_rfl, h⟩⟩
        exact lt_of_le_of_lt (Valuation.map_sum_le w hmax) (hN j0 (hn.trans (Finset.mem_Ico.1 hj0).1))
    rcases le_total n m with h | h
    · exact hgen m n hn h
    · rw [← Valuation.map_neg, neg_sub]; exact hgen n m hm h
  obtain ⟨y, hy⟩ := hcw _ hcau
  refine ⟨y, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hy ε hε
  exact ⟨N, fun M hM => by rw [Valuation.map_sub_swap]; exact hN M hM⟩

end TaylorShiftSummability

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TaylorShiftSummability in
theorem exists_valuationHasSum_taylor_shift {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} (hcw : ThickLocalUniformization.IsCompleteValuation w) (Ψ : ℕ → Ω)
    (c U ψ : Ω) (hΨ : ∀ j, w (Ψ j) ≤ 1) (hc : w c < 1) (hU : w U < 1) (hψ : ValuationHasSum w (fun j => Ψ j * U ^ j) ψ) :
    ∃ Ψ' : ℕ → Ω, (∀ k, ValuationHasSum w (fun j => (j.choose k : Ω) * Ψ j * c ^ (j - k)) (Ψ' k)) ∧
      ValuationHasSum w (fun k => Ψ' k * (U - c) ^ k) ψ := by
  have hex : ∀ k, ∃ s, ValuationHasSum w (fun j => (j.choose k : Ω) * Ψ j * c ^ (j - k)) s := by
    intro k
    apply exists_valuationHasSum_of_tendsto_zero hcw
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc
    refine ⟨N + k, fun j hj => ?_⟩
    rw [map_mul, map_mul, map_pow]
    calc w (j.choose k : Ω) * w (Ψ j) * w c ^ (j - k) ≤ 1 * 1 * w c ^ N :=
          mul_le_mul' (mul_le_mul' (valuation_natCast_le_one _) (hΨ j)) (pow_le_pow_of_le_one zero_le hc.le (by omega))
      _ < ε := by rw [one_mul, one_mul]; exact hN
  choose Ψ' hΨ' using hex
  refine ⟨Ψ', hΨ', ?_⟩
  have hUc : w (U - c) < 1 := lt_of_le_of_lt (w.map_sub _ _) (max_lt hU hc)
  have := (valuationHasSum_taylor_shift_iff hΨ hc hUc hΨ' 0 ψ).2 (by simpa using hψ)
  simpa using this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
