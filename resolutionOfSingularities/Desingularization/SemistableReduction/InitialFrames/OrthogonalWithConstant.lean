import Desingularization.SemistableReduction.OrthonormalFrames.NormEquivalenceTransfer
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.Field
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FiberNorms

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] (K₁ : Subfield F)

def IsOrthogonalWithConstant (α : ℝ) {m : ℕ} (e : Fin m → F) : Prop :=
  ∀ a : Fin m → F, (∀ i, a i ∈ K₁) → ∀ i, α * (‖e i‖ * ‖a i‖) ≤ ‖∑ i, e i * a i‖

def spanSet {m : ℕ} (e : Fin m → F) : Set F :=
  {w | ∃ a : Fin m → F, (∀ i, a i ∈ K₁) ∧ w = ∑ i, e i * a i}

variable [CompleteSpace F]

lemma isClosed_spanSet_of_isOrthogonalWithConstant (hK : IsClosed (K₁ : Set F)) {α : ℝ} (hα : 0 < α) {m : ℕ} {e : Fin m → F}
    (he : IsOrthogonalWithConstant K₁ α e) : IsClosed (spanSet K₁ e) := by
  refine IsSeqClosed.isClosed fun {u z} hu hz => ?_
  choose a ha hua using hu
  have hc : ∀ i, CauchySeq fun n => e i * a n i := by
    intro i
    have hcu := hz.cauchySeq
    rw [Metric.cauchySeq_iff'] at hcu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcu (α * ε) (mul_pos hα hε)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := he (fun i => a n i - a N i) (fun i => K₁.sub_mem (ha n i) (ha N i)) i
    have h2 : ∑ i, e i * (a n i - a N i) = u n - u N := by
      rw [hua n, hua N, ← Finset.sum_sub_distrib]; simp [mul_sub]
    rw [h2] at h1
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    have h3 := hN n hn
    rw [dist_eq_norm] at h3
    exact lt_of_mul_lt_mul_left (h1.trans_lt h3) hα.le
  choose y hy using fun i => cauchySeq_tendsto_of_complete (hc i)
  refine ⟨fun i => y i / e i, fun i => ?_, ?_⟩
  · by_cases hei : e i = 0
    · simp [hei, K₁.zero_mem]
    · have : Filter.Tendsto (fun n => a n i) Filter.atTop (nhds (y i / e i)) :=
        ((hy i).div_const (e i)).congr fun n => mul_div_cancel_left₀ _ hei
      exact hK.mem_of_tendsto this (Filter.Eventually.of_forall fun n => ha n i)
  · have hsum : Filter.Tendsto u Filter.atTop (nhds (∑ i, y i)) :=
      (tendsto_finsetSum Finset.univ fun i _ => hy i).congr fun n => (hua n).symm
    rw [tendsto_nhds_unique hz hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hei : e i = 0
    · have h0 : Filter.Tendsto (fun n => e i * a n i) Filter.atTop (nhds 0) := by simp [hei]
      simp [hei, tendsto_nhds_unique (hy i) h0]
    · exact (mul_div_cancel₀ _ hei).symm

lemma exists_almost_nearest_mem_spanSet (hK : IsClosed (K₁ : Set F)) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {m : ℕ} {e : Fin m → F}
    (he : IsOrthogonalWithConstant K₁ β e) (c : F) (hc : c ∉ spanSet K₁ e) :
    ∃ w ∈ spanSet K₁ e, ∀ w' ∈ spanSet K₁ e, β * ‖c - w‖ ≤ ‖c - w'‖ := by
  have hcl := isClosed_spanSet_of_isOrthogonalWithConstant K₁ hK hβ he
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl c hc
  set S := (fun w => ‖c - w‖) '' spanSet K₁ e
  have hne : S.Nonempty := ⟨_, 0, ⟨fun _ => 0, fun _ => K₁.zero_mem, by simp⟩, rfl⟩
  have hlb : ∀ b ∈ S, ε ≤ b := by
    rintro _ ⟨w, hw, rfl⟩
    by_contra h
    rw [not_le] at h
    exact hball (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact h) hw
  have hD : ε ≤ sInf S := le_csInf hne hlb
  have hbdd : BddBelow S := ⟨ε, hlb⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf S < sInf S / β by
    rw [lt_div_iff₀ hβ]; nlinarith)
  refine ⟨w, hw, fun w' hw' => ?_⟩
  have : sInf S ≤ ‖c - w'‖ := csInf_le hbdd ⟨w', hw', rfl⟩
  rw [lt_div_iff₀ hβ] at hlt
  simp only at hlt
  nlinarith

theorem exists_isOrthogonalWithConstant_decomposition (hK : IsClosed (K₁ : Set F)) : ∀ (r : ℕ) (c : Fin r → F) (α : ℝ), 0 < α → α < 1 →
    ∃ (m : ℕ) (e : Fin m → F) (A : Fin m → Fin r → F), (∀ i s, A i s ∈ K₁) ∧
      (∀ s, c s = ∑ i, e i * A i s) ∧ IsOrthogonalWithConstant K₁ α e := by
  intro r
  induction r with
  | zero =>
    intro c α _ _
    exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun s => Fin.elim0 s,
      fun a _ i => Fin.elim0 i⟩
  | succ r ih =>
    intro c α hα hα1
    set β := (1 + α) / 2 with hβdef
    have hβ0 : 0 < β := by linarith
    have hβ1 : β < 1 := by linarith
    have hαβ : α ≤ β * β := by nlinarith [sq_nonneg (1 - α)]
    have hαβ' : α ≤ β := by linarith
    obtain ⟨m, e, A, hA, hc, he⟩ := ih (fun s => c (Fin.castSucc s)) β hβ0 hβ1
    by_cases hin : c (Fin.last r) ∈ spanSet K₁ e
    · obtain ⟨b, hb, hbc⟩ := hin
      refine ⟨m, e, fun i => Fin.snoc (α := fun _ => F) (A i) (b i), fun i s => ?_, fun s => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun s => ?_) s
        · simp [hb]
        · simp [hA]
      · refine Fin.lastCases ?_ (fun s => ?_) s
        · simp [hbc]
        · simp [hc]
      · intro a ha i
        have := he a ha i
        have h0 : 0 ≤ ‖e i‖ * ‖a i‖ := by positivity
        nlinarith
    · obtain ⟨w, ⟨b, hb, rfl⟩, hfar⟩ := exists_almost_nearest_mem_spanSet K₁ hK hβ0 hβ1 he _ hin
      set d := c (Fin.last r) - ∑ i, e i * b i with hd
      refine ⟨m + 1, Fin.snoc (α := fun _ => F) e d,
        Fin.snoc (α := fun _ => Fin (r + 1) → F) (fun i => Fin.snoc (α := fun _ => F) (A i) (b i))
          (Fin.snoc (α := fun _ => F) (fun _ => 0) 1), fun i s => ?_, fun s => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · refine Fin.lastCases ?_ (fun s => ?_) s
          · simp [K₁.one_mem]
          · simp [K₁.zero_mem]
        · refine Fin.lastCases ?_ (fun s => ?_) s
          · simp [hb]
          · simp [hA]
      · rw [Fin.sum_univ_castSucc]
        refine Fin.lastCases ?_ (fun s => ?_) s
        · simp [hd]
        · simp [hc]
      · intro a ha i
        set a' : Fin m → F := fun i => a (Fin.castSucc i)
        set bb := a (Fin.last m)
        set w' := ∑ i, e i * a' i with hw'
        have hT : ∑ i, Fin.snoc (α := fun _ => F) e d i * a i = w' + d * bb := by
          rw [Fin.sum_univ_castSucc]; simp [a', bb, hw']
        rw [hT]
        have c1 : β * (‖d‖ * ‖bb‖) ≤ ‖w' + d * bb‖ := by
          by_cases hb0 : bb = 0
          · simp [hb0]
          · have hmem : (∑ i, e i * (b i - a' i / bb)) ∈ spanSet K₁ e :=
              ⟨_, fun i => K₁.sub_mem (hb i) (K₁.div_mem (ha _) (ha _)), rfl⟩
            have hf := hfar _ hmem
            have heq : w' + d * bb = bb * (c (Fin.last r) - ∑ i, e i * (b i - a' i / bb)) := by
              simp only [mul_sub, Finset.sum_sub_distrib, hd, hw']
              have hs : bb * ∑ x, e x * (a' x / bb) = ∑ i, e i * a' i := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
              rw [hs]; ring
            rw [heq, norm_mul]
            have := mul_le_mul_of_nonneg_left hf (norm_nonneg bb)
            nlinarith [norm_nonneg bb]
        have c2 : β * ‖w'‖ ≤ ‖w' + d * bb‖ := by
          have h := IsUltrametricDist.norm_add_le_max (w' + d * bb) (-(d * bb))
          rw [add_neg_cancel_right, norm_neg, norm_mul] at h
          rcases le_max_iff.1 h with h | h
          · nlinarith [norm_nonneg (w' + d * bb)]
          · nlinarith [norm_nonneg w']
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp only [Fin.snoc_last]
          have : 0 ≤ ‖d‖ * ‖bb‖ := by positivity
          nlinarith
        · simp only [Fin.snoc_castSucc]
          have h3 := he a' (fun i => ha _) i
          have : 0 ≤ ‖e i‖ * ‖a' i‖ := by positivity
          nlinarith

end
end Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
