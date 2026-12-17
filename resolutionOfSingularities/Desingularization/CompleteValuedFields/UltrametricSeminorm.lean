import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry
import Mathlib

universe u v
namespace Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

variable {P : Type u} [NormedField P] [IsUltrametricDist P]
variable {V : Type v} [AddCommGroup V] [Module P V]

structure IsUltrametricSeminorm (ν : V → ℝ) : Prop where
  add : ∀ x y, ν (x + y) ≤ max (ν x) (ν y)
  smul : ∀ (a : P) x, ν (a • x) = ‖a‖ * ν x

namespace IsUltrametricSeminorm
variable {ν : V → ℝ} (h : IsUltrametricSeminorm (P := P) ν)
include h

lemma map_zero : ν 0 = 0 := by simpa using h.smul 0 0

lemma map_neg (x : V) : ν (-x) = ν x := by
  have := h.smul (-1) x; simpa using this

lemma nonneg (x : V) : 0 ≤ ν x := by
  have h1 := h.add x (-x)
  rw [add_neg_cancel, h.map_zero, h.map_neg] at h1
  simpa using h1

lemma map_sub_comm (x y : V) : ν (x - y) = ν (y - x) := by
  rw [← neg_sub, h.map_neg]

lemma map_sub_le_max (x y z : V) : ν (x - z) ≤ max (ν (x - y)) (ν (y - z)) := by
  have := h.add (x - y) (y - z); rwa [sub_add_sub_cancel] at this

end IsUltrametricSeminorm

def IsSphericallyCompleteOn (ν : V → ℝ) (S : Set V) : Prop :=
  ∀ T : Set (V × ℝ), T.Nonempty → (∀ a ∈ T, a.1 ∈ S) →
    (∀ a ∈ T, ∀ b ∈ T, ν (a.1 - b.1) ≤ max a.2 b.2) → ∃ x ∈ S, ∀ a ∈ T, ν (x - a.1) ≤ a.2

theorem exists_mem_forall_le_of_isSphericallyCompleteOn {ν : V → ℝ} (h : IsUltrametricSeminorm (P := P) ν) (W : Submodule P V) (hW : IsSphericallyCompleteOn ν (W : Set V))
    (x : V) : ∃ s₀ ∈ W, ∀ s ∈ W, ν (x - s₀) ≤ ν (x - s) := by
  obtain ⟨s₀, hs₀, hT⟩ := hW ((fun s => (s, ν (x - s))) '' (W : Set V))
    ⟨_, ⟨0, W.zero_mem, rfl⟩⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hs)
    (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
      have := h.map_sub_le_max s x s'
      rw [h.map_sub_comm s x] at this; exact this)
  refine ⟨s₀, hs₀, fun s hs => ?_⟩
  have h1 := hT _ ⟨s, hs, rfl⟩
  calc ν (x - s₀) ≤ max (ν (x - s)) (ν (s - s₀)) := h.map_sub_le_max _ _ _
    _ ≤ ν (x - s) := max_le le_rfl (by rw [h.map_sub_comm]; exact h1)

lemma apply_add_smul_eq_max_of_forall_le {ν : V → ℝ} (h : IsUltrametricSeminorm (P := P) ν) (W : Submodule P V) (f : V)
    (hmin : ∀ s ∈ W, ν f ≤ ν (f - s)) (w : V) (hw : w ∈ W) (a : P) :
    ν (w + a • f) = max (ν w) (‖a‖ * ν f) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [h.nonneg w]
  have h1 : ‖a‖ * ν f ≤ ν (w + a • f) := by
    have : w + a • f = a • (f - (-(a⁻¹ • w))) := by
      rw [sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul, add_comm]
    rw [this, h.smul]
    exact mul_le_mul_of_nonneg_left (hmin _ (W.neg_mem (W.smul_mem _ hw))) (norm_nonneg _)
  apply le_antisymm
  · have := h.add w (a • f); rwa [h.smul] at this
  · refine max_le ?_ h1
    have := h.add (w + a • f) (-(a • f))
    rw [add_neg_cancel_right, h.map_neg, h.smul] at this
    exact this.trans (max_le le_rfl h1)

lemma isSphericallyCompleteOn_norm_univ (hP : Desingularization.AbsorbingWords.SphericallyComplete P) : IsSphericallyCompleteOn (fun x : P => ‖x‖) (Set.univ : Set P) := by
  intro T hT _ hpair
  obtain ⟨x, hx⟩ := hP T hT (by
    intro a ha b hb
    rcases le_total a.2 b.2 with hab | hab
    · refine ⟨a.1, ?_, ?_⟩
      · have := hpair a ha a ha; simp at this; simpa [Metric.mem_closedBall] using this
      · have := hpair a ha b hb; rw [max_eq_right hab] at this
        simpa [Metric.mem_closedBall, dist_eq_norm] using this
    · refine ⟨b.1, ?_, ?_⟩
      · have := hpair a ha b hb; rw [max_eq_left hab] at this
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using this
      · have := hpair b hb b hb; simp at this; simpa [Metric.mem_closedBall] using this)
  refine ⟨x, trivial, fun a ha => ?_⟩
  have := Set.mem_iInter₂.1 hx a ha
  simpa [Metric.mem_closedBall, dist_eq_norm] using this

lemma mem_span_range_iff_exists_add_smul_last {d : ℕ} (e : Fin (d + 1) → V) (y : V) :
    y ∈ Submodule.span P (Set.range e) ↔
      ∃ w ∈ Submodule.span P (Set.range (fun i : Fin d => e i.castSucc)), ∃ a : P,
        y = w + a • e (Fin.last d) := by
  simp only [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, ⟨fun i => c i.castSucc, rfl⟩, c (Fin.last d), by rw [Fin.sum_univ_castSucc]⟩
  · rintro ⟨_, ⟨c, rfl⟩, a, rfl⟩
    refine ⟨Fin.snoc c a, ?_⟩
    rw [Fin.sum_univ_castSucc]; simp

theorem isSphericallyCompleteOn_span (hP : Desingularization.AbsorbingWords.SphericallyComplete P) {ν : V → ℝ} (h : IsUltrametricSeminorm (P := P) ν) :
    ∀ (d : ℕ) (e : Fin d → V), IsSphericallyCompleteOn ν (Submodule.span P (Set.range e) : Set V) := by
  intro d
  induction d with
  | zero =>
    intro e T hT hS hp0
    refine ⟨0, Submodule.zero_mem _, fun a ha => ?_⟩
    have h0 : a.1 = 0 := by
      have := hS a ha; simpa [Set.range_eq_empty] using this
    have := hp0 a ha a ha
    simpa [h0] using this
  | succ d ih =>
    intro e T hT hS hpair
    set W := Submodule.span P (Set.range (fun i : Fin d => e i.castSucc))
    obtain ⟨s₀, hs₀, hmin⟩ := exists_mem_forall_le_of_isSphericallyCompleteOn h W (ih _) (e (Fin.last d))
    set f := e (Fin.last d) - s₀
    have hmin' : ∀ s ∈ W, ν f ≤ ν (f - s) := fun s hs => by
      have := hmin (s₀ + s) (W.add_mem hs₀ hs)
      simpa [f, sub_sub] using this
    have hdec : ∀ y ∈ (Submodule.span P (Set.range e) : Set V), ∃ w ∈ W, ∃ a : P, y = w + a • f := by
      intro y hy
      obtain ⟨w, hw, a, rfl⟩ := (mem_span_range_iff_exists_add_smul_last e y).1 hy
      exact ⟨w + a • s₀, W.add_mem hw (W.smul_mem _ hs₀), a, by simp only [f, smul_sub]; abel⟩
    choose! wf hwf af haf using hdec
    have hdist : ∀ a ∈ T, ∀ b ∈ T, ν (a.1 - b.1) = max (ν (wf a.1 - wf b.1)) (‖af a.1 - af b.1‖ * ν f) := by
      intro a ha b hb
      have : a.1 - b.1 = (wf a.1 - wf b.1) + (af a.1 - af b.1) • f := by
        conv_lhs => rw [haf a.1 (hS a ha), haf b.1 (hS b hb)]
        rw [sub_smul]; abel
      rw [this, apply_add_smul_eq_max_of_forall_le h W f hmin' _ (W.sub_mem (hwf _ (hS a ha)) (hwf _ (hS b hb)))]
    obtain ⟨w', hw', hw'T⟩ := ih (fun i : Fin d => e i.castSucc)
      ((fun a => (wf a.1, a.2)) '' T) (hT.image _)
      (by rintro _ ⟨a, ha, rfl⟩; exact hwf _ (hS a ha))
      (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        have := hpair a ha b hb; rw [hdist a ha b hb] at this
        exact (le_max_left _ _).trans this)
    have hl0 : ∃ l : P, ∀ a ∈ T, ‖l - af a.1‖ * ν f ≤ a.2 := by
      rcases (h.nonneg f).lt_or_eq with hδ | hδ
      · obtain ⟨l, -, hl⟩ := isSphericallyCompleteOn_norm_univ hP ((fun a => (af a.1, a.2 / ν f)) '' T) (hT.image _)
          (fun _ _ => trivial)
          (by
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
            have := hpair a ha b hb; rw [hdist a ha b hb] at this
            have h2 := (le_max_right _ _).trans this
            simp only
            rw [max_div_div_right hδ.le, le_div_iff₀ hδ]; exact h2)
        refine ⟨l, fun a ha => ?_⟩
        have := hl _ ⟨a, ha, rfl⟩
        simp only at this
        rwa [le_div_iff₀ hδ] at this
      · refine ⟨0, fun a ha => ?_⟩
        rw [← hδ, mul_zero]
        have := hpair a ha a ha; simpa [h.map_zero] using this
    obtain ⟨l, hl⟩ := hl0
    have hfS : f ∈ Submodule.span P (Set.range e) :=
      Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩) hs₀)
    have hWLeSpan : W ≤ Submodule.span P (Set.range e) :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
    refine ⟨w' + l • f, Submodule.add_mem _ (hWLeSpan hw') (Submodule.smul_mem _ _ hfS), fun a ha => ?_⟩
    have : w' + l • f - a.1 = (w' - wf a.1) + (l - af a.1) • f := by
      conv_lhs => rw [haf a.1 (hS a ha)]
      rw [sub_smul]; abel
    rw [this, apply_add_smul_eq_max_of_forall_le h W f hmin' _ (W.sub_mem hw' (hwf _ (hS a ha)))]
    exact max_le (hw'T _ ⟨a, ha, rfl⟩) (hl a ha)

theorem exists_orthogonal_spanning_family (hP : Desingularization.AbsorbingWords.SphericallyComplete P) {ν : V → ℝ} (h : IsUltrametricSeminorm (P := P) ν) :
    ∀ (d : ℕ) (e : Fin d → V), ∃ f : Fin d → V,
      Submodule.span P (Set.range f) = Submodule.span P (Set.range e) ∧
      ∀ (c : Fin d → P) (i : Fin d), ‖c i‖ * ν (f i) ≤ ν (∑ j, c j • f j) := by
  intro d
  induction d with
  | zero => intro e; exact ⟨e, rfl, fun _ i => i.elim0⟩
  | succ d ih =>
    intro e
    obtain ⟨f', hf'span, hf'⟩ := ih (fun i => e i.castSucc)
    set W := Submodule.span P (Set.range (fun i : Fin d => e i.castSucc))
    obtain ⟨s₀, hs₀, hmin⟩ := exists_mem_forall_le_of_isSphericallyCompleteOn h W (isSphericallyCompleteOn_span hP h d _) (e (Fin.last d))
    set g := e (Fin.last d) - s₀
    have hmin' : ∀ s ∈ W, ν g ≤ ν (g - s) := fun s hs => by
      have := hmin (s₀ + s) (W.add_mem hs₀ hs)
      simpa [g, sub_sub] using this
    refine ⟨Fin.snoc f' g, ?_, ?_⟩
    · ext y
      rw [mem_span_range_iff_exists_add_smul_last, mem_span_range_iff_exists_add_smul_last]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hf'span]
      constructor
      · rintro ⟨w, hw, a, rfl⟩
        exact ⟨w - a • s₀, W.sub_mem hw (W.smul_mem _ hs₀), a, by simp only [g, smul_sub]; abel⟩
      · rintro ⟨w, hw, a, rfl⟩
        exact ⟨w + a • s₀, W.add_mem hw (W.smul_mem _ hs₀), a, by simp only [g, smul_sub]; abel⟩
    · intro c i
      have hsum : ∑ j, c j • (Fin.snoc f' g : Fin (d + 1) → V) j =
          (∑ j : Fin d, c j.castSucc • f' j) + c (Fin.last d) • g := by
        rw [Fin.sum_univ_castSucc]; simp
      have hW : (∑ j : Fin d, c j.castSucc • f' j) ∈ W := by
        rw [← hf'span]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [hsum, apply_add_smul_eq_max_of_forall_le h W g hmin' _ hW]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp only [Fin.snoc_castSucc]
        exact (hf' (fun j => c j.castSucc) i).trans (le_max_left _ _)

end Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
