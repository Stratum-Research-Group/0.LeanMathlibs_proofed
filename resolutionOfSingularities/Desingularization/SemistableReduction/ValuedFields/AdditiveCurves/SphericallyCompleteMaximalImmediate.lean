import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NestedBalls
open Polynomial

universe u

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.MaximalImmediateExtension

section
variable {C : Type u} [NormedField C] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [IsAlgClosed Ω] [Algebra C Ω]

lemma dist_baseField (K : IntermediateField C Ω) (a b : K) : dist a b = ‖(a : Ω) - b‖ := by
  rw [dist_eq_norm]; rfl

theorem sphericallyComplete_of_isMaximalImmediate (hN : NestedBalls Ω) (K : IntermediateField C Ω) (hK : IsImmediate K)
    (hmax : ∀ K' : IntermediateField C Ω, IsImmediate K' → K ≤ K' → K' ≤ K) :
    Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K := by
  intro S hS hmeet
  have meet : ∀ a ∈ S, ∀ b ∈ S, ‖(a.1 : Ω) - b.1‖ ≤ max a.2 b.2 := by
    intro a ha b hb
    obtain ⟨p, hpa, hpb⟩ := hmeet a ha b hb
    rw [Metric.mem_closedBall, dist_baseField] at hpa hpb
    exact dist_le_of_ball_inter hpa hpb
  have hnn : ∀ a ∈ S, 0 ≤ a.2 := by
    intro a ha
    obtain ⟨p, hpa, -⟩ := hmeet a ha a ha
    exact Metric.nonempty_closedBall.1 ⟨p, hpa⟩
  by_cases hmin : ∃ a ∈ S, ∀ b ∈ S, a.2 ≤ b.2
  · obtain ⟨a, ha, hab⟩ := hmin
    refine ⟨a.1, Set.mem_iInter₂.2 fun b hb => ?_⟩
    rw [Metric.mem_closedBall, dist_baseField]
    exact (meet a ha b hb).trans (max_le (hab b hb) le_rfl)
  push_neg at hmin
  set Rs := Prod.snd '' S with hRs
  have hRne : Rs.Nonempty := hS.image _
  have hRbdd : BddBelow Rs := ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact hnn a ha⟩
  obtain ⟨u, hu, hlim, huR⟩ := exists_seq_tendsto_sInf hRne hRbdd
  have hch : ∀ n, ∃ a ∈ S, a.2 = u n := fun n => huR n
  choose a haS ha2 using hch
  obtain ⟨x, hx⟩ := hN (fun n => ((a n).1 : Ω)) u hu (fun n => by
    have := meet (a (n + 1)) (haS _) (a n) (haS n)
    rw [ha2, ha2] at this
    exact this.trans (max_le (hu (Nat.le_succ n)) le_rfl))
  have hr : ∀ b ∈ S, sInf Rs ≤ b.2 := fun b hb => csInf_le hRbdd ⟨b, hb, rfl⟩
  have hxin : ∀ b ∈ S, ‖x - b.1‖ ≤ b.2 := by
    intro b hb
    obtain ⟨b', hb', hlt⟩ := hmin b hb
    have hev : ∀ᶠ n in Filter.atTop, u n < b.2 :=
      hlim.eventually (gt_mem_nhds (lt_of_le_of_lt (hr b' hb') hlt))
    obtain ⟨n, hn⟩ := hev.exists
    have h1 := meet (a n) (haS n) b hb
    rw [ha2] at h1
    exact sub_le_of_le ((hx n).trans hn.le) (h1.trans (max_le hn.le le_rfl))
  by_contra hne
  apply not_exists_gap K hK hmax x (sInf Rs)
  · intro m hm
    by_contra hc; push_neg at hc
    apply hne
    refine ⟨⟨m, hm⟩, Set.mem_iInter₂.2 fun b hb => ?_⟩
    rw [Metric.mem_closedBall, dist_baseField]
    exact sub_le_of_le (by rw [norm_sub_rev]; exact hc.trans (hr b hb)) (hxin b hb)
  · intro s hs
    obtain ⟨_, ⟨b, hb, rfl⟩, hbs⟩ := exists_lt_of_csInf_lt hRne hs
    exact ⟨b.1, b.1.2, lt_of_le_of_lt (hxin b hb) hbs⟩

theorem immediate_bot : IsImmediate (⊥ : IntermediateField C Ω) := by
  intro z hz hz0
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hz
  exact ⟨c, by simpa using norm_pos_iff.2 hz0⟩

theorem exists_maximal :
    ∃ K : IntermediateField C Ω, IsImmediate K ∧
      ∀ K' : IntermediateField C Ω, IsImmediate K' → K ≤ K' → K' ≤ K := by
  obtain ⟨K, -, hK, hmax⟩ := zorn_le_nonempty₀ {K : IntermediateField C Ω | IsImmediate K}
    (fun c hcs hchain y hy => by
      have hne : Nonempty c := ⟨⟨y, hy⟩⟩
      have hdir : Directed (· ≤ ·) (fun K : c => (K : IntermediateField C Ω)) :=
        hchain.directedOn.directed_val
      refine ⟨⨆ K : c, (K : IntermediateField C Ω), ?_, fun z hz =>
        le_iSup (fun K : c => (K : IntermediateField C Ω)) ⟨z, hz⟩⟩
      intro w hw hw0
      have : w ∈ (⋃ K : c, ((K : IntermediateField C Ω) : Set Ω)) := by
        rw [← IntermediateField.coe_iSup_of_directed hdir]; exact hw
      obtain ⟨K, hK⟩ := Set.mem_iUnion.1 this
      exact hcs K.2 w hK hw0) ⊥ immediate_bot
  exact ⟨K, hK, fun K' h1 h2 => hmax h1 h2⟩

end

theorem isMaximalImmediate_of_sphericallyComplete (C : Type u) [NormedField C] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
    [IsAlgClosed Ω] [Algebra C Ω] (hnorm : ∀ c : C, ‖algebraMap C Ω c‖ = ‖c‖)
    (hN : NestedBalls Ω) :
    ∃ (M : Type u) (_ : NormedField M) (_ : IsUltrametricDist M) (_ : NormedAlgebra C M),
      Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete M ∧ ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - algebraMap C M c‖ < ‖x‖ := by
  obtain ⟨K, hK, hmax⟩ := exists_maximal (C := C) (Ω := Ω)
  have hU : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b =>
      norm_add_le_max (a : Ω) b
  let alg : NormedAlgebra C K :=
    { (inferInstance : Algebra C K) with
      norm_smul_le := fun c x => by
        show ‖((c • x : K) : Ω)‖ ≤ ‖c‖ * ‖(x : Ω)‖
        rw [IntermediateField.coe_smul, Algebra.smul_def, norm_mul, hnorm] }
  refine ⟨K, inferInstance, hU, alg, sphericallyComplete_of_isMaximalImmediate hN K hK hmax, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := hK x x.2 (by simpa using hx)
  exact ⟨c, hc⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.MaximalImmediateExtension
