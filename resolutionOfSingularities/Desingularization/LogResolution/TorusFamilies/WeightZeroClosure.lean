import Mathlib
import Desingularization.CommutativeAlgebra.Saturation
import Desingularization.LogResolution.TorusFamilies.TorificCharts
open scoped BigOperators
namespace Desingularization.LogResolution.Torification.TorificationLatticeSplitting

variable {Λ : Type} [AddCommGroup Λ]

theorem zsmul_mem_of_neg_mem {P : AddSubmonoid Λ} {ν : Λ} (h1 : ν ∈ P) (h2 : -ν ∈ P) (k : ℤ) : k • ν ∈ P := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [natCast_zsmul]; exact P.nsmul_mem h1 n
  · rw [neg_smul, ← smul_neg, natCast_zsmul]; exact P.nsmul_mem h2 n

theorem exists_sub_eq_of_mem_closure {P : AddSubmonoid Λ} {x : Λ} (hx : x ∈ AddSubgroup.closure (P : Set Λ)) :
    ∃ a ∈ P, ∃ b ∈ P, x = a - b := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, P.zero_mem, by simp⟩
  | zero => exact ⟨0, P.zero_mem, 0, P.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    exact ⟨a + c, P.add_mem ha hc, b + d, P.add_mem hb hd, by abel⟩
  | neg x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨b, hb, a, ha, by abel⟩

theorem exists_finite_residues_mod_closure_weight_zero (P : AddSubmonoid Λ) (hfg : P.FG) (wt : Λ →+ ℤ) (ν : Λ) (h1 : ν ∈ P) (h2 : -ν ∈ P)
    (q : ℤ) (M : ℕ) (hq : q * wt ν = M) (hM : 0 < M) :
    ∃ G : Set Λ, G.Finite ∧ (∀ x ∈ G, x ∈ P ∧ wt x = 0) ∧ ∀ l : ℤ, ∃ S : Set Λ, S.Finite ∧
      (∀ s ∈ S, s ∈ P ∧ wt s = l) ∧ ∀ m ∈ P, wt m = l → ∃ s ∈ S, m - s ∈ AddSubmonoid.closure G := by
  classical
  obtain ⟨s, hs, -⟩ := hfg.exists_minimal_closure_eq
  have hsP : ∀ h ∈ s, h ∈ P := fun h hh => hs ▸ AddSubmonoid.subset_closure hh
  have hlam : wt ν ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; omega
  let gen : Λ → Λ := fun h => M • h - (q * wt h) • ν
  have hgen0 : ∀ h, wt (gen h) = 0 := by
    intro h
    simp only [gen, map_sub, map_nsmul, map_zsmul, smul_eq_mul, nsmul_eq_mul]
    linear_combination (-(wt h)) * hq
  have hgenP : ∀ h ∈ P, gen h ∈ P := by
    intro h hh
    simp only [gen, sub_eq_add_neg, ← neg_smul]
    exact P.add_mem (P.nsmul_mem hh M) (zsmul_mem_of_neg_mem h1 h2 _)
  refine ⟨gen '' (s : Set Λ), s.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact ⟨hgenP h (hsP h hh), hgen0 h⟩
  intro l
  let red : (s → Fin M) → Λ := fun f =>
    (∑ i : s, (f i : ℕ) • (i : Λ)) + ((l - wt (∑ i : s, (f i : ℕ) • (i : Λ))) / wt ν) • ν
  refine ⟨Set.range red ∩ {x | x ∈ P ∧ wt x = l}, (Set.finite_range red).subset Set.inter_subset_left,
    fun x hx => hx.2, ?_⟩
  intro m hm hml
  rw [← hs, AddSubmonoid.mem_closure_finset'] at hm
  obtain ⟨a, rfl⟩ := hm
  let f : s → Fin M := fun i => ⟨a i % M, Nat.mod_lt _ hM⟩
  let t : s → ℕ := fun i => a i / M
  let K : ℤ := ∑ i : s, (t i : ℤ) * (q * wt (i : Λ))
  have hdec : ∑ i : s, a i • (i : Λ) = (∑ i : s, (f i : ℕ) • (i : Λ)) + ∑ i : s, t i • (M • (i : Λ)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, t]
    rw [← mul_smul, ← add_smul, Nat.mod_add_div']
  have hKν : K • ν = ∑ i : s, t i • ((q * wt (i : Λ)) • ν) := by
    simp only [K, Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← natCast_zsmul, smul_smul]
  have hdiff : (∑ i : s, a i • (i : Λ)) - ((∑ i : s, (f i : ℕ) • (i : Λ)) + K • ν) = ∑ i : s, t i • gen i := by
    rw [hdec, hKν]; simp only [gen, smul_sub, Finset.sum_sub_distrib]; abel
  have hrP : (∑ i : s, (f i : ℕ) • (i : Λ)) + K • ν ∈ P :=
    P.add_mem (AddSubmonoid.sum_mem _ fun i _ => P.nsmul_mem (hsP _ i.2) _) (zsmul_mem_of_neg_mem h1 h2 K)
  have hwd : wt (∑ i : s, t i • gen i) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun i _ => ?_; rw [map_nsmul, hgen0 i, smul_zero]
  have hwr : wt ((∑ i : s, (f i : ℕ) • (i : Λ)) + K • ν) = l := by
    have := congrArg wt hdiff; rw [map_sub, hml, hwd] at this; linarith
  have hK : K = (l - wt (∑ i : s, (f i : ℕ) • (i : Λ))) / wt ν := by
    apply Int.eq_ediv_of_mul_eq_right hlam
    rw [map_add, map_zsmul, smul_eq_mul] at hwr; linarith
  refine ⟨_, ⟨⟨f, ?_⟩, hrP, hwr⟩, ?_⟩
  · simp only [red]; rw [← hK]
  · rw [hdiff]
    exact AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_image_of_mem gen (Finset.mem_coe.2 i.2))) _

theorem fg_inf_ker (P : AddSubmonoid Λ) (hfg : P.FG) (wt : Λ →+ ℤ) (ν : Λ) (h1 : ν ∈ P) (h2 : -ν ∈ P)
    (q : ℤ) (M : ℕ) (hq : q * wt ν = M) (hM : 0 < M) :
    (P ⊓ wt.ker.toAddSubmonoid).FG := by
  obtain ⟨G, hGf, hG, hS⟩ := exists_finite_residues_mod_closure_weight_zero P hfg wt ν h1 h2 q M hq hM
  obtain ⟨S, hSf, hSP, hSm⟩ := hS 0
  rw [AddSubmonoid.fg_iff]
  refine ⟨G ∪ S, le_antisymm ?_ ?_, hGf.union hSf⟩
  · rw [AddSubmonoid.closure_le]; rintro x (hx | hx)
    · exact AddSubmonoid.mem_inf.2 ⟨(hG x hx).1, AddMonoidHom.mem_ker.2 (hG x hx).2⟩
    · exact AddSubmonoid.mem_inf.2 ⟨(hSP x hx).1, AddMonoidHom.mem_ker.2 (hSP x hx).2⟩
  · intro m hm
    obtain ⟨hmP, hm0⟩ := AddSubmonoid.mem_inf.1 hm
    obtain ⟨s', hs', hms⟩ := hSm m hmP (AddMonoidHom.mem_ker.1 hm0)
    have : m = s' + (m - s') := by abel
    rw [this]
    exact add_mem (AddSubmonoid.subset_closure (Or.inr hs'))
      (AddSubmonoid.closure_mono Set.subset_union_left hms)

theorem exists_weight_zero_sub_eq_of_mem_closure (P : AddSubmonoid Λ) (wt : Λ →+ ℤ) (ν : Λ) (h1 : ν ∈ P) (h2 : -ν ∈ P)
    (q : ℤ) (M : ℕ) (hq : q * wt ν = M) (hM : 0 < M) {x : Λ}
    (hx : x ∈ AddSubgroup.closure (P : Set Λ)) (hx0 : wt x = 0) :
    ∃ a ∈ P, ∃ b ∈ P, wt a = 0 ∧ wt b = 0 ∧ x = a - b := by
  obtain ⟨m, hm, m', hm', rfl⟩ := exists_sub_eq_of_mem_closure hx
  have hw : wt m = wt m' := by rw [map_sub] at hx0; linarith
  have hM1 : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
  have hc : (M - 1) • m + (-(q * wt m')) • ν ∈ P := P.add_mem (P.nsmul_mem hm _) (zsmul_mem_of_neg_mem h1 h2 _)
  refine ⟨m + ((M - 1) • m + (-(q * wt m')) • ν), P.add_mem hm hc,
    m' + ((M - 1) • m + (-(q * wt m')) • ν), P.add_mem hm' hc, ?_, ?_, by abel⟩
  · simp only [map_add, map_nsmul, map_zsmul, smul_eq_mul, nsmul_eq_mul, hM1, hw]
    linear_combination (-(wt m')) * hq
  · simp only [map_add, map_nsmul, map_zsmul, smul_eq_mul, nsmul_eq_mul, hM1, hw]
    linear_combination (-(wt m')) * hq

theorem exists_orderUnit_of_fg (P : AddSubmonoid Λ) (hfg : P.FG) : ∃ u ∈ P, ∀ a ∈ P, ∃ n : ℕ, n • u - a ∈ P := by
  classical
  obtain ⟨s, rfl, -⟩ := hfg.exists_minimal_closure_eq
  refine ⟨∑ x ∈ s, x, AddSubmonoid.sum_mem _ fun x hx => AddSubmonoid.subset_closure hx, fun a ha => ?_⟩
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    refine ⟨1, ?_⟩
    rw [one_smul, ← Finset.sum_erase_add _ _ hx, add_sub_cancel_right]
    exact AddSubmonoid.sum_mem _ fun y hy => AddSubmonoid.subset_closure (Finset.mem_of_mem_erase hy)
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx; obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have : (n + m) • (∑ x ∈ s, x) - (x + y) = (n • (∑ x ∈ s, x) - x) + (m • (∑ x ∈ s, x) - y) := by
      rw [add_smul]; abel
    rw [this]; exact add_mem hn hm

theorem nsmul_sub_mem_of_sub_nsmul_mem (P : AddSubmonoid Λ) {u b : Λ} (hu : u ∈ P) {N n : ℕ} (hn : 0 < n) (h : N • u - n • b ∈ P) :
    n • (N • u - b) ∈ P := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : (k + 1) • (N • u - b) = (N • u - (k + 1) • b) + (k * N) • u := by
    simp only [add_smul, one_smul, smul_sub, mul_smul]; abel
  rw [this]; exact add_mem h (P.nsmul_mem hu _)

end Desingularization.LogResolution.Torification.TorificationLatticeSplitting
