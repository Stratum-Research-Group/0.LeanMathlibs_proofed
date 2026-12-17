import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.FaceChains
open scoped BigOperators

universe u

section

variable {M : Type u} [CommMonoid M]

open Classical

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains_finite (hM : Monoid.FG M) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains : Set (Finset (Submonoid M))).Finite := by
  refine (Finset.finite_toSet ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.finite_kernel_faces hM).toFinset.powerset)).subset ?_
  intro s hs
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro F hF
  rw [Set.Finite.mem_toFinset]
  exact (hs.1 F hF).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.subset_mem_faceChains' {s s' : Finset (Submonoid M)} (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) (h : s' ⊆ s) : s' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains :=
  ⟨fun F hF => hs.1 F (h hF), fun F hF G hG => hs.2 F (h hF) G (h hG)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_insert (b : Submonoid M → (M →* Multiplicative ℕ)) {F₀ : Submonoid M} {s' : Finset (Submonoid M)}
    (hF₀ : F₀ ∉ s') (m : M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b (insert F₀ s') m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s' m + Pi.single (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F₀) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F₀) m : ℤ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval
  rw [Finset.sum_insert hF₀, add_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_nonneg (b : Submonoid M → (M →* Multiplicative ℕ)) (s : Finset (Submonoid M)) (m : M) (j : ℕ) :
    0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s m j := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval
  rw [Finset.sum_apply]
  refine Finset.sum_nonneg fun F _ => ?_
  rw [Pi.single_apply]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_eq_zero_of_mem (b : Submonoid M → (M →* Multiplicative ℕ)) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b) {s : Finset (Submonoid M)}
    (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) (m : M) (hm : ∀ G ∈ s, m ∈ G) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s m = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval
  refine Finset.sum_eq_zero fun G hG => ?_
  have h1 : m ∈ MonoidHom.mker (b G) := by rw [hb G (hs.1 G hG).1 (hs.1 G hG).2]; exact hm G hG
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero] at h1
  rw [h1]; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone_support (b : Submonoid M → (M →* Multiplicative ℕ)) (s : Finset (Submonoid M)) :
    ∀ l ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b s).lattice, ∀ j ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b s).support, l j = 0 := by
  intro l hl j hj
  induction hl using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨m, rfl⟩ := hx; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_of_not_mem b s m j hj
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | neg x _ hx => simp [hx]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.span_insert (hM : Monoid.FG M) (b : Submonoid M → (M →* Multiplicative ℕ)) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b)
    {F₀ : Submonoid M} {s' : Finset (Submonoid M)} (hF₀ : F₀ ∉ s') (hs : insert F₀ s' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains)
    (hmin : ∀ G ∈ s', F₀ ≤ G)
    (ih : ∀ x : ℕ → ℤ, (∀ j ∉ s'.image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel, x j = 0) → ∃ n : ℕ, 0 < n ∧ n • x ∈ AddSubgroup.closure (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s'))) :
    ∀ x : ℕ → ℤ, (∀ j ∉ (insert F₀ s').image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel, x j = 0) →
      ∃ n : ℕ, 0 < n ∧ n • x ∈ AddSubgroup.closure (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b (insert F₀ s'))) := by
  have hF0 := hs.1 F₀ (Finset.mem_insert_self _ _)
  have hs' : s' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.subset_mem_faceChains' hs (Finset.subset_insert _ _)
  obtain ⟨m₀, hm₀F, hm₀G⟩ : ∃ m₀, m₀ ∉ F₀ ∧ ∀ G ∈ s', m₀ ∈ G := by
    by_cases hne : s'.Nonempty
    · obtain ⟨G₁, hG₁, hmax⟩ := Finset.exists_max_image s' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel hne
      have hlt : F₀ < G₁ := lt_of_le_of_ne (hmin G₁ hG₁) (fun h => hF₀ (h ▸ hG₁))
      obtain ⟨m₀, hm₀, hm₀'⟩ := SetLike.exists_of_lt hlt
      refine ⟨m₀, hm₀', fun G hG => ?_⟩
      rcases hs'.2 G hG G₁ hG₁ with h | h
      · rcases h.lt_or_eq with h' | h'
        · exact absurd (hmax G hG) (not_le.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_lt_of_lt hM (hs'.1 G hG).1 (hs'.1 G hG).2 h'))
        · exact h' ▸ hm₀
      · exact h hm₀
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      by_contra hc
      push_neg at hc
      exact hF0.2 (eq_top_iff.2 fun m _ => by
        by_contra hm; obtain ⟨G, hG, _⟩ := hc m hm; simp at hG)
  set cN : ℕ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F₀) m₀ with hcN
  have hcpos : 0 < cN := by
    rw [hcN, Nat.pos_iff_ne_zero]; intro h0; apply hm₀F; rw [← hb F₀ hF0.1 hF0.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero]; exact h0
  have hev0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b (insert F₀ s') m₀ = Pi.single (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F₀) (cN : ℤ) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_insert b hF₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_eq_zero_of_mem b hb hs' m₀ hm₀G, zero_add]
  set Λ := AddSubgroup.closure (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b (insert F₀ s'))) with hΛ
  have he : Pi.single (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F₀) (cN : ℤ) ∈ Λ := hev0 ▸ AddSubgroup.subset_closure ⟨m₀, rfl⟩
  have htr : ∀ y ∈ AddSubgroup.closure (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s')), (cN : ℤ) • y ∈ Λ := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      have : (cN : ℤ) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s' m = (cN : ℤ) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b (insert F₀ s') m -
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F₀) m : ℤ) • Pi.single (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F₀) (cN : ℤ) := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_insert b hF₀]
        ext j
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> ring
      rw [this]
      exact Λ.sub_mem (Λ.zsmul_mem (AddSubgroup.subset_closure ⟨m, rfl⟩) _) (Λ.zsmul_mem he _)
    | zero => rw [smul_zero]; exact Λ.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact Λ.add_mem hx hy
    | neg x _ hx => rw [smul_neg]; exact Λ.neg_mem hx
  intro x hx
  set x' : ℕ → ℤ := Function.update x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F₀) 0 with hx'
  have hx'supp : ∀ j ∉ s'.image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel, x' j = 0 := by
    intro j hj
    rw [hx']
    by_cases hjF : j = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F₀
    · subst hjF; simp
    · rw [Function.update_of_ne hjF]
      apply hx
      rw [Finset.image_insert, Finset.mem_insert]
      push_neg
      exact ⟨hjF, hj⟩
  obtain ⟨n', hn', hn'x⟩ := ih x' hx'supp
  refine ⟨cN * n', Nat.mul_pos hcpos hn', ?_⟩
  have hid : (cN * n') • x = (cN : ℤ) • (n' • x') + ((n' : ℤ) * x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F₀)) • Pi.single (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F₀) (cN : ℤ) := by
    ext j
    rw [hx']
    by_cases hjF : j = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F₀
    · subst hjF; simp [Pi.single_apply]; ring
    · simp [Pi.single_apply, hjF, Function.update_of_ne hjF]; ring
  rw [hid]
  exact Λ.add_mem (htr _ hn'x) (Λ.zsmul_mem he _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.FaceChains
