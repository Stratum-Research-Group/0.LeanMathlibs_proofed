import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.FaceChains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainCones
open scoped BigOperators

universe u

section

variable {M : Type u} [CommMonoid M]

open Classical

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.span_chainEval (hM : Monoid.FG M) (b : Submonoid M → (M →* Multiplicative ℕ)) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b)
    (s : Finset (Submonoid M)) : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains →
    ∀ x : ℕ → ℤ, (∀ j ∉ s.image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel, x j = 0) → ∃ n : ℕ, 0 < n ∧ n • x ∈ AddSubgroup.closure (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s)) := by
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    by_cases hne : s.Nonempty
    · obtain ⟨F₀, hF₀s, hmax⟩ := Finset.exists_max_image s _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel hne
      have hmin : ∀ G ∈ s.erase F₀, F₀ ≤ G := by
        intro G hG
        have hGs := Finset.mem_of_mem_erase hG
        rcases hs.2 F₀ hF₀s G hGs with h | h
        · exact h
        · rcases h.lt_or_eq with h' | h'
          · exact absurd (hmax G hGs) (not_le.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_lt_of_lt hM (hs.1 G hGs).1 (hs.1 G hGs).2 h'))
          · exact h' ▸ le_rfl
      have hins : insert F₀ (s.erase F₀) = s := Finset.insert_erase hF₀s
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.span_insert hM b hb (by simp) (by rwa [hins]) hmin
        (ih _ (Finset.erase_ssubset hF₀s) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.subset_mem_faceChains' hs (Finset.erase_subset _ _)))
      rwa [hins] at this
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      intro x hx
      refine ⟨1, one_pos, ?_⟩
      have : x = 0 := funext fun j => hx j (by simp)
      rw [this, smul_zero]; exact AddSubgroup.zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone_valid (hM : Monoid.FG M) (b : Submonoid M → (M →* Multiplicative ℕ)) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b)
    {s : Finset (Submonoid M)} (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b s).IsAdmissible :=
  ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone_support b s, fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.span_chainEval hM b hb s hs x hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone_sub_face (hM : Monoid.FG M) (b : Submonoid M → (M →* Multiplicative ℕ)) {s : Finset (Submonoid M)}
    (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) {s' : Finset (Submonoid M)} (h : s' ⊆ s) :
    s' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains ∧ ∃ Bl ⊆ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b s).support, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b s' = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b s).face Bl ∧
      ∀ m, Multiplicative.toAdd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEvalHom b s' m) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict Bl (Multiplicative.toAdd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEvalHom b s m)) := by
  have hs' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.subset_mem_faceChains' hs h
  have hev : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s' m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict (s'.image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s m) := by
    intro m; funext j
    show _ = if j ∈ s'.image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel then _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s m j else 0
    split_ifs with hj
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hj
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_faceLabel hM b hs' hF, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_faceLabel hM b hs (h hF)]
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_of_not_mem b s' m j hj
  refine ⟨hs', s'.image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel, Finset.image_subset_image h, ?_, fun m => hev m⟩
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.mk _ _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.mk _ _
  congr 1
  rw [show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b s).lattice = AddSubgroup.closure (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s)) from rfl, AddMonoidHom.map_closure]
  congr 1
  ext y; constructor
  · rintro ⟨m, rfl⟩; exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s m, ⟨m, rfl⟩, (hev m).symm⟩
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨m, hev m⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_decomposition (b : Submonoid M → (M →* Multiplicative ℕ)) (u : M →* Multiplicative ℕ)
    (h : ∃ p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b u) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition; rw [dif_pos h]; exact h.choose_spec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_add (A : Finset ℕ) (l₁ l₂ : ℕ → ℤ) (t : ℕ → ℚ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (fun j => ((l₁ + l₂) j : ℚ)) t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (fun j => (l₁ j : ℚ)) t + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (fun j => (l₂ j : ℚ)) t := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Int.cast_add]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_neg (A : Finset ℕ) (l : ℕ → ℤ) (t : ℕ → ℚ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (fun j => ((-l) j : ℚ)) t = - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm A (fun j => (l j : ℚ)) t := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.neg_apply, Int.cast_neg]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficients_mem_lattice (b : Submonoid M → (M →* Multiplicative ℕ)) (u : M →* Multiplicative ℕ)
    {p : Finset (Submonoid M) × (ℕ → ℚ)} (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p) : p.2 ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b p.1).dualLattice := by
  refine ⟨hD.2.1.1, fun l hl => ?_⟩
  induction hl using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u m : ℤ), by rw [← hD.2.2.2 m]; norm_cast⟩
  | zero => exact ⟨0, by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm]⟩
  | add x y _ _ hx hy =>
    obtain ⟨z₁, h₁⟩ := hx; obtain ⟨z₂, h₂⟩ := hy
    exact ⟨z₁ + z₂, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_add, h₁, h₂]; push_cast; ring⟩
  | neg x _ hx =>
    obtain ⟨z, h⟩ := hx
    exact ⟨-z, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_neg, h]; push_cast; ring⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainCones
