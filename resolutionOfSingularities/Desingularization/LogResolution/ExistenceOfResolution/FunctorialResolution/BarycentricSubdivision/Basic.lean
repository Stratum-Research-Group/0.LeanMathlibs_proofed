import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
open scoped BigOperators

universe u

section

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul (u : M →* Multiplicative ℕ) (m n : M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u (m * n) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u m + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u n := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight; rw [map_mul, toAdd_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_one (u : M →* Multiplicative ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u 1 = 0 := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero (u : M →* Multiplicative ℕ) (m : M) : m ∈ MonoidHom.mker u ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u m = 0 := by
  rw [MonoidHom.mem_mker]; unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight
  constructor
  · intro h; rw [h]; rfl
  · intro h; rw [← ofAdd_toAdd (u m), h]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mul_mem_mker_iff (u : M →* Multiplicative ℕ) (m n : M) :
    m * n ∈ MonoidHom.mker u ↔ m ∈ MonoidHom.mker u ∧ n ∈ MonoidHom.mker u := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul, Nat.add_eq_zero_iff]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_le_closure_inter (S : Set M) (hS : Submonoid.closure S = ⊤) (u : M →* Multiplicative ℕ) :
    MonoidHom.mker u ≤ Submonoid.closure (S ∩ MonoidHom.mker u) := by
  intro m hm
  have hmS : m ∈ Submonoid.closure S := by rw [hS]; trivial
  suffices H : ∀ x ∈ Submonoid.closure S, x ∈ MonoidHom.mker u →
      x ∈ Submonoid.closure (S ∩ MonoidHom.mker u) from H m hmS hm
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem x hx => exact fun h => Submonoid.subset_closure ⟨hx, h⟩
  | one => exact fun _ => Submonoid.one_mem _
  | mul x y _ _ ihx ihy =>
    intro h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mul_mem_mker_iff] at h
    exact Submonoid.mul_mem _ (ihx h.1) (ihy h.2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_eq_closure_inter (S : Set M) (hS : Submonoid.closure S = ⊤) (u : M →* Multiplicative ℕ) :
    MonoidHom.mker u = Submonoid.closure (S ∩ MonoidHom.mker u) :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_le_closure_inter S hS u) (Submonoid.closure_le.2 Set.inter_subset_right)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.finite_kernel_faces (hM : Monoid.FG M) : {F : Submonoid M | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace F}.Finite := by
  classical
  obtain ⟨S, hS⟩ := Monoid.isMulFG_iff.1 hM
  have : {F : Submonoid M | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace F} ⊆
      (fun T : Finset M => Submonoid.closure (T : Set M)) '' (S.powerset : Set _) := by
    rintro F ⟨u, rfl⟩
    refine ⟨S.filter (· ∈ MonoidHom.mker u),
      Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), ?_⟩
    show Submonoid.closure ((S.filter (· ∈ MonoidHom.mker u) : Finset M) : Set M) = MonoidHom.mker u
    conv_rhs => rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_eq_closure_inter (S : Set M) hS u]
    congr 1; ext x; simp
  exact Set.Finite.subset (Set.Finite.image _ (Finset.finite_toSet _)) this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.finite_faces_above (hM : Monoid.FG M) (F : Submonoid M) :
    {G : Submonoid M | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G ∧ G ≠ ⊤ ∧ F ≤ G}.Finite :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.finite_kernel_faces hM).subset fun _ h => h.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_pos (hM : Monoid.FG M) {F : Submonoid M} (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace F) (hF' : F ≠ ⊤) : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel
  rw [Set.ncard_pos (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.finite_faces_above hM F)]
  exact ⟨F, hF, hF', le_rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_lt_of_lt (hM : Monoid.FG M) {F G : Submonoid M} (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace F) (hF' : F ≠ ⊤) (hFG : F < G) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel
  apply Set.ncard_lt_ncard _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.finite_faces_above hM F)
  refine ⟨fun H hH => ⟨hH.1, hH.2.1, hFG.le.trans hH.2.2⟩, fun h => ?_⟩
  have := (h ⟨hF, hF', le_rfl⟩).2.2
  exact (lt_irrefl F) (lt_of_lt_of_le hFG this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_injOn (hM : Monoid.FG M) {s : Finset (Submonoid M)} (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) :
    Set.InjOn _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel (↑s : Set (Submonoid M)) := by
  intro F hF G hG h
  rcases hs.2 F hF G hG with h1 | h1
  · rcases h1.lt_or_eq with h2 | h2
    · exact absurd h (ne_of_gt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_lt_of_lt hM (hs.1 F hF).1 (hs.1 F hF).2 h2))
    · exact h2
  · rcases h1.lt_or_eq with h2 | h2
    · exact absurd h (ne_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_lt_of_lt hM (hs.1 G hG).1 (hs.1 G hG).2 h2))
    · exact h2.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.card_chainCone (hM : Monoid.FG M) (b : Submonoid M → (M →* Multiplicative ℕ)) {s : Finset (Submonoid M)}
    (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b s).support.card = s.card :=
  Finset.card_image_of_injOn (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_injOn hM hs)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_faceLabel (hM : Monoid.FG M) (b : Submonoid M → (M →* Multiplicative ℕ)) {s : Finset (Submonoid M)}
    (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) {F : Submonoid M} (hF : F ∈ s) (m : M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m := by
  classical
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval
  rw [Finset.sum_apply, Finset.sum_eq_single F]
  · simp
  · intro G hG hGF
    rw [Pi.single_apply, if_neg]
    exact fun h => hGF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_injOn hM hs hF hG h).symm
  · exact fun h => absurd hF h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_of_not_mem (b : Submonoid M → (M →* Multiplicative ℕ)) (s : Finset (Submonoid M)) (m : M) (j : ℕ)
    (hj : j ∉ s.image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s m j = 0 := by
  classical
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun G hG => ?_
  rw [Pi.single_apply, if_neg]
  rintro rfl
  exact hj (Finset.mem_image_of_mem _ hG)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_chain_image (hM : Monoid.FG M) {s : Finset (Submonoid M)} (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) (f t : ℕ → ℚ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (s.image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel) f t = ∑ F ∈ s, f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F) * t (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F) := by
  classical
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm
  rw [Finset.sum_image (fun F hF G hG h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_injOn hM hs hF hG h)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_chainEval (hM : Monoid.FG M) (b : Submonoid M → (M →* Multiplicative ℕ)) {s : Finset (Submonoid M)}
    (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) (m : M) (t : ℕ → ℚ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainCone b s).support (fun j => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval b s m j : ℤ) : ℚ)) t = ∑ F ∈ s, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ) * t (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F) := by
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (s.image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel) _ t = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_chain_image hM hs]
  refine Finset.sum_congr rfl fun F hF => ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chainEval_faceLabel hM b hs hF]; simp

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
