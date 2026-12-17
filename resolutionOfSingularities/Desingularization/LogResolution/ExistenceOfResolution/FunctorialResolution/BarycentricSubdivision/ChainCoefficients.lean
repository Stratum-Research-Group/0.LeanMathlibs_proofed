import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainCoefficients
open scoped BigOperators

universe u

section

variable {M : Type u} [CommMonoid M]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homSubOfLe' (w₁ w₂ : M →* Multiplicative ℕ) (h : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w₂ m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w₁ m) : M →* Multiplicative ℕ where
  toFun m := Multiplicative.ofAdd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w₁ m - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w₂ m)
  map_one' := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_one]; rfl
  map_mul' m n := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul, ← ofAdd_add]
    congr 1
    have := h m; have := h n; omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_homSubOfLe (w₁ w₂ : M →* Multiplicative ℕ) (h : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w₂ m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w₁ m) (m : M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homSubOfLe' w₁ w₂ h) m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w₁ m - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w₂ m := rfl

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homNsmul (k : ℕ) (w : M →* Multiplicative ℕ) : M →* Multiplicative ℕ where
  toFun m := Multiplicative.ofAdd (k * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m)
  map_one' := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_one, mul_zero]; rfl
  map_mul' m n := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul, mul_add, ofAdd_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_homNsmul (k : ℕ) (w : M →* Multiplicative ℕ) (m : M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homNsmul k w) m = k * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.subset_mem_faceChains {s t : Finset (Submonoid M)} (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) (ht : t ⊆ s) : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains :=
  ⟨fun F hF => hs.1 F (ht hF), fun F hF G hG => hs.2 F (ht hF) G (ht hG)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positive_combination_eq_zero_iff {b : Submonoid M → (M →* Multiplicative ℕ)} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b) {s : Finset (Submonoid M)}
    (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) {c : Submonoid M → ℚ} (hc : ∀ F ∈ s, 0 < c F) (m : M) :
    ∑ F ∈ s, c F * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ) = 0 ↔ ∀ F ∈ s, m ∈ F := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun F hF => mul_nonneg (hc F hF).le (Nat.cast_nonneg _))]
  refine forall₂_congr fun F hF => ?_
  rw [mul_eq_zero, or_iff_right (hc F hF).ne', Nat.cast_eq_zero, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero,
    hb F (hs.1 F hF).1 (hs.1 F hF).2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positive_combination_nonneg (b : Submonoid M → (M →* Multiplicative ℕ)) (s : Finset (Submonoid M)) {c : Submonoid M → ℚ}
    (hc : ∀ F ∈ s, 0 < c F) (m : M) : 0 ≤ ∑ F ∈ s, c F * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ) :=
  Finset.sum_nonneg fun F hF => mul_nonneg (hc F hF).le (Nat.cast_nonneg _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_min_of_chain (hM : Monoid.FG M) {s : Finset (Submonoid M)} (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) (hne : s.Nonempty) :
    ∃ F0 ∈ s, ∀ G ∈ s, F0 ≤ G := by
  obtain ⟨F0, hF0, hmax⟩ := s.exists_max_image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel hne
  refine ⟨F0, hF0, fun G hG => ?_⟩
  rcases hs.2 F0 hF0 G hG with h | h
  · exact h
  · rcases h.lt_or_eq with h2 | h2
    · exact absurd (hmax G hG) (not_le.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_lt_of_lt hM (hs.1 G hG).1 (hs.1 G hG).2 h2))
    · rw [h2]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain (s : Finset (Submonoid M)) (c : Submonoid M → ℚ) : ℕ → ℚ := ∑ F ∈ s, Pi.single (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F) (c F)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain_faceLabel (hM : Monoid.FG M) {s : Finset (Submonoid M)} (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) (c : Submonoid M → ℚ)
    {F : Submonoid M} (hF : F ∈ s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain s c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F) = c F := by
  classical
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain
  rw [Finset.sum_apply, Finset.sum_eq_single F]
  · simp
  · intro G hG hGF
    rw [Pi.single_apply, if_neg]
    exact fun h => hGF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_injOn hM hs hF hG h).symm
  · exact fun h => absurd hF h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain_of_not_mem (s : Finset (Submonoid M)) (c : Submonoid M → ℚ) (j : ℕ) (hj : j ∉ s.image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain s c j = 0 := by
  classical
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun G hG => ?_
  rw [Pi.single_apply, if_neg]
  rintro rfl
  exact hj (Finset.mem_image_of_mem _ hG)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain_nonneg (s : Finset (Submonoid M)) {c : Submonoid M → ℚ} (hc : ∀ F ∈ s, 0 < c F) (j : ℕ) :
    0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain s c j := by
  classical
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain
  rw [Finset.sum_apply]
  refine Finset.sum_nonneg fun G hG => ?_
  rw [Pi.single_apply]
  split_ifs
  · exact (hc G hG).le
  · exact le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_of_positive_combination (hM : Monoid.FG M) (b : Submonoid M → (M →* Multiplicative ℕ)) {u : M →* Multiplicative ℕ}
    {s : Finset (Submonoid M)} (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) {c : Submonoid M → ℚ} (hc : ∀ F ∈ s, 0 < c F)
    (h : ∀ m, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u m : ℚ) = ∑ F ∈ s, c F * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u (s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain s c) := by
  refine ⟨hs, ⟨fun j hj => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain_of_not_mem s c j hj, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain_nonneg s hc⟩, fun j hj => ?_, fun m => ?_⟩
  · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hj
    show 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain s c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain_faceLabel hM hs c hF]; exact hc F hF
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_chainEval hM b hs, h m]
    refine Finset.sum_congr rfl fun F hF => ?_
    show _ = _ * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain s c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain_faceLabel hM hs c hF, mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positive_combination_of_isDecomposition (hM : Monoid.FG M) {b : Submonoid M → (M →* Multiplicative ℕ)} {u : M →* Multiplicative ℕ}
    {p : Finset (Submonoid M) × (ℕ → ℚ)} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p) :
    (∀ F ∈ p.1, 0 < p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F)) ∧ ∀ m, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u m : ℚ) = ∑ F ∈ p.1, p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ) := by
  refine ⟨fun F hF => h.2.2.1 _ (Finset.mem_image_of_mem _ hF), fun m => ?_⟩
  rw [h.2.2.2 m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_chainEval hM b h.1]
  exact Finset.sum_congr rfl fun F _ => mul_comm _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainCoefficients
