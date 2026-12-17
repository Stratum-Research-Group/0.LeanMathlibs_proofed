import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.CaratheodoryRepresentation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.MeetCoefficients
open scoped BigOperators

universe u

section

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_coeff_pos {b : Submonoid M → (M →* Multiplicative ℕ)} {y : M →* Multiplicative ℕ}
    {p : Finset (Submonoid M) × (ℕ → ℚ)} (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b y p) {K : Submonoid M} (hK : K ∈ p.1) : 0 < p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K) :=
  hd.2.2.1 _ (Finset.mem_image_of_mem _ hK)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_of_isDecomposition (hM : Monoid.FG M) {b : Submonoid M → (M →* Multiplicative ℕ)} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b)
    {y : M →* Multiplicative ℕ} {p : Finset (Submonoid M) × (ℕ → ℚ)} (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b y p) (m : M) :
    m ∈ MonoidHom.mker y ↔ ∀ K ∈ p.1, m ∈ K := by
  have e := hd.2.2.2 m
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.linear_chainEval hM b hd.1] at e
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero]
  have hnn : ∀ K ∈ p.1, 0 ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b K) m : ℚ) * p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K) :=
    fun K hK => mul_nonneg (Nat.cast_nonneg _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_coeff_pos hd hK).le
  constructor
  · intro h0 K hK
    have h0' : ∑ K ∈ p.1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b K) m : ℚ) * p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K) = 0 := by rw [← e, h0]; simp
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0' K hK
    rcases mul_eq_zero.1 this with h1 | h1
    · rw [← hb K (hd.1.1 K hK).1 (hd.1.1 K hK).2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero]; exact_mod_cast h1
    · exact absurd h1 (ne_of_gt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_coeff_pos hd hK))
  · intro h
    have : ∑ K ∈ p.1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b K) m : ℚ) * p.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel K) = 0 :=
      Finset.sum_eq_zero fun K hK => by
        have := h K hK
        rw [← hb K (hd.1.1 K hK).1 (hd.1.1 K hK).2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero] at this
        rw [this]; simp
    rw [this] at e; exact_mod_cast e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_mul_eq_inf (u v : M →* Multiplicative ℕ) : MonoidHom.mker (u * v) = MonoidHom.mker u ⊓ MonoidHom.mker v := by
  ext m
  rw [Submonoid.mem_inf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight; rw [MonoidHom.mul_apply, toAdd_mul, Nat.add_eq_zero_iff]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.inf_mem_decomposition (hM : Monoid.FG M) {b : Submonoid M → (M →* Multiplicative ℕ)} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b)
    {G G' : Submonoid M} (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G ∧ G ≠ ⊤) (hG' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G' ∧ G' ≠ ⊤)
    {p : Finset (Submonoid M) × (ℕ → ℚ)} (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b (b G * b G') p) : G ⊓ G' ∈ p.1 := by
  have hk : MonoidHom.mker (b G * b G') = G ⊓ G' := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mker_mul_eq_inf, hb G hG.1 hG.2, hb G' hG'.1 hG'.2]
  have hne : p.1.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hG.2
    rw [eq_top_iff]
    intro m _
    have : m ∈ MonoidHom.mker (b G * b G') := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_of_isDecomposition hM hb hd m).2 (by rw [h0]; simp)
    rw [hk] at this; exact this.1
  obtain ⟨K₀, hK₀, hmax⟩ := Finset.exists_max_image p.1 _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel hne
  have hle : ∀ K ∈ p.1, K₀ ≤ K := by
    intro K hK
    rcases hd.1.2 K hK K₀ hK₀ with h | h
    · rcases h.lt_or_eq with h' | h'
      · exact absurd (hmax K hK) (not_le.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_lt_of_lt hM (hd.1.1 K hK).1 (hd.1.1 K hK).2 h'))
      · exact h'.symm.le
    · exact h
  have : G ⊓ G' = K₀ := by
    rw [← hk]; ext m
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_of_isDecomposition hM hb hd m]
    exact ⟨fun h => h K₀ hK₀, fun h K hK => hle K hK h⟩
  rw [this]; exact hK₀

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient (b : Submonoid M → (M →* Multiplicative ℕ)) (G G' : Submonoid M) : ℚ :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.decomposition b (b G * b G')).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel (G ⊓ G'))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.thresholdExponent (b : Submonoid M → (M →* Multiplicative ℕ)) (D : Finset (Submonoid M)) : ℕ :=
  ∑ p ∈ D ×ˢ D, (⌈2 / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient b p.1 p.2⌉₊ + 1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.le_sum_of_mem {α : Type*} (f : α → ℕ) (s : Finset α) {x : α} (hx : x ∈ s) : f x ≤ ∑ p ∈ s, f p :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient_bound_le_thresholdExponent {b : Submonoid M → (M →* Multiplicative ℕ)} {D : Finset (Submonoid M)} {G G' : Submonoid M}
    (hG : G ∈ D) (hG' : G' ∈ D) : ⌈2 / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient b G G'⌉₊ + 1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.thresholdExponent b D :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.le_sum_of_mem (fun p : Submonoid M × Submonoid M => ⌈2 / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.meetCoefficient b p.1 p.2⌉₊ + 1) (D ×ˢ D)
    (x := (G, G')) (Finset.mem_product.2 ⟨hG, hG'⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.pow_add_pow_lt_mul_pow {c : ℚ} {N a a' h : ℕ} (hc : 0 < c) (hN : 2 < c * N) (ha : a < h) (ha' : a' < h) :
    (N : ℚ) ^ a + (N : ℚ) ^ a' < c * (N : ℚ) ^ h := by
  have hN0 : (N : ℚ) ≠ 0 := by rintro h0; rw [h0, mul_zero] at hN; linarith
  have hN1 : (1 : ℚ) ≤ N := by
    have : N ≠ 0 := by exact_mod_cast hN0
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have h1 : (N : ℚ) ^ a ≤ (N : ℚ) ^ max a a' := pow_le_pow_right₀ hN1 (le_max_left _ _)
  have h2 : (N : ℚ) ^ a' ≤ (N : ℚ) ^ max a a' := pow_le_pow_right₀ hN1 (le_max_right _ _)
  have h3 : (N : ℚ) ^ (max a a' + 1) ≤ (N : ℚ) ^ h :=
    pow_le_pow_right₀ hN1 (Nat.succ_le_of_lt (max_lt ha ha'))
  have hpos : 0 < (N : ℚ) ^ max a a' := pow_pos (by linarith) _
  have h4 : 2 * (N : ℚ) ^ max a a' < (c * N) * (N : ℚ) ^ max a a' := mul_lt_mul_of_pos_right hN hpos
  rw [pow_succ] at h3
  have h5 : c * ((N : ℚ) ^ max a a' * N) ≤ c * (N : ℚ) ^ h := mul_le_mul_of_nonneg_left h3 hc.le
  have h6 : (c * N) * (N : ℚ) ^ max a a' = c * ((N : ℚ) ^ max a a' * N) := by ring
  linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul_hom' (u v : M →* Multiplicative ℕ) (m : M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (u * v) m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u m + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight v m := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight; rw [MonoidHom.mul_apply, toAdd_mul]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.MeetCoefficients
