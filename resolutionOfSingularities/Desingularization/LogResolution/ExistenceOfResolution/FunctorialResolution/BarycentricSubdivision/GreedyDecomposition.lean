import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.GreedyDecomposition
open scoped BigOperators

universe u

section

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.nonneg_of_nonneg_on_generators (S : Set M) (hS : Submonoid.closure S = ⊤) (f : M → ℚ) (h1 : f 1 = 0)
    (hmul : ∀ m n, f (m * n) = f m + f n) (hg : ∀ g ∈ S, 0 ≤ f g) (m : M) : 0 ≤ f m := by
  have hm : m ∈ Submonoid.closure S := by rw [hS]; trivial
  induction hm using Submonoid.closure_induction with
  | mem x hx => exact hg x hx
  | one => rw [h1]
  | mul x y _ _ hx hy => rw [hmul]; exact add_nonneg hx hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.greedy_step (hM : Monoid.FG M) {b : Submonoid M → (M →* Multiplicative ℕ)} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b)
    (w : M →* Multiplicative ℕ) (D : ℕ) (hD : 0 < D) (hF : MonoidHom.mker w ≠ ⊤) :
    ∃ (c : ℚ) (w' : M →* Multiplicative ℕ) (D' : ℕ), 0 < c ∧ 0 < D' ∧ MonoidHom.mker w < MonoidHom.mker w' ∧
      ∀ m, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m : ℚ) / D = c * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b (MonoidHom.mker w)) m : ℚ) + (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w' m : ℚ) / D' := by
  classical
  set F := MonoidHom.mker w with hFdef
  have hbF : MonoidHom.mker (b F) = F := hb F ⟨w, rfl⟩ hF
  obtain ⟨S, hS⟩ := Monoid.isMulFG_iff.1 hM
  set T := S.filter (· ∉ F) with hTdef
  have hT : T.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hF
    rw [eq_top_iff, ← hS, Submonoid.closure_le]
    intro g hg
    by_contra hgF
    have : g ∈ T := Finset.mem_filter.2 ⟨hg, hgF⟩
    rw [hne] at this; simp at this
  have hpos : ∀ g ∈ T, 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w g ∧ 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) g := fun g hg => by
    have hgF := (Finset.mem_filter.1 hg).2
    constructor
    · rw [Nat.pos_iff_ne_zero]; intro h; exact hgF ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero w g).2 h)
    · rw [Nat.pos_iff_ne_zero]; intro h; exact hgF (by rw [← hbF]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero _ g).2 h)
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  let r : M → ℚ := fun g => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w g : ℚ) / (D * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) g)
  set c := T.inf' hT r with hcdef
  have hc : 0 < c := (Finset.lt_inf'_iff hT).2 fun g hg =>
    div_pos (by exact_mod_cast (hpos g hg).1) (mul_pos hDq (by exact_mod_cast (hpos g hg).2))
  obtain ⟨g0, hg0, hcg0⟩ := Finset.exists_mem_eq_inf' hT r
  have hf : ∀ m, c * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ) ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m : ℚ) / D := by
    intro m
    have : 0 ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m : ℚ) / D - c * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.nonneg_of_nonneg_on_generators (S : Set M) hS (fun m => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m : ℚ) / D - c * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m)
      (by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_one]) (by intro m n; simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_mul]; push_cast; ring) ?_ m
    · linarith
    · intro g hg
      by_cases hgF : g ∈ F
      · have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w g = 0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero w g).1 hgF
        have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) g = 0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero _ g).1 (by rw [hbF]; exact hgF)
        simp [h1, h2]
      · have hgT : g ∈ T := Finset.mem_filter.2 ⟨hg, hgF⟩
        have hle : c ≤ r g := Finset.inf'_le r hgT
        have hv : (0 : ℚ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) g := by exact_mod_cast (hpos g hgT).2
        have : c * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) g ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w g : ℚ) / D := by
          calc c * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) g ≤ r g * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) g := mul_le_mul_of_nonneg_right hle hv.le
            _ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w g : ℚ) / D := by simp only [r]; field_simp
        show 0 ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w g : ℚ) / D - c * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) g
        linarith
  have hnum : 0 < c.num := Rat.num_pos.2 hc
  set p := c.num.toNat with hp
  set q := c.den with hqdef
  have hq : 0 < q := Nat.pos_of_ne_zero c.den_nz
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have hcpq : c = (p : ℚ) / q := by
    have : (p : ℚ) = (c.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum.le
    rw [this]; exact (Rat.num_div_den c).symm
  have hle : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homNsmul (D * p) (b F)) m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homNsmul q w) m := by
    intro m
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_homNsmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_homNsmul]
    have h := hf m
    rw [hcpq] at h
    have : ((D * p * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℕ) : ℚ) ≤ ((q * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m : ℕ) : ℚ) := by
      push_cast
      calc (D : ℚ) * p * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m = (D * q) * ((p / q) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m) := by field_simp
        _ ≤ (D * q) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m / D) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = q * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m := by field_simp
    exact_mod_cast this
  set w' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homSubOfLe' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homNsmul q w) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.homNsmul (D * p) (b F)) hle with hw'
  have hkey : ∀ m, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m : ℚ) / D = c * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ) + (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w' m : ℚ) / (D * q : ℕ) := by
    intro m
    rw [hw', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_homSubOfLe, Nat.cast_sub (hle m), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_homNsmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_homNsmul, hcpq]
    push_cast
    field_simp
    ring
  refine ⟨c, w', D * q, hc, Nat.mul_pos hD hq, ?_, hkey⟩
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨fun m hm => ?_, g0, ?_, (Finset.mem_filter.1 hg0).2⟩
  · have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m = 0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero w m).1 hm
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m = 0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero _ m).1 (by rw [hbF]; exact hm)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero, hw', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_homSubOfLe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_homNsmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight_homNsmul, h1, h2]
    simp
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero]
    have h := hkey g0
    have hv : (0 : ℚ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) g0 := by exact_mod_cast (hpos g0 hg0).2
    have hcv : c * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) g0 : ℚ) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w g0 : ℚ) / D := by
      rw [hcdef, hcg0]; simp only [r]; field_simp
    rw [hcv] at h
    have h3 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w' g0 : ℚ) / (D * q : ℕ) = 0 := by linarith
    have hDq' : ((D * q : ℕ) : ℚ) ≠ 0 := by positivity
    rw [div_eq_zero_iff, or_iff_left hDq'] at h3
    exact_mod_cast h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_positive_combination (hM : Monoid.FG M) {b : Submonoid M → (M →* Multiplicative ℕ)} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b) (n : ℕ) :
    ∀ (w : M →* Multiplicative ℕ) (D : ℕ), 0 < D → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel (MonoidHom.mker w) = n →
      ∃ (s : Finset (Submonoid M)) (c : Submonoid M → ℚ), s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains ∧ (∀ F ∈ s, MonoidHom.mker w ≤ F) ∧
        (∀ F ∈ s, 0 < c F) ∧ ∀ m, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m : ℚ) / D = ∑ F ∈ s, c F * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w D hD hn
  by_cases hF : MonoidHom.mker w = ⊤
  · refine ⟨∅, 0, ⟨by simp, by simp⟩, by simp, by simp, fun m => ?_⟩
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight w m = 0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero w m).1 (by rw [hF]; trivial)
    simp [this]
  · obtain ⟨c, w', D', hc, hD', hlt, hkey⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.greedy_step hM hb w D hD hF
    have hlab : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel (MonoidHom.mker w') < n := hn ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel_lt_of_lt hM ⟨w, rfl⟩ hF hlt
    obtain ⟨s, c', hs, hsF, hc', hsum⟩ := ih _ hlab w' D' hD' rfl
    have hFs : MonoidHom.mker w ∉ s := fun h => (lt_irrefl _) (lt_of_lt_of_le hlt (hsF _ h))
    refine ⟨insert (MonoidHom.mker w) s, fun G => if G = MonoidHom.mker w then c else c' G, ⟨?_, ?_⟩, ?_, ?_,
      fun m => ?_⟩
    · intro G hG
      rcases Finset.mem_insert.1 hG with h | hG
      · rw [h]; exact ⟨⟨w, rfl⟩, hF⟩
      · exact hs.1 G hG
    · intro G hG H hH
      rcases Finset.mem_insert.1 hG with h1 | hG <;> rcases Finset.mem_insert.1 hH with h2 | hH
      · exact Or.inl (by rw [h1, h2])
      · exact Or.inl (by rw [h1]; exact hlt.le.trans (hsF H hH))
      · exact Or.inr (by rw [h2]; exact hlt.le.trans (hsF G hG))
      · exact hs.2 G hG H hH
    · intro G hG
      rcases Finset.mem_insert.1 hG with h | hG
      · rw [h]
      · exact hlt.le.trans (hsF G hG)
    · intro G hG
      rcases Finset.mem_insert.1 hG with h | hG
      · simp [h, hc]
      · have : G ≠ MonoidHom.mker w := fun h => hFs (h ▸ hG)
        simp [this, hc' G hG]
    · rw [Finset.sum_insert hFs]
      dsimp only
      rw [if_pos rfl, hkey m, hsum m]
      congr 1
      refine Finset.sum_congr rfl fun G hG => ?_
      have : G ≠ MonoidHom.mker w := fun h => hFs (h ▸ hG)
      rw [if_neg this]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.GreedyDecomposition
