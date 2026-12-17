import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.GreedyDecomposition
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.UniqueDecomposition
open scoped BigOperators

universe u

section

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chain_eq_empty_of_combination_zero {b : Submonoid M → (M →* Multiplicative ℕ)} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b) {s : Finset (Submonoid M)}
    (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) {c : Submonoid M → ℚ} (hc : ∀ F ∈ s, 0 < c F)
    (h : ∀ m, ∑ F ∈ s, c F * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ) = 0) : s = ∅ := by
  by_contra hne
  obtain ⟨F, hF⟩ := Finset.nonempty_iff_ne_empty.2 hne
  apply (hs.1 F hF).2
  rw [eq_top_iff]
  intro m _
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positive_combination_eq_zero_iff hb hs hc m).1 (h m) F hF

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coeff_le_of_min (hM : Monoid.FG M) {b : Submonoid M → (M →* Multiplicative ℕ)} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b)
    {s s' : Finset (Submonoid M)} (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) (hs' : s' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains) {F0 : Submonoid M} (hF0 : F0 ∈ s)
    (hmin : ∀ G ∈ s, F0 ≤ G) (hF0' : F0 ∈ s') {c c' : Submonoid M → ℚ} (hc : ∀ F ∈ s, 0 < c F)
    (hc' : ∀ F ∈ s', 0 < c' F)
    (h : ∀ m, ∑ F ∈ s, c F * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ) = ∑ F ∈ s', c' F * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ)) : c' F0 ≤ c F0 := by
  classical
  by_contra hlt0
  have hlt := not_le.1 hlt0
  have hex : ∃ m, m ∉ F0 ∧ ∀ G ∈ s.erase F0, m ∈ G := by
    by_cases he : (s.erase F0).Nonempty
    · obtain ⟨G1, hG1, hmin1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_min_of_chain hM (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.subset_mem_faceChains hs (Finset.erase_subset _ _)) he
      have hne : G1 ≠ F0 := Finset.ne_of_mem_erase hG1
      have hlt1 : F0 < G1 := lt_of_le_of_ne (hmin G1 (Finset.mem_of_mem_erase hG1)) (Ne.symm hne)
      obtain ⟨m, hm1, hm0⟩ := SetLike.exists_of_lt hlt1
      exact ⟨m, hm0, fun G hG => hmin1 G hG hm1⟩
    · have htop := (hs.1 F0 hF0).2
      obtain ⟨m, hm⟩ : ∃ m, m ∉ F0 := by
        by_contra hall
        exact htop (eq_top_iff.2 fun m _ => by by_contra hm; exact hall ⟨m, hm⟩)
      exact ⟨m, hm, fun G hG => absurd ⟨G, hG⟩ he⟩
  obtain ⟨m, hm0, hmG⟩ := hex
  have hv : (0 : ℚ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F0) m := by
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F0) m ≠ 0 := fun h0 => hm0 (by
      rw [← hb F0 (hs.1 F0 hF0).1 (hs.1 F0 hF0).2]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero _ m).2 h0)
    exact_mod_cast Nat.pos_of_ne_zero this
  have e1 : ∑ F ∈ s, c F * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ) = c F0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F0) m := by
    rw [← Finset.add_sum_erase s _ hF0, Finset.sum_eq_zero, add_zero]
    intro G hG
    have hGs := Finset.mem_of_mem_erase hG
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G) m = 0 :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero _ m).1 (by rw [hb G (hs.1 G hGs).1 (hs.1 G hGs).2]; exact hmG G hG)
    simp [this]
  have e2 : c' F0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F0) m ≤ ∑ F ∈ s', c' F * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ) := by
    rw [← Finset.add_sum_erase s' _ hF0']
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positive_combination_nonneg b (s'.erase F0) (fun G hG => hc' G (Finset.mem_of_mem_erase hG)) m
    linarith
  have e3 := h m
  have e4 := mul_lt_mul_of_pos_right hlt hv
  linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positive_combination_unique (hM : Monoid.FG M) {b : Submonoid M → (M →* Multiplicative ℕ)} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b) (n : ℕ) :
    ∀ s s' : Finset (Submonoid M), s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains → s' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains → s.card = n → ∀ c c' : Submonoid M → ℚ,
      (∀ F ∈ s, 0 < c F) → (∀ F ∈ s', 0 < c' F) →
      (∀ m, ∑ F ∈ s, c F * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ) = ∑ F ∈ s', c' F * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ)) →
      s = s' ∧ ∀ F ∈ s, c F = c' F := by
  classical
  induction n with
  | zero =>
    intro s s' hs hs' hn c c' hc hc' h
    have h0 : s = ∅ := Finset.card_eq_zero.1 hn
    subst h0
    have : s' = ∅ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chain_eq_empty_of_combination_zero hb hs' hc' fun m => by rw [← h m]; simp
    subst this
    exact ⟨rfl, by simp⟩
  | succ n ih =>
    intro s s' hs hs' hn c c' hc hc' h
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    have hne' : s'.Nonempty := by
      by_contra hne'
      rw [Finset.not_nonempty_iff_eq_empty] at hne'
      subst hne'
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.chain_eq_empty_of_combination_zero hb hs hc fun m => by rw [h m]; simp
      exact Finset.nonempty_iff_ne_empty.1 hne this
    obtain ⟨F0, hF0, hmin⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_min_of_chain hM hs hne
    obtain ⟨F1, hF1, hmin'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_min_of_chain hM hs' hne'
    have hmemF0 : ∀ m, m ∈ F0 ↔ ∀ G ∈ s, m ∈ G := fun m => ⟨fun hm G hG => hmin G hG hm, fun hm => hm F0 hF0⟩
    have hmemF1 : ∀ m, m ∈ F1 ↔ ∀ G ∈ s', m ∈ G := fun m => ⟨fun hm G hG => hmin' G hG hm, fun hm => hm F1 hF1⟩
    have hEq : F0 = F1 := by
      ext m
      rw [hmemF0, hmemF1, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positive_combination_eq_zero_iff hb hs hc, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positive_combination_eq_zero_iff hb hs' hc', h m]
    subst hEq
    have ha : c F0 = c' F0 :=
      le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coeff_le_of_min hM hb hs' hs hF1 hmin' hF0 hc' hc fun m => (h m).symm)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coeff_le_of_min hM hb hs hs' hF0 hmin hF1 hc hc' h)
    have hs1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.subset_mem_faceChains hs (Finset.erase_subset F0 s)
    have hs1' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.subset_mem_faceChains hs' (Finset.erase_subset F0 s')
    have hcard : (s.erase F0).card = n := by rw [Finset.card_erase_of_mem hF0]; omega
    obtain ⟨h1, h2⟩ := ih (s.erase F0) (s'.erase F0) hs1 hs1' hcard c c'
      (fun F hF => hc F (Finset.mem_of_mem_erase hF)) (fun F hF => hc' F (Finset.mem_of_mem_erase hF))
      (fun m => by
        have e := h m
        rw [← Finset.add_sum_erase s _ hF0, ← Finset.add_sum_erase s' _ hF1, ha] at e
        linarith)
    refine ⟨?_, fun F hF => ?_⟩
    · rw [← Finset.insert_erase hF0, ← Finset.insert_erase hF1, h1]
    · by_cases hFF : F = F0
      · rw [hFF]; exact ha
      · exact h2 F (Finset.mem_erase.2 ⟨hFF, hF⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.unique_decomposition : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.UniqueDecomposition.{u} := by
  intro M _ hM b hb u
  have hFG : Monoid.FG M := hM.2.2.1
  obtain ⟨s, c, hs, -, hc, hsum⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_positive_combination hFG hb _ u 1 one_pos rfl
  have hsum' : ∀ m, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u m : ℚ) = ∑ F ∈ s, c F * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b F) m : ℚ) := fun m => by rw [← hsum m]; simp
  refine ⟨(s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain s c), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.isDecomposition_of_positive_combination hFG b hs hc hsum', ?_⟩
  rintro ⟨s', t'⟩ hd
  obtain ⟨hpos', hsum''⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positive_combination_of_isDecomposition hFG hd
  obtain ⟨h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positive_combination_unique hFG hb _ s' s hd.1 hs rfl (fun F => t' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F)) c hpos' hc
    (fun m => by rw [← hsum'' m, hsum' m])
  subst h1
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases hj : j ∈ s'.image _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel
  · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hj
    show t' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain s' c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel F)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain_faceLabel hFG hd.1 c hF]; exact h2 F hF
  · show t' j = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain s' c j
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.coefficientsOfChain_of_not_mem s' c j hj]; exact hd.2.1.1 j hj

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.UniqueDecomposition
