import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ProjectiveAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.CaratheodoryRepresentation
open scoped BigOperators

universe u

section

variable {M : Type u} [CommMonoid M]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation (b : Submonoid M → (M →* Multiplicative ℕ)) (D : Finset (Submonoid M)) (u : M →* Multiplicative ℕ)
    (t : Submonoid M → ℚ) : Prop :=
  (∀ G, 0 ≤ t G) ∧ (∀ G ∉ D, t G = 0) ∧ ∀ m, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u m : ℚ) = ∑ G ∈ D, t G * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G) m : ℚ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue (D : Finset (Submonoid M)) (N : ℕ) (t : Submonoid M → ℚ) : ℚ := ∑ G ∈ D, t G * (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport (D : Finset (Submonoid M)) (t : Submonoid M → ℚ) : Finset (Submonoid M) := D.filter (fun G => 0 < t G)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.LinearlyIndependentFaces (b : Submonoid M → (M →* Multiplicative ℕ)) (S : Finset (Submonoid M)) : Prop :=
  ∀ g : Submonoid M → ℚ, (∀ m, ∑ G ∈ S, g G * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G) m : ℚ) = 0) → ∀ G ∈ S, g G = 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.sum_positiveSupport {D : Finset (Submonoid M)} {t : Submonoid M → ℚ} (ht : ∀ G, 0 ≤ t G) (f : Submonoid M → ℚ) :
    ∑ G ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t, t G * f G = ∑ G ∈ D, t G * f G := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport
  apply Finset.sum_filter_of_ne
  intro G _ h
  rcases (ht G).lt_or_eq with h' | h'
  · exact h'
  · rw [← h', zero_mul] at h; exact absurd rfl h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.eq_zero_of_not_mem_positiveSupport {b : Submonoid M → (M →* Multiplicative ℕ)} {D : Finset (Submonoid M)}
    {u : M →* Multiplicative ℕ} {t : Submonoid M → ℚ} (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u t) {G : Submonoid M}
    (hn : G ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t) : t G = 0 := by
  by_cases hD : G ∈ D
  · have : ¬ 0 < t G := fun hp => hn (Finset.mem_filter.2 ⟨hD, hp⟩)
    exact le_antisymm (not_lt.1 this) (ht.1 G)
  · exact ht.2.1 G hD

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.representation_unique_of_independent {b : Submonoid M → (M →* Multiplicative ℕ)} {D : Finset (Submonoid M)}
    {u : M →* Multiplicative ℕ} {t₁ t₂ : Submonoid M → ℚ} (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u t₁) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u t₂)
    (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t₂) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.LinearlyIndependentFaces b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t₁)) : t₁ = t₂ := by
  have key := hI (fun G => t₁ G - t₂ G) (fun m => by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.sum_positiveSupport h₁.1 (fun G => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G) m : ℚ)), hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.sum_positiveSupport h₂.1 (fun G => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G) m : ℚ)),
      ← h₁.2.2 m, ← h₂.2.2 m, sub_self])
  funext G
  by_cases hG : G ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t₁
  · exact sub_eq_zero.1 (key G hG)
  · have hG' : G ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t₂ := hs ▸ hG
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.eq_zero_of_not_mem_positiveSupport h₁ hG, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.eq_zero_of_not_mem_positiveSupport h₂ hG']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_neg_coeff_of_relation {b : Submonoid M → (M →* Multiplicative ℕ)} {D : Finset (Submonoid M)} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b)
    (hD : ∀ G ∈ D, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G ∧ G ≠ ⊤) {S : Finset (Submonoid M)} (hS : S ⊆ D)
    {h : Submonoid M → ℚ} (h0 : ∀ m, ∑ G ∈ S, h G * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G) m : ℚ) = 0) (hne : ∃ G ∈ S, h G ≠ 0) :
    ∃ G ∈ S, h G < 0 := by
  by_contra hc
  push_neg at hc
  obtain ⟨G₀, hG₀, hne₀⟩ := hne
  have hpos : 0 < h G₀ := lt_of_le_of_ne (hc G₀ hG₀) (Ne.symm hne₀)
  obtain ⟨hd, htop⟩ := hD G₀ (hS hG₀)
  have hk := hb G₀ hd htop
  obtain ⟨m, hm⟩ : ∃ m, m ∉ G₀ := by
    by_contra hh; push_neg at hh
    exact htop (eq_top_iff.2 fun x _ => hh x)
  have hv : 0 < (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G₀) m : ℚ) := by
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G₀) m ≠ 0 := by
      intro h0'; apply hm; rw [← hk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.mem_mker_iff_weight_eq_zero]; exact h0'
    exact_mod_cast Nat.pos_of_ne_zero this
  have : 0 < ∑ G ∈ S, h G * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G) m : ℚ) :=
    Finset.sum_pos' (fun G hG => mul_nonneg (hc G hG) (Nat.cast_nonneg _)) ⟨G₀, hG₀, mul_pos hpos hv⟩
  rw [h0 m] at this; exact lt_irrefl _ this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.caratheodory_representation {b : Submonoid M → (M →* Multiplicative ℕ)} {D : Finset (Submonoid M)} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b)
    (hD : ∀ G ∈ D, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G ∧ G ≠ ⊤) (N : ℕ) {u : M →* Multiplicative ℕ} :
    ∀ n, ∀ t, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u t → (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t).card = n →
      ∃ t', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u t' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.LinearlyIndependentFaces b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t') ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue D N t ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue D N t' := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t ht hn
  by_cases hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.LinearlyIndependentFaces b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t)
  · exact ⟨t, ht, hI, le_rfl⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.LinearlyIndependentFaces at hI
  push_neg at hI
  obtain ⟨g, hg0, G₀, hG₀, hgne⟩ := hI
  have hSD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t ⊆ D := Finset.filter_subset _ _
  have hgneg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_neg_coeff_of_relation hb hD hSD hg0 ⟨G₀, hG₀, hgne⟩
  have hmg0 : ∀ m, ∑ G ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t, (-g) G * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G) m : ℚ) = 0 := fun m => by
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hg0 m, neg_zero]
  have hmgneg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_neg_coeff_of_relation hb hD hSD hmg0 ⟨G₀, hG₀, by simpa using hgne⟩
  obtain ⟨h, hh0, hhneg, hhd⟩ : ∃ h : Submonoid M → ℚ, (∀ m, ∑ G ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t, h G * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G) m : ℚ) = 0) ∧
      (∃ G ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t, h G < 0) ∧ 0 ≤ ∑ G ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t, h G * (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G := by
    by_cases hd : 0 ≤ ∑ G ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t, g G * (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G
    · exact ⟨g, hg0, hgneg, hd⟩
    · refine ⟨-g, hmg0, hmgneg, ?_⟩
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      linarith
  have hPne : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t).filter (fun G => h G < 0)).Nonempty := by
    obtain ⟨G, hG, hlt⟩ := hhneg; exact ⟨G, Finset.mem_filter.2 ⟨hG, hlt⟩⟩
  obtain ⟨G₁, hG₁P, hmin⟩ := Finset.exists_min_image _ (fun G => t G / (-h G)) hPne
  have hG₁S : G₁ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t := (Finset.mem_filter.1 hG₁P).1
  have hG₁neg : h G₁ < 0 := (Finset.mem_filter.1 hG₁P).2
  have htG₁ : 0 < t G₁ := (Finset.mem_filter.1 hG₁S).2
  set θ := t G₁ / (-h G₁) with hθ
  have hθpos : 0 < θ := div_pos htG₁ (neg_pos.2 hG₁neg)
  set t' : Submonoid M → ℚ := fun G => t G + θ * (if G ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t then h G else 0) with ht'_def
  have ht'nn : ∀ G, 0 ≤ t' G := by
    intro G
    simp only [t']
    split_ifs with hG
    · by_cases hlt : h G < 0
      · have h1 := hmin G (Finset.mem_filter.2 ⟨hG, hlt⟩)
        have hpos : 0 < -h G := neg_pos.2 hlt
        rw [le_div_iff₀ hpos] at h1
        nlinarith
      · have : 0 ≤ h G := not_lt.1 hlt
        have := mul_nonneg hθpos.le this
        linarith [ht.1 G]
    · rw [mul_zero, add_zero]; exact ht.1 G
  have hrep : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsNonnegRepresentation b D u t' := by
    refine ⟨ht'nn, fun G hG => ?_, fun m => ?_⟩
    · have : G ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t := fun h' => hG (hSD h')
      simp only [t', if_neg this, mul_zero, add_zero]; exact ht.2.1 G hG
    · rw [ht.2.2 m]
      simp only [t', add_mul, Finset.sum_add_distrib, mul_assoc]
      rw [← Finset.mul_sum]
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hSD, hh0 m, mul_zero, add_zero]
  have hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue D N t ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue D N t' := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weightedValue
    simp only [t', add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [← Finset.mul_sum]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hSD]
    have := mul_nonneg hθpos.le hhd
    linarith
  have hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t' ⊂ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun G hG => ?_, fun heq => ?_⟩
    · obtain ⟨hGD, hGp⟩ := Finset.mem_filter.1 hG
      by_contra hGS
      simp only [t', if_neg hGS, mul_zero, add_zero] at hGp
      exact hGS (Finset.mem_filter.2 ⟨hGD, hGp⟩)
    · have hm : G₁ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.positiveSupport D t' := heq ▸ hG₁S
      have hp := (Finset.mem_filter.1 hm).2
      simp only [t', if_pos hG₁S] at hp
      have hne : -h G₁ ≠ 0 := ne_of_gt (neg_pos.2 hG₁neg)
      have e : θ * h G₁ = -t G₁ := by
        rw [hθ, div_mul_eq_mul_div, div_eq_iff hne]; ring
      linarith
  obtain ⟨t'', h1, h2, h3⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) t' hrep rfl
  exact ⟨t'', h1, h2, hV.trans h3⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.CaratheodoryRepresentation
