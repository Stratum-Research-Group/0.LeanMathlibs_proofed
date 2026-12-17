import Desingularization.SemistableReduction.ResidueCharP.LogChartBlowups.SemistableLogCharts
universe u v
namespace Desingularization.SemistableReduction.LevelIdeals.StandardModelAway

section
variable {L : Type u} [Field L]

def away (R : Subring L) (t : L) : Subring L := Subring.closure ((R : Set L) ∪ {t⁻¹})

theorem le_away (R : Subring L) (t : L) : R ≤ away R t := fun _ hx => Subring.subset_closure (Or.inl hx)

theorem inv_mem_away (R : Subring L) (t : L) : t⁻¹ ∈ away R t := Subring.subset_closure (Or.inr rfl)

theorem away_le_of_inv_mem {R S : Subring L} {t : L} (h1 : R ≤ S) (h2 : t⁻¹ ∈ S) : away R t ≤ S :=
  Subring.closure_le.2 (Set.union_subset h1 (Set.singleton_subset_iff.2 h2))

theorem inv_mem_away_of_mul_eq {R : Subring L} {t y q : L} (hq : q ∈ R) (ht : y * q = t) (ht0 : t ≠ 0) :
    y⁻¹ ∈ away R t := by
  have hq0 : q ≠ 0 := by rintro rfl; exact ht0 (by rw [← ht, mul_zero])
  have e : y⁻¹ = q * t⁻¹ := by
    rw [← ht, mul_inv, ← mul_assoc, mul_comm q, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
  rw [e]
  exact mul_mem (le_away _ _ hq) (inv_mem_away _ _)

theorem exists_mul_pow_mem_of_mem_away {R : Subring L} {t x : L} (ht0 : t ≠ 0) (htR : t ∈ R) (hx : x ∈ away R t) :
    ∃ b ∈ R, ∃ m : ℕ, x * t ^ m = b := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨x, hx, 0, by simp⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨1, R.one_mem, 1, by simp [ht0]⟩
  | zero => exact ⟨0, R.zero_mem, 0, by simp⟩
  | one => exact ⟨1, R.one_mem, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, m, hm⟩ := hx
    obtain ⟨b, hb, n, hn⟩ := hy
    exact ⟨a * t ^ n + b * t ^ m,
      R.add_mem (R.mul_mem ha (R.pow_mem htR n)) (R.mul_mem hb (R.pow_mem htR m)), m + n,
      by rw [← hm, ← hn]; ring⟩
  | neg x _ hx =>
    obtain ⟨a, ha, m, hm⟩ := hx
    exact ⟨-a, R.neg_mem ha, m, by rw [← hm]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, m, hm⟩ := hx
    obtain ⟨b, hb, n, hn⟩ := hy
    exact ⟨a * b, R.mul_mem ha hb, m + n, by rw [← hm, ← hn]; ring⟩

private theorem away_mul_le_away_mul {R₁ R₂ : Subring L} {t s d a : L} {m n : ℕ} (hs : s ∈ R₂) (ha : a ∈ R₂) (ht0 : t ≠ 0)
    (hs0 : s ≠ 0) (h₁ : R₁ ≤ away R₂ s) (hd : s * t ^ m = d) (hta : t * s ^ n = a) :
    away R₁ (t * d) ≤ away R₂ (s * a) := by
  have ha0 : a ≠ 0 := by rw [← hta]; exact mul_ne_zero ht0 (pow_ne_zero _ hs0)
  have hsa0 : s * a ≠ 0 := mul_ne_zero hs0 ha0
  have hsi : s⁻¹ ∈ away R₂ (s * a) := inv_mem_away_of_mul_eq ha rfl hsa0
  have hai : a⁻¹ ∈ away R₂ (s * a) := inv_mem_away_of_mul_eq hs (mul_comm a s) hsa0
  have hti : t⁻¹ ∈ away R₂ (s * a) := by
    have e : t⁻¹ = s ^ n * a⁻¹ := by
      rw [← hta, mul_inv, mul_comm t⁻¹, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs0), one_mul]
    rw [e]
    exact mul_mem (pow_mem (le_away _ _ hs) n) hai
  refine away_le_of_inv_mem (fun x hx => away_le_of_inv_mem (le_away _ _) hsi (h₁ hx)) ?_
  have e : (t * d)⁻¹ = t⁻¹ ^ (m + 1) * s⁻¹ := by
    rw [← hd, mul_inv, mul_inv, inv_pow]; ring
  rw [e]
  exact mul_mem (pow_mem hti _) hsi

theorem exists_away_mul_eq_away_mul {R₁ R₂ : Subring L} {t s : L} (ht : t ∈ R₁) (hs : s ∈ R₂) (ht0 : t ≠ 0) (hs0 : s ≠ 0)
    (h₂ : R₂ ≤ away R₁ t) (h₁ : R₁ ≤ away R₂ s) :
    ∃ d ∈ R₁, ∃ a ∈ R₂, ∃ m n : ℕ, s * t ^ m = d ∧ t * s ^ n = a ∧ away R₁ (t * d) = away R₂ (s * a) := by
  obtain ⟨d, hd, m, hdm⟩ := exists_mul_pow_mem_of_mem_away ht0 ht (h₂ hs)
  obtain ⟨a, ha, n, han⟩ := exists_mul_pow_mem_of_mem_away hs0 hs (h₁ ht)
  exact ⟨d, hd, a, ha, m, n, hdm, han, le_antisymm (away_mul_le_away_mul hs ha ht0 hs0 h₁ hdm han)
    (away_mul_le_away_mul ht hd hs0 ht0 h₂ han hdm)⟩

def invMemSubmonoid (T R : Subring L) : Submonoid L where
  carrier := {x | x ∈ R ∧ x ≠ 0 ∧ x⁻¹ ∈ T}
  mul_mem' := fun ⟨ha, ha0, hai⟩ ⟨hb, hb0, hbi⟩ =>
    ⟨R.mul_mem ha hb, mul_ne_zero ha0 hb0, by rw [mul_inv]; exact T.mul_mem hai hbi⟩
  one_mem' := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact T.one_mem⟩

theorem exists_forall_mem_away_of_finset {R : Subring L} (S : Submonoid L) (hS : ∀ x ∈ S, x ∈ R ∧ x ≠ 0) (G : Finset L)
    (hG : ∀ x ∈ G, ∃ c ∈ R, ∃ b ∈ S, x * b = c) : ∃ s ∈ S, ∀ x ∈ G, x ∈ away R s := by
  classical
  choose! c hc b hb e using hG
  have hsS : ∏ x ∈ G, b x ∈ S := prod_mem fun x hx => hb x hx
  refine ⟨∏ x ∈ G, b x, hsS, fun x hx => ?_⟩
  have hbx : b x ≠ 0 := (hS _ (hb x hx)).2
  have ex : x = c x * (b x)⁻¹ := by rw [← e x hx, mul_assoc, mul_inv_cancel₀ hbx, mul_one]
  rw [ex]
  refine mul_mem (le_away _ _ (hc x hx))
    (inv_mem_away_of_mul_eq (q := ∏ y ∈ G.erase x, b y) ?_ (Finset.mul_prod_erase G b hx) (hS _ hsS).2)
  exact prod_mem fun y hy => (hS _ (hb y (Finset.mem_of_mem_erase hy))).1

theorem isLocalization_away_of_injective {R : Type v} [CommRing R] (g : R →+* L) (hg : Function.Injective g) (B : Subring L)
    (hB : ∀ x, x ∈ B ↔ ∃ a, g a = x) (f : R) (hf : g f ≠ 0) (C : Subring L) (hC : C = away B (g f))
    [Algebra R C] (halg : ∀ a, ((algebraMap R C a : C) : L) = g a) : IsLocalization.Away f C := by
  subst hC
  have hfB : g f ∈ B := (hB _).2 ⟨f, rfl⟩
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    refine IsUnit.of_mul_eq_one ⟨(g f)⁻¹ ^ n, pow_mem (inv_mem_away _ _) n⟩ (Subtype.ext ?_)
    show ((algebraMap R _ (f ^ n) : away B (g f)) : L) * (g f)⁻¹ ^ n = 1
    rw [halg, map_pow, ← mul_pow, mul_inv_cancel₀ hf, one_pow]
  · intro z
    obtain ⟨b, hb, m, e⟩ := exists_mul_pow_mem_of_mem_away hf hfB z.2
    obtain ⟨a, rfl⟩ := (hB _).1 hb
    refine ⟨⟨a, f ^ m, m, rfl⟩, Subtype.ext ?_⟩
    show (z : L) * ((algebraMap R _ (f ^ m) : away B (g f)) : L) = ((algebraMap R _ a : away B (g f)) : L)
    rw [halg, halg, map_pow]
    exact e
  · intro x y e
    refine ⟨1, ?_⟩
    have : g x = g y := by
      have h := congrArg Subtype.val e
      rwa [halg, halg] at h
    rw [hg this]

end

section
variable {O' O : Type u} [CommRing O'] [CommRing O] (κ : O' ≃+* O)

noncomputable def standardSemistableRingEquiv (r : ℕ) (π : O') : Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O' r π ≃+* Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r (κ π) :=
  Ideal.quotientEquiv _ _ (MvPolynomial.mapEquiv (Fin (r + 1)) κ) (by
    rw [Ideal.map_span, Set.image_singleton]
    simp [MvPolynomial.mapEquiv_apply, map_prod])

noncomputable def standardModelEquiv (r s : ℕ) (π : O') : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O' r 0 s π ≃+* Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r 0 s (κ π) :=
  MvPolynomial.mapEquiv _ (standardSemistableRingEquiv κ r π)

theorem standardModelEquiv_algebraMap (r s : ℕ) (π : O') (y : O') :
    standardModelEquiv κ r s π (algebraMap O' (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O' r 0 s π) y) =
      algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r 0 s (κ π)) (κ y) := by
  simp only [standardModelEquiv, standardSemistableRingEquiv, MvPolynomial.algebraMap_apply, MvPolynomial.mapEquiv_apply,
    MvPolynomial.map_C]
  congr 1
  refine (Ideal.quotientEquiv_mk _ _ _ _ (MvPolynomial.C y)).trans ?_
  rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
  rfl

end
end Desingularization.SemistableReduction.LevelIdeals.StandardModelAway
