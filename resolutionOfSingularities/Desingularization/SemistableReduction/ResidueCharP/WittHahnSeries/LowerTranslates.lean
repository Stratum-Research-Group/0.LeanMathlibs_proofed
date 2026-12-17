import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ReductionArithmetic

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem coeff_mul_of_coeff_zero_below : CoeffMulOfCoeffZeroBelow.{u} := by
  intro p _ e he R _ _ _ _ x y g g' hx hy
  have gx : ∀ i ∈ (teichmullerSeries x).support, g ≤ i := fun i hi => by
    by_contra hc
    exact hi (coeff_teichmullerSeries_eq_zero (hx i (not_le.1 hc)))
  have gy : ∀ i ∈ (teichmullerSeries y).support, g' ≤ i := fun i hi => by
    by_contra hc
    exact hi (coeff_teichmullerSeries_eq_zero (hy i (not_le.1 hc)))
  have hlow : ∀ h < g + g', (teichmullerSeries x * teichmullerSeries y).coeff h = 0 := by
    intro h hh
    by_contra hc
    obtain ⟨i, hi, j, hj, rfl⟩ := Set.mem_add.1 (HahnSeries.support_mul_subset hc)
    have h1 := gx i hi
    have h2 := gy j hj
    linarith
  have hat : (teichmullerSeries x * teichmullerSeries y).coeff (g + g') = (teichmullerSeries x).coeff g * (teichmullerSeries y).coeff g' := by
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_single (g, g')
    · intro b hb hne
      have hb' : b.1 ∈ (teichmullerSeries x).support ∧ b.2 ∈ (teichmullerSeries y).support ∧ b.1 + b.2 = g + g' := by
        simpa using hb
      exfalso
      apply hne
      have h1 := gx _ hb'.1
      have h2 := gy _ hb'.2.1
      have h3 := hb'.2.2
      exact Prod.ext (by show b.1 = g; linarith) (by show b.2 = g'; linarith)
    · intro hn
      by_contra hc
      apply hn
      have h1 : (teichmullerSeries x).coeff g ≠ 0 := left_ne_zero_of_mul hc
      have h2 : (teichmullerSeries y).coeff g' ≠ 0 := right_ne_zero_of_mul hc
      simpa using And.intro h1 h2
  have h := coeff_reduce_of_coeff_below_eq_zero he _ (g + g') hlow
  rw [← mul_eq_reduce, hat, coeff_teichmullerSeries, coeff_teichmullerSeries, wittVector_coeff_zero_mul, WittVector.teichmuller_coeff_zero,
    WittVector.teichmuller_coeff_zero] at h
  exact h

theorem support_add_neg_mul_subset : SupportAddNegMulSubset.{u} := by
  intro p _ e he R _ _ _ _ x y
  refine ⟨fun g hg => ?_, fun g hg => ?_, fun g hg => ?_⟩
  · rw [add_eq_reduce x y] at hg
    obtain ⟨h, hh, n, hn⟩ := supportReduceSubset p e he R _ g hg
    refine ⟨h, ?_, n, hn⟩
    rcases HahnSeries.support_add_subset _ _ hh with h1 | h1
    · exact Or.inl (mem_support_of_mem_support_teichmullerSeries h1)
    · exact Or.inr (mem_support_of_mem_support_teichmullerSeries h1)
  · rw [neg_eq_reduce x] at hg
    obtain ⟨h, hh, n, hn⟩ := supportReduceSubset p e he R _ g hg
    exact ⟨h, mem_support_of_mem_support_teichmullerSeries (HahnSeries.support_neg_subset _ hh), n, hn⟩
  · rw [mul_eq_reduce x y] at hg
    obtain ⟨h, hh, n, hn⟩ := supportReduceSubset p e he R _ g hg
    obtain ⟨i, hi, j, hj, rfl⟩ := Set.mem_add.1 (HahnSeries.support_mul_subset hh)
    exact ⟨i, mem_support_of_mem_support_teichmullerSeries hi, j, mem_support_of_mem_support_teichmullerSeries hj, n, hn⟩

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {R : Type u} [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]

def lowerTranslates (e g : ℝ) : Set ℝ := {t | ∃ n : ℕ, t = g - n * e}

theorem mem_lowerTranslates {e g t : ℝ} : t ∈ lowerTranslates e g ↔ ∃ n : ℕ, t = g - n * e := Iff.rfl

theorem add_coeff_eq_zero_of_lowerTranslates (he : 0 < e) (u v : TeichmullerSeries p e R) (g : ℝ) (hu : ∀ n : ℕ, u.coeff (g - n * e) = 0)
    (hv : ∀ n : ℕ, v.coeff (g - n * e) = 0) (n : ℕ) : (u + v).coeff (g - n * e) = 0 := by
  by_contra hc
  obtain ⟨h, hh, m, hm⟩ := (support_add_neg_mul_subset p e he R u v).1 _ hc
  have hhT : h = g - ((n + m : ℕ) : ℝ) * e := by push_cast; linarith
  rcases hh with h1 | h1
  · exact h1 (by rw [hhT]; exact hu _)
  · exact h1 (by rw [hhT]; exact hv _)

theorem coeff_add_of_coeff_lowerTranslates_eq_zero (he : 0 < e) (a z : TeichmullerSeries p e R) (g : ℝ)
    (hz : ∀ n : ℕ, z.coeff (g - n * e) = 0) :
    (a + z).coeff g = a.coeff g := by
  have hw : ∀ t ∈ lowerTranslates e g, (restrictSupport a (lowerTranslates e g)ᶜ + z).coeff t = 0 := by
    rintro t ⟨n, rfl⟩
    exact add_coeff_eq_zero_of_lowerTranslates he _ _ g
      (fun m => coeff_restrictSupport_of_not_mem a (T := (lowerTranslates e g)ᶜ) (fun hc => hc (mem_lowerTranslates.2 ⟨m, rfl⟩))) hz n
  have hgT : g ∈ lowerTranslates e g := mem_lowerTranslates.2 ⟨0, by simp⟩
  calc (a + z).coeff g = (restrictSupport a (lowerTranslates e g) + (restrictSupport a (lowerTranslates e g)ᶜ + z)).coeff g := by
        rw [← add_assoc, restrictSupport_add_compl]
    _ = (restrictSupport a (lowerTranslates e g)).coeff g + (restrictSupport a (lowerTranslates e g)ᶜ + z).coeff g :=
        coeff_add_of_disjoint _ _ (fun t => by
          by_cases ht : t ∈ lowerTranslates e g
          · exact Or.inr (hw t ht)
          · exact Or.inl (coeff_restrictSupport_of_not_mem a ht)) g
    _ = a.coeff g := by rw [hw g hgT, add_zero, coeff_restrictSupport_of_mem a hgT]

theorem coeff_add_eq_coeff_add_restrictSupport (he : 0 < e) (x y : TeichmullerSeries p e R) (g : ℝ) :
    (x + y).coeff g = (restrictSupport x (lowerTranslates e g) + restrictSupport y (lowerTranslates e g)).coeff g := by
  have hs : x + y = (restrictSupport x (lowerTranslates e g) + restrictSupport y (lowerTranslates e g)) +
      (restrictSupport x (lowerTranslates e g)ᶜ + restrictSupport y (lowerTranslates e g)ᶜ) := by
    rw [add_add_add_comm, restrictSupport_add_compl, restrictSupport_add_compl]
  rw [hs]
  exact coeff_add_of_coeff_lowerTranslates_eq_zero he _ _ g (add_coeff_eq_zero_of_lowerTranslates he _ _ g
    (fun m => coeff_restrictSupport_of_not_mem x (fun hc => hc (mem_lowerTranslates.2 ⟨m, rfl⟩)))
    (fun m => coeff_restrictSupport_of_not_mem y (fun hc => hc (mem_lowerTranslates.2 ⟨m, rfl⟩))))

theorem restrictSupport_lowerTranslates_congr (x x' : TeichmullerSeries p e R) (g : ℝ)
    (h : ∀ n : ℕ, x.coeff (g - n * e) = x'.coeff (g - n * e)) :
    restrictSupport x (lowerTranslates e g) = restrictSupport x' (lowerTranslates e g) := ext fun t => by
  by_cases ht : t ∈ lowerTranslates e g
  · rw [coeff_restrictSupport_of_mem x ht, coeff_restrictSupport_of_mem x' ht]
    obtain ⟨n, rfl⟩ := ht
    exact h n
  · rw [coeff_restrictSupport_of_not_mem x ht, coeff_restrictSupport_of_not_mem x' ht]

theorem toHahnSeries_ne_zero {x : TeichmullerSeries p e R} (hx : x ≠ 0) : x.toH ≠ 0 := fun h => hx (ext fun g => by
  rw [zero_coeff_eq_zero]
  show x.toH.coeff g = 0
  rw [h, HahnSeries.coeff_zero])

theorem leadingCoeff_ne_zero_of_ne_zero {x : TeichmullerSeries p e R} (hx : x ≠ 0) : x.leadingCoeff ≠ 0 := fun h =>
  toHahnSeries_ne_zero hx (HahnSeries.coeff_order_eq_zero.1 h)

theorem coeff_eq_zero_of_real_lt_order {x : TeichmullerSeries p e R} {h : ℝ} (hh : h < x.order) : x.coeff h = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order hh

theorem ne_zero_and_order_eq_of_coeff {z : TeichmullerSeries p e R} {g : ℝ} (hlow : ∀ h < g, z.coeff h = 0) (hg : z.coeff g ≠ 0) :
    z ≠ 0 ∧ z.order = g := by
  have hz : z ≠ 0 := fun h => hg (by rw [h, zero_coeff_eq_zero])
  exact ⟨hz, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hg)
    ((HahnSeries.le_order_iff_forall (toHahnSeries_ne_zero hz)).2 hlow)⟩

end

theorem coeff_add_depends_on_shifted_coeffs : CoeffAddDependsOnShiftedCoeffs.{u} := by
  intro p _ e he R _ _ _ _ x y x' y' g hx hy
  rw [coeff_add_eq_coeff_add_restrictSupport he x y g, coeff_add_eq_coeff_add_restrictSupport he x' y' g, restrictSupport_lowerTranslates_congr x x' g hx,
    restrictSupport_lowerTranslates_congr y y' g hy]

theorem order_leadingCoeff_mul_add_of_isDomain : OrderLeadingCoeffMulAddOfIsDomain.{u} := by
  intro p _ e he R _ _ _ _ _ x y hx hy
  have hm := coeff_mul_of_coeff_zero_below p e he R x y x.order y.order (fun h hh => coeff_eq_zero_of_real_lt_order hh)
    (fun h hh => coeff_eq_zero_of_real_lt_order hh)
  have hne : (x * y).coeff (x.order + y.order) ≠ 0 := by
    rw [hm.2]
    exact mul_ne_zero (leadingCoeff_ne_zero_of_ne_zero hx) (leadingCoeff_ne_zero_of_ne_zero hy)
  obtain ⟨h1, h2⟩ := ne_zero_and_order_eq_of_coeff hm.1 hne
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · show (x * y).coeff (x * y).order = _
    rw [h2, hm.2]
    rfl
  · intro hs
    by_contra hc
    have ha := coeffAddOfCoeffZeroBelow p e he R x y (min x.order y.order)
      (fun h hh => coeff_eq_zero_of_real_lt_order (lt_of_lt_of_le hh (min_le_left _ _)))
      (fun h hh => coeff_eq_zero_of_real_lt_order (lt_of_lt_of_le hh (min_le_right _ _)))
    exact leadingCoeff_ne_zero_of_ne_zero hs (ha.1 _ (not_le.1 hc))
  · intro ho hl
    have ha := coeffAddOfCoeffZeroBelow p e he R x y x.order (fun h hh => coeff_eq_zero_of_real_lt_order hh)
      (fun h hh => coeff_eq_zero_of_real_lt_order (ho ▸ hh))
    have hyl : y.coeff x.order = y.leadingCoeff := by unfold leadingCoeff; rw [ho]
    have hs : (x + y).coeff x.order = x.leadingCoeff + y.leadingCoeff := by rw [ha.2, hyl]; rfl
    obtain ⟨h3, h4⟩ := ne_zero_and_order_eq_of_coeff ha.1 (by rw [hs]; exact hl)
    refine ⟨h3, h4, ?_⟩
    show (x + y).coeff (x + y).order = _
    rw [h4, hs]

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
