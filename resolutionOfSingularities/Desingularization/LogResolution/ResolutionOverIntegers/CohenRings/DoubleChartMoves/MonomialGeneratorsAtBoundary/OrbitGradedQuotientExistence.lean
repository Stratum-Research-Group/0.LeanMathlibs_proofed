import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitUnitApproximation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitGrading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators DirectSum
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts (monomials)

universe u

noncomputable section

open scoped Classical

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ} {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N j : ℕ}
  {X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}

section
variable (D : NaturalChartAtPoint p F₀ N X' V R) (M₀ : ℕ) (O : OrbitNaturalData p D M₀)

theorem exists_span_lastWeightGenerators_of_mem_monomials (l : ℤ) (μ : OrbitRing D M₀) (hμ : μ ∈ monomials (orbitGenerators D M₀ O) (orbitUnit D M₀ O)) (hμl : μ ∈ orbitRingGrading D M₀ l) :
    ∃ g ∈ Ideal.span (lastWeightGenerators p D l), ∃ c, IsZeroSectionUnitAt p D c ∧ toOrbitRing D M₀ g = μ * toOrbitRing D M₀ c := by
  by_cases h0 : μ = 0
  · exact ⟨0, zero_mem _, D.G.g, O.hg, by simp [h0]⟩
  obtain ⟨a, k, rfl⟩ := hμ
  let rep : OrbitRing D M₀ → D.S₁ := fun y => if h : ∃ x ∈ O.Xs, toOrbitRing D M₀ x = y then h.choose else 0
  let a' : D.S₁ → ℕ := fun x => if rep (toOrbitRing D M₀ x) = x then a (toOrbitRing D M₀ x) else 0
  have hprod : ∏ x ∈ O.Xs, toOrbitRing D M₀ x ^ a' x = ∏ y ∈ orbitGenerators D M₀ O, y ^ a y := by
    symm
    refine Finset.prod_image' (f := fun y => y ^ a y) (fun x => toOrbitRing D M₀ x ^ a' x) ?_
    intro x hx
    have hex : ∃ x' ∈ O.Xs, toOrbitRing D M₀ x' = toOrbitRing D M₀ x := ⟨x, hx, rfl⟩
    have hr : rep (toOrbitRing D M₀ x) = hex.choose := dif_pos hex
    obtain ⟨hc1, hc2⟩ := hex.choose_spec
    rw [Finset.prod_eq_single hex.choose]
    · have : a' hex.choose = a (toOrbitRing D M₀ x) := by
        simp only [a', hc2, hr, if_true]
      simp only [this, hc2]
    · intro b hb hne
      rw [Finset.mem_filter] at hb
      have : a' b = 0 := by
        simp only [a', hb.2, hr]
        rw [if_neg (Ne.symm hne)]
      simp only [this, pow_zero]
    · intro hn; exact absurd (Finset.mem_filter.2 ⟨hc1, hc2⟩) hn
  have hk : ((k.toNat : ℕ) : ℤ) - ((-k).toNat : ℕ) = k := Int.toNat_sub_toNat_neg k
  obtain ⟨g', hg', c, hc, hJ⟩ := O.hmono a' k.toNat (-k).toNat
  have e1 := toOrbitRing_eq_zero_of_mem_truncationIdeal D M₀ hJ
  rw [map_sub, sub_eq_zero] at e1
  simp only [map_mul, map_pow, map_prod] at e1
  rw [← coe_orbitUnit D M₀ O, hprod] at e1
  set νU := orbitUnit D M₀ O with hνU_def
  set U : OrbitRing D M₀ := ((νU ^ (-(((-k).toNat : ℕ) : ℤ)) : (OrbitRing D M₀)ˣ) : OrbitRing D M₀) with hU
  have hNU : (νU : OrbitRing D M₀) ^ (-k).toNat * U = 1 := by
    rw [hU, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one]
  have hk' : ((νU ^ k : (OrbitRing D M₀)ˣ) : OrbitRing D M₀) = (νU : OrbitRing D M₀) ^ k.toNat * U := by
    conv_lhs => rw [← hk]
    rw [hU, sub_eq_add_neg, zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  have hdeg : (∏ y ∈ orbitGenerators D M₀ O, y ^ a y) * ((νU ^ k : (OrbitRing D M₀)ˣ) : OrbitRing D M₀) ∈ orbitRingGrading D M₀
      (∑ x ∈ O.Xs, (a' x : ℤ) * O.wX x (Fin.last j) + (((k.toNat : ℕ) : ℤ) - ((-k).toNat : ℕ)) * O.wν (Fin.last j)) := by
    have hF : ∀ x ∈ O.Xs, toOrbitRing D M₀ x ∈ orbitRingGrading D M₀ (O.wX x (Fin.last j)) := fun x hx => toOrbitRing_mem D M₀ (O.hXs x hx)
    have h1 := SetLike.prod_pow_mem_graded (A := orbitRingGrading D M₀) _ _ a' hF
    have h2 := units_zpow_mem_mul (orbitRingGrading D M₀) νU (orbitUnit_mem_orbitRingGrading D M₀ O) k
    rw [hk, ← hprod]
    convert SetLike.mul_mem_graded h1 h2 using 2
  have hl : l = ∑ x ∈ O.Xs, (a' x : ℤ) * O.wX x (Fin.last j) +
      (((k.toNat : ℕ) : ℤ) - ((-k).toNat : ℕ)) * O.wν (Fin.last j) := by
    by_contra hne
    exact h0 (eq_zero_of_mem_of_mem_of_ne (orbitRingGrading D M₀) hμl hdeg hne)
  refine ⟨g', ?_, c, hc, ?_⟩
  · rw [hl]; exact hg'
  · rw [hk']
    linear_combination (-(toOrbitRing D M₀ g')) * hNU + U * e1

include O in
theorem nonempty_orbitGradedQuotient : Nonempty (OrbitGradedQuotient p D M₀) :=
  ⟨{ A := OrbitRing D M₀
     𝒜 := orbitRingGrading D M₀
     q := toOrbitRing D M₀
     u := D.G.g
     hu := O.hg
     hloc := exists_toOrbitRing_eq_mul_pow D M₀
     hker := fun y hy => by
       have h0 : toOrbitRing D M₀ y ∈ (⊥ : Ideal D.S₁).map (toOrbitRing D M₀) := by rw [hy]; exact zero_mem _
       obtain ⟨e, he⟩ := exists_pow_mul_mem_sup_of_toOrbitRing_mem_map D M₀ (span_natCast_monomial_pow_le_truncationIdeal p D M₀) h0
       refine ⟨e, ?_⟩
       rw [bot_sup_eq] at he
       rw [mul_comm]; exact he
     X := orbitGenerators D M₀ O
     ν := orbitUnit D M₀ O
     d := (unitLastWeight D M₀ O).toNat
     hX := fun x hx => by
       obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
       exact ⟨_, toOrbitRing_mem D M₀ (O.hXs x₀ hx₀)⟩
     hd := by have := O.hd; unfold unitLastWeight; omega
     hν := by
       have h : ((unitLastWeight D M₀ O).toNat : ℤ) = unitLastWeight D M₀ O := Int.toNat_of_nonneg (by have := O.hd; unfold unitLastWeight; omega)
       rw [h]; exact orbitUnit_mem_orbitRingGrading D M₀ O
     hres := exists_sub_mul_orbitUnit_zpow_mem_span D M₀ O
     hEX := isZeroSectionUnitAt_of_sub_pow_mem_span D M₀ O
     hmono := exists_span_lastWeightGenerators_of_mem_monomials D M₀ O
     hread := fun w a z m ha h => by
       obtain ⟨z', hz', m', k, hk⟩ := exists_mem_homogeneous_mul_sub_mem_truncationIdeal p D ha h
       exact toOrbitRing_mem_of_pow_mul_sub_mem_truncationIdeal D M₀ hz' hk }⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitGrading
