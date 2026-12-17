import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CarryingPolytope
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {X : DilatationContext g} {P : LocalData X}

section
variable {co : LogCoordChoice P}

theorem monomial_zero (co : LogCoordChoice P) : co.monomial 0 = 1 := by simp [LogCoordChoice.monomial]

theorem monomial_add (he : ∀ i, co.e i ≠ 0) (w w' : Fin co.C.r → ℤ) : co.monomial (w + w') = co.monomial w * co.monomial w' := by
  simp only [LogCoordChoice.monomial, Pi.add_apply, zpow_add₀ (he _), Finset.prod_mul_distrib]

theorem monomial_single (co : LogCoordChoice P) (i : Fin co.C.r) : co.monomial (Pi.single i 1) = co.e i := by
  classical
  rw [LogCoordChoice.monomial, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, zpow_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zpow_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem monomial_mem_of_nonneg {T : Subalgebra X.L.valuation.integer X.L.FormField} (hT : ∀ i, co.e i ∈ T) {w : Fin co.C.r → ℤ} (hw : ∀ i, 0 ≤ w i) : co.monomial w ∈ T := by
  refine prod_mem fun i _ => ?_
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hw i)
  rw [hn, zpow_natCast]
  exact pow_mem (hT i) n
end

section
variable {D : MonomialData X.L} {co : LogCoordChoice P} {h : X.L.FormField → X.L.FormField} {M' : ℕ} {ν : Fin D.l → Fin co.C.r → ℤ}

theorem normalizedMonomial_eq_levelMonomial_mul (D : MonomialData X.L) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) (q : ℤ × (Fin D.r → ℤ)) :
    normalizedMonomial D co h q = levelMonomial D h q * co.monomial (fun i => -weightShift D co q i) := rfl

theorem normalizedMonomial_zero (D : MonomialData X.L) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) : normalizedMonomial D co h 0 = 1 := by
  rw [normalizedMonomial_eq_levelMonomial_mul, levelMonomial, laurentMonomial_zero_exponent, one_mul]
  have : (fun i => -weightShift D co 0 i) = (0 : Fin co.C.r → ℤ) := by funext i; simp [weightShift]
  rw [this, monomial_zero]

theorem normalizedMonomial_add (hS : LocalBlowupConditions D co h M' ν) (q q' : ℤ × (Fin D.r → ℤ)) : normalizedMonomial D co h (q + q') = normalizedMonomial D co h q * normalizedMonomial D co h q' := by
  rw [normalizedMonomial_eq_levelMonomial_mul, normalizedMonomial_eq_levelMonomial_mul, normalizedMonomial_eq_levelMonomial_mul, levelMonomial, levelMonomial, levelMonomial, laurentMonomial_add_of_ne_zero (LocalBlowupConditions.uniformizerForm_ne_zero X) hS.latticeGenerator_ne_zero]
  have : (fun i => -weightShift D co (q + q') i) = (fun i => -weightShift D co q i) + fun i => -weightShift D co q' i := by
    funext i; rw [Pi.add_apply, shiftWeight_add]; ring
  rw [this, monomial_add hS.boundaryCoords_ne_zero]
  ring

theorem normalizedMonomial_mem_of_mem_closure (hS : LocalBlowupConditions D co h M' ν) {T : Subalgebra X.L.valuation.integer X.L.FormField} (hT : ∀ k, normalizedMonomial D co h (D.q k) ∈ T) {q : ℤ × (Fin D.r → ℤ)}
    (hq : q ∈ AddSubmonoid.closure (Set.range D.q)) : normalizedMonomial D co h q ∈ T := by
  induction hq using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hT k
  | zero => rw [normalizedMonomial_zero]; exact one_mem _
  | add x y _ _ hx hy => rw [normalizedMonomial_add hS]; exact mul_mem hx hy

theorem monomialTerm_eq_normalizedMonomial_mul (hS : LocalBlowupConditions D co h M' ν) (ε : Fin (D.r + co.C.r) → X.L.FormFieldˣ) (hε : ∀ i, (ε i : X.L.FormField) = toricCoords D co h i) (u : X.L.E) (n : ℤ)
    (a : Fin (D.r + co.C.r) → ℤ) :
    monomialTerm ε (u * X.L.subfieldUniformizer ^ n, a) = algebraMap X.L.E X.L.FormField u *
      (normalizedMonomial D co h (projFirstCoords D co (n, a)) * co.monomial fun i => a (Fin.natAdd _ i) + weightShift D co (projFirstCoords D co (n, a)) i) := by
  have h1 : ((∏ i, ε i ^ a i : X.L.FormFieldˣ) : X.L.FormField) = (∏ i, latticeGenerator D h i ^ a (Fin.castAdd _ i)) * co.monomial fun i => a (Fin.natAdd _ i) := by
    rw [Units.coe_prod, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Units.val_zpow_eq_zpow_val, hε, toricCoords, Fin.append_left]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Units.val_zpow_eq_zpow_val, hε, toricCoords, Fin.append_right]
  have h2 : (fun i => a (Fin.natAdd D.r i) + weightShift D co (projFirstCoords D co (n, a)) i) = (fun i => a (Fin.natAdd D.r i)) + fun i => weightShift D co (projFirstCoords D co (n, a)) i := rfl
  have h3 : co.monomial (fun i => -weightShift D co (projFirstCoords D co (n, a)) i) * co.monomial (fun i => weightShift D co (projFirstCoords D co (n, a)) i) = 1 := by
    rw [← monomial_add hS.boundaryCoords_ne_zero]
    have : ((fun i => -weightShift D co (projFirstCoords D co (n, a)) i) + fun i => weightShift D co (projFirstCoords D co (n, a)) i) = (0 : Fin co.C.r → ℤ) := by
      funext i; simp
    rw [this, monomial_zero]
  have h4 : levelMonomial D h (projFirstCoords D co (n, a)) = X.L.uniformizerForm ^ n * ∏ i, latticeGenerator D h i ^ a (Fin.castAdd _ i) := rfl
  rw [monomialTerm, h1, h2, monomial_add hS.boundaryCoords_ne_zero, normalizedMonomial_eq_levelMonomial_mul, h4, map_mul, map_zpow₀]
  show algebraMap X.L.E X.L.FormField u * X.L.uniformizerForm ^ n * _ = _
  calc _ = algebraMap X.L.E X.L.FormField u * (X.L.uniformizerForm ^ n * (∏ i, latticeGenerator D h i ^ a (Fin.castAdd _ i))) * (co.monomial fun i => a (Fin.natAdd _ i)) * 1 := by ring
    _ = _ := by rw [← h3]; ring

theorem logChartAlgebra_le (hS : LocalBlowupConditions D co h M' ν) {m : ℕ} (t : Fin m → Fin (D.r + co.C.r) → g.Ebˣ) (ε : Fin (D.r + co.C.r) → X.L.FormFieldˣ) (ht : PolytopeCarriesMonoid D co t)
    (hε : ∀ i, (ε i : X.L.FormField) = toricCoords D co h i) {T : Subalgebra X.L.valuation.integer X.L.FormField} (h1 : ∀ k, normalizedMonomial D co h (D.q k) ∈ T) (h2 : ∀ i, co.e i ∈ T)
    (h3 : ∀ i, Fin.append co.y co.W i ∈ T) : logChartAlgebra X.L t ε (Fin.append co.y co.W) ≤ T := by
  refine LogChartsNearGoodPoints.monoidTermAlgebra_le _ _ _ _ T (fun q hq => ?_) h3 (fun i => i.elim0)
  by_cases hq0 : q.1 = 0
  · have h0 : monomialTerm ε q = 0 := by simp [monomialTerm, hq0]
    rw [h0]; exact zero_mem _
  obtain ⟨u, n, hu, hc⟩ := exists_unit_mul_uniformizer_zpow X.L.toDiscreteSubfieldOver q.1 hq0
  have hq' : q = (u * X.L.subfieldUniformizer ^ n, q.2) := Prod.ext hc rfl
  rw [hq'] at hq ⊢
  obtain ⟨k1, k2⟩ := (mem_sharpCone_iff D co).1 ((ht u n q.2 hu).1 hq)
  rw [monomialTerm_eq_normalizedMonomial_mul hS ε hε]
  exact mul_mem (T.algebraMap_mem (⟨u, hu.le⟩ : X.L.valuation.integer)) (mul_mem (normalizedMonomial_mem_of_mem_closure hS h1 (hS.ok.gen _ k1)) (monomial_mem_of_nonneg h2 k2))

theorem normalizedMonomial_mul_monomial_mem_logChartAlgebra (hS : LocalBlowupConditions D co h M' ν) {m : ℕ} (t : Fin m → Fin (D.r + co.C.r) → g.Ebˣ) (ε : Fin (D.r + co.C.r) → X.L.FormFieldˣ) (ht : PolytopeCarriesMonoid D co t)
    (hε : ∀ i, (ε i : X.L.FormField) = toricCoords D co h i) (q : ℤ × (Fin D.r → ℤ)) (w : Fin co.C.r → ℤ) (hq : D.monomial q ∈ X.ξ) (hw : ∀ i, 0 ≤ w i) :
    normalizedMonomial D co h q * co.monomial w ∈ logChartAlgebra X.L t ε (Fin.append co.y co.W) := by
  set p := exponentShiftHom D co (q, w) with hp
  have hpr : projFirstCoords D co (p.1, p.2) = q := latticeProj_latticeShear D co (q, w)
  have hnat : (fun i => p.2 (Fin.natAdd _ i) + weightShift D co (projFirstCoords D co (p.1, p.2)) i) = w := by
    funext i
    rw [hpr, hp, latticeShear_snd_natAdd]
    show w i - weightShift D co q i + weightShift D co q i = w i
    ring
  have hQ : (p.1, p.2) ∈ sharpMonoid D co := by
    rw [mem_sharpCone_iff, hpr]
    refine ⟨hq, fun i => ?_⟩
    have h5 := congrFun hnat i
    rw [hpr] at h5
    calc 0 ≤ w i := hw i
      _ = _ := h5.symm
  have hmem := (ht 1 p.1 p.2 (map_one _)).2 hQ
  have hterm := monomialTerm_eq_normalizedMonomial_mul hS ε hε 1 p.1 p.2
  rw [hnat, hpr, map_one] at hterm
  have hterm' : normalizedMonomial D co h q * co.monomial w = monomialTerm ε (1 * X.L.subfieldUniformizer ^ p.1, p.2) := by rw [hterm, one_mul]
  rw [hterm']
  exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hmem, rfl⟩))
end

theorem polytopeAlgebraLe (g : RankOneBase kk) : PolytopeAlgebraLe g := by
  intro X D P co h M' ν hS m t ε ht hε
  obtain ⟨M₁, s1⟩ := hS.s1
  have hB1 : P.centerDilatedAlgebra ≤ sharpCenterAlgebra D co h := (le_adjoin _ _).trans (le_centerOn _ _)
  have hA' : P.unitFractionAlgebra ≤ sharpCenterAlgebra D co h := chartAlgebra_le_chartLocalRing.trans hB1
  have m1 : ∀ k, normalizedMonomial D co h (D.q k) ∈ logChartAlgebra X.L t ε (Fin.append co.y co.W) := by
    intro k
    have := normalizedMonomial_mul_monomial_mem_logChartAlgebra hS t ε ht hε (D.q k) 0 (hS.ok.mem k) (fun _ => le_rfl)
    rwa [monomial_zero, mul_one] at this
  have m2 : ∀ i, co.e i ∈ logChartAlgebra X.L t ε (Fin.append co.y co.W) := by
    classical
    intro i
    have := normalizedMonomial_mul_monomial_mem_logChartAlgebra hS t ε ht hε 0 (Pi.single i 1) (by rw [MonomialData.monomial, laurentMonomial_zero_exponent]; exact one_mem _) (fun j => by
      rw [Pi.single_apply]; split_ifs <;> simp)
    rwa [normalizedMonomial_zero, one_mul, monomial_single] at this
  have m3 : ∀ i, Fin.append co.y co.W i ∈ logChartAlgebra X.L t ε (Fin.append co.y co.W) := fun i =>
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  refine ⟨logChartAlgebra_le hS t ε ht hε (fun k => le_centerOn _ _ (subset_adjoin _ _ ⟨k, rfl⟩)) (fun i => hA' (s1.e_lift i).1) (fun i => ?_), ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hA' (s1.y_lift i).1
    · rw [Fin.append_right]; exact hA' (s1.W_lift i).1
  · refine Subalgebra.fg_def.2 ⟨Set.range (fun k => normalizedMonomial D co h (D.q k)) ∪ Set.range co.e ∪ Set.range (Fin.append co.y co.W),
      ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _), le_antisymm ?_ ?_⟩
    · refine Algebra.adjoin_le ?_
      rintro x ((⟨k, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact m1 k
      · exact m2 i
      · exact m3 i
    · exact logChartAlgebra_le hS t ε ht hε (fun k => Algebra.subset_adjoin (Or.inl (Or.inl ⟨k, rfl⟩))) (fun i => Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
        (fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  · rintro x ((⟨k, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact m1 k
    · exact m2 i
    · have := m3 (Fin.castAdd _ i)
      rwa [Fin.append_left] at this

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
