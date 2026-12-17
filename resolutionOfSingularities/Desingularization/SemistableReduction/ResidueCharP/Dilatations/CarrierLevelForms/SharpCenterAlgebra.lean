import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ToroidalPointConditions
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {X : DilatationContext g} {P : LocalData X} {D : MonomialData X.L} {co : LogCoordChoice P} {h : X.L.FormField → X.L.FormField} {M' : ℕ} {ν : Fin D.l → Fin co.C.r → ℤ}

theorem LocalBlowupConditions.adjoinSet_dilatedMonomials_le_blowupPoint (hS : LocalBlowupConditions D co h M' ν) : adjoinSet P.centerDilatedAlgebra (Set.range fun k => normalizedMonomial D co h (D.q k)) ≤ P.R' :=
  adjoin_le (chartLocalRing_le_point hS.loc) (by rintro _ ⟨k, rfl⟩; exact (hS.s3.mem k).1)
theorem LocalBlowupConditions.isLocalSubalgebra_sharpCenterAlgebra (hS : LocalBlowupConditions D co h M' ν) : IsLocalSubalgebra (sharpCenterAlgebra D co h) := isLocalSubalgebra_centerOn (isLocalSubalgebra_point hS.loc) hS.adjoinSet_dilatedMonomials_le_blowupPoint
theorem LocalBlowupConditions.sharpCenterAlgebra_le_blowupPoint (hS : LocalBlowupConditions D co h M' ν) : sharpCenterAlgebra D co h ≤ P.R' := centerOn_le hS.adjoinSet_dilatedMonomials_le_blowupPoint
theorem LocalBlowupConditions.sharpCenterAlgebra_le_centerAlgebra (hS : LocalBlowupConditions D co h M' ν) : sharpCenterAlgebra D co h ≤ X.ξ := hS.sharpCenterAlgebra_le_blowupPoint.trans hS.loc.le
theorem centerDilatedAlgebra_le_sharpCenterAlgebra : P.centerDilatedAlgebra ≤ sharpCenterAlgebra D co h := (le_adjoin _ _).trans (le_centerOn _ _)
theorem dilatedMonomial_mem_sharpCenterAlgebra (k : Fin D.l) : normalizedMonomial D co h (D.q k) ∈ sharpCenterAlgebra D co h := le_centerOn _ _ (subset_adjoin _ _ ⟨k, rfl⟩)
theorem LocalBlowupConditions.isResidueMap_centerAlgebra (hS : LocalBlowupConditions D co h M' ν) : IsResidueMap X.L X.ξ X.ρ := hS.hyp.res

theorem LocalBlowupConditions.exists_mem_residueImage_isLiftOf (hS : LocalBlowupConditions D co h M' ν) {f : X.L.FormField} (hf : f ∈ sharpCenterAlgebra D co h) : ∃ z ∈ P.residueImage, X.IsLiftOf f z := by
  obtain ⟨c, hc, hn⟩ := hS.s3.res f hf
  have hl := lift_residue (chartLocalRing_le_genericPoint hS.loc hc)
  have h0 := (lift_zero_iff_mem_nonunitsIn hS.isResidueMap_centerAlgebra).2 hn
  have := lift_add h0 hl
  rw [sub_add_cancel, zero_add] at this
  exact ⟨_, (mem_residueImage_iff_exists_lift hS.isResidueMap_centerAlgebra).2 ⟨c, hc, hl⟩, this⟩

theorem LocalBlowupConditions.exists_mem_isLiftOf_of_mem_residueImage (hS : LocalBlowupConditions D co h M' ν) {z : X.K'} (hz : z ∈ P.residueImage) : ∃ b ∈ sharpCenterAlgebra D co h, X.IsLiftOf b z := by
  obtain ⟨b, hb, hl⟩ := (mem_residueImage_iff_exists_lift hS.isResidueMap_centerAlgebra).1 hz
  exact ⟨b, centerDilatedAlgebra_le_sharpCenterAlgebra hb, hl⟩

theorem LocalBlowupConditions.mem_nonunitsIn_of_mem_nonunitsIn_centerAlgebra (hS : LocalBlowupConditions D co h M' ν) {f : X.L.FormField} (hf : f ∈ sharpCenterAlgebra D co h) (hn : f ∈ nonunitsIn X.ξ) : f ∈ nonunitsIn (sharpCenterAlgebra D co h) :=
  mem_nonunitsIn_of_le hS.sharpCenterAlgebra_le_centerAlgebra hf hn

theorem LocalBlowupConditions.isUnitIn_of_isLiftOf_isUnit (hS : LocalBlowupConditions D co h M' ν) {f : X.L.FormField} {z : X.K'} (hf : f ∈ sharpCenterAlgebra D co h) (hl : X.IsLiftOf f z) (hz : Desingularization.LogRegularModels.IsUnitIn P.residueImage z) : IsUnitIn (sharpCenterAlgebra D co h) f := by
  obtain ⟨w, hw, hwl⟩ := hS.exists_mem_isLiftOf_of_mem_residueImage hz.2.2
  have h1 := lift_sub lift_one (lift_mul hl hwl)
  rw [mul_inv_cancel₀ hz.2.1, sub_self] at h1
  have hn := (lift_zero_iff_mem_nonunitsIn hS.isResidueMap_centerAlgebra).1 h1
  have hfw : f * w ∈ sharpCenterAlgebra D co h := mul_mem hf hw
  rcases hS.isLocalSubalgebra_sharpCenterAlgebra (f * w) hfw with hu | hu
  · exact IsUnitIn.of_mul_left hu hf hw
  · exact absurd (IsUnitIn.mono hS.sharpCenterAlgebra_le_centerAlgebra hu) hn.2

theorem LocalBlowupConditions.mem_nonunitsIn_of_isLiftOf (hS : LocalBlowupConditions D co h M' ν) {f : X.L.FormField} {z : X.K'} (hf : f ∈ sharpCenterAlgebra D co h) (hl : X.IsLiftOf f z) (hz : z ∈ Desingularization.LogRegularModels.nonUnits P.residueImage) : f ∈ nonunitsIn (sharpCenterAlgebra D co h) := by
  refine ⟨hf, fun hu => hz.2 ⟨hz.1, ?_, ?_⟩⟩
  · exact lift_ne_zero_of_isUnitIn hS.isResidueMap_centerAlgebra hl (IsUnitIn.mono hS.sharpCenterAlgebra_le_centerAlgebra hu)
  · have hz0 := lift_ne_zero_of_isUnitIn hS.isResidueMap_centerAlgebra hl (IsUnitIn.mono hS.sharpCenterAlgebra_le_centerAlgebra hu)
    obtain ⟨z', hz', hl'⟩ := hS.exists_mem_residueImage_isLiftOf hu.2.2
    rw [lift_unique (lift_inv hS.isResidueMap_centerAlgebra hl hz0) hl']
    exact hz'

theorem LocalBlowupConditions.boundaryCoords_mem (hS : LocalBlowupConditions D co h M' ν) (i : Fin co.C.r) : co.e i ∈ sharpCenterAlgebra D co h := by
  obtain ⟨M₁, s1⟩ := hS.s1
  exact centerDilatedAlgebra_le_sharpCenterAlgebra (chartAlgebra_le_chartLocalRing (s1.e_lift i).1)
theorem LocalBlowupConditions.regularCoords_mem (hS : LocalBlowupConditions D co h M' ν) (i : Fin co.C.c) : co.y i ∈ sharpCenterAlgebra D co h := by
  obtain ⟨M₁, s1⟩ := hS.s1
  exact centerDilatedAlgebra_le_sharpCenterAlgebra (chartAlgebra_le_chartLocalRing (s1.y_lift i).1)
theorem LocalBlowupConditions.residualCoords_mem (hS : LocalBlowupConditions D co h M' ν) (i : Fin co.C.d) : co.W i ∈ sharpCenterAlgebra D co h := by
  obtain ⟨M₁, s1⟩ := hS.s1
  exact centerDilatedAlgebra_le_sharpCenterAlgebra (chartAlgebra_le_chartLocalRing (s1.W_lift i).1)
theorem LocalBlowupConditions.isLiftOf_boundaryCoords (hS : LocalBlowupConditions D co h M' ν) (i : Fin co.C.r) : X.IsLiftOf (co.e i) (co.C.e i : X.K') := by
  obtain ⟨M₁, s1⟩ := hS.s1
  exact (s1.e_lift i).2
theorem LocalBlowupConditions.isLiftOf_regularCoords (hS : LocalBlowupConditions D co h M' ν) (i : Fin co.C.c) : X.IsLiftOf (co.y i) (co.C.y i) := by
  obtain ⟨M₁, s1⟩ := hS.s1
  exact (s1.y_lift i).2
theorem LocalBlowupConditions.isLiftOf_residualCoords (hS : LocalBlowupConditions D co h M' ν) (i : Fin co.C.d) : X.IsLiftOf (co.W i) (co.C.W i) := by
  obtain ⟨M₁, s1⟩ := hS.s1
  exact (s1.W_lift i).2
theorem LocalBlowupConditions.mem_logCoord_cone_iff_nonneg (hS : LocalBlowupConditions D co h M' ν) : ∀ a, a ∈ co.C.Q ↔ ∀ i, 0 ≤ a i := by
  obtain ⟨M₁, s1⟩ := hS.s1
  exact s1.snc

theorem mul_mem_span {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {V : Set K} {a x : K} (ha : a ∈ R)
    (hx : x ∈ span R V) : a * x ∈ span R V := Submodule.smul_mem _ (⟨a, ha⟩ : R) hx
theorem add_mem_span {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {V : Set K} {x y : K}
    (hx : x ∈ span R V) (hy : y ∈ span R V) : x + y ∈ span R V := Submodule.add_mem _ hx hy
theorem mem_span_of_mem {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {V : Set K} {x : K}
    (hx : x ∈ V) : x ∈ span R V := Submodule.subset_span hx
theorem mem_of_mem_span_of_subset_subalgebra {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {V : Set K} (hV : V ⊆ R) {x : K}
    (hx : x ∈ span R V) : x ∈ R := by
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun x hx => hV hx) (zero_mem _) (fun _ _ _ _ => add_mem) (fun a x _ hx => ?_) hx
  exact mul_mem a.2 hx

theorem LocalBlowupConditions.maximalIdealGenerators_subset (hS : LocalBlowupConditions D co h M' ν) : maximalIdealGenerators D co h ⊆ sharpCenterAlgebra D co h := by
  rintro _ ((⟨k, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact dilatedMonomial_mem_sharpCenterAlgebra k
  · exact hS.boundaryCoords_mem i
  · exact hS.regularCoords_mem i

theorem LocalBlowupConditions.exists_mem_span_isLiftOf_monomial (hS : LocalBlowupConditions D co h M' ν) {a : Fin co.C.r → ℤ} (ha : ∀ i, 0 ≤ a i) (h0 : a ≠ 0) :
    ∃ f ∈ span (sharpCenterAlgebra D co h) (maximalIdealGenerators D co h), X.IsLiftOf f ((∏ i, co.C.e i ^ a i : X.K'ˣ) : X.K') := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i, a i ≠ 0 := by
    by_contra hc
    exact h0 (funext fun i => by by_contra hi; exact hc ⟨i, hi⟩)
  refine ⟨∏ i, co.e i ^ (a i).toNat, ?_, ?_⟩
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    obtain ⟨n, hn⟩ : ∃ n, (a i0).toNat = n + 1 := ⟨(a i0).toNat - 1, by have := ha i0; omega⟩
    rw [hn, pow_succ, mul_right_comm]
    exact mul_mem_span (mul_mem (pow_mem (hS.boundaryCoords_mem i0) _) (Subalgebra.prod_mem _ fun i _ => pow_mem (hS.boundaryCoords_mem i) _))
      (mem_span_of_mem (Or.inl (Or.inr ⟨i0, rfl⟩)))
  · have : ((∏ i, co.C.e i ^ a i : X.K'ˣ) : X.K') = ∏ i, (co.C.e i : X.K') ^ (a i).toNat := by
      rw [Units.coe_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast, Int.toNat_of_nonneg (ha i)]
    rw [this]
    exact lift_prod _ fun i _ => lift_pow (hS.isLiftOf_boundaryCoords i) _

theorem LocalBlowupConditions.exists_mem_span_isLiftOf_of_nonunit (hS : LocalBlowupConditions D co h M' ν) {z : X.K'} (hz : z ∈ Desingularization.LogRegularModels.nonUnits P.residueImage) : ∃ f ∈ span (sharpCenterAlgebra D co h) (maximalIdealGenerators D co h), X.IsLiftOf f z := by
  rw [co.C.maxl] at hz
  refine Submodule.span_induction (p := fun z _ => ∃ f ∈ span (sharpCenterAlgebra D co h) (maximalIdealGenerators D co h), X.IsLiftOf f z) ?_ ?_ ?_ ?_ hz
  · rintro z (⟨a, ha, h0, rfl⟩ | ⟨i, rfl⟩)
    · exact hS.exists_mem_span_isLiftOf_monomial ((hS.mem_logCoord_cone_iff_nonneg a).1 ha) h0
    · exact ⟨co.y i, mem_span_of_mem (Or.inr ⟨i, rfl⟩), hS.isLiftOf_regularCoords i⟩
  · exact ⟨0, Submodule.zero_mem _, (lift_zero_iff_mem_nonunitsIn hS.isResidueMap_centerAlgebra).2 ⟨zero_mem _, fun hu => hu.2.1 rfl⟩⟩
  · rintro z z' _ _ ⟨f, hf, hl⟩ ⟨f', hf', hl'⟩
    exact ⟨f + f', add_mem_span hf hf', lift_add hl hl'⟩
  · rintro t z _ ⟨f, hf, hl⟩
    obtain ⟨b, hb, hbl⟩ := hS.exists_mem_isLiftOf_of_mem_residueImage t.2
    exact ⟨b * f, mul_mem_span hb hf, lift_mul hbl hl⟩

theorem maximalIdealGenerated (g : RankOneBase kk) : MaximalIdealGenerated g := by
  intro X D P co h M' ν hS
  constructor
  · rintro _ ((⟨k, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hS.mem_nonunitsIn_of_mem_nonunitsIn_centerAlgebra (dilatedMonomial_mem_sharpCenterAlgebra k) (hS.s3.mem k).2
    · refine hS.mem_nonunitsIn_of_isLiftOf (hS.boundaryCoords_mem i) (hS.isLiftOf_boundaryCoords i) ?_
      rw [co.C.maxl]
      refine Submodule.subset_span (Or.inl ⟨Pi.single i 1, (hS.mem_logCoord_cone_iff_nonneg _).2 fun j => ?_, ?_, ?_⟩)
      · by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      · intro h0
        have := congrFun h0 i
        simp at this
      · classical
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    · refine hS.mem_nonunitsIn_of_isLiftOf (hS.regularCoords_mem i) (hS.isLiftOf_regularCoords i) ?_
      rw [co.C.maxl]
      exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  · intro f hf
    obtain ⟨z, hz, hl⟩ := hS.exists_mem_residueImage_isLiftOf hf.1
    have hzn : z ∈ Desingularization.LogRegularModels.nonUnits P.residueImage := ⟨hz, fun hu => hf.2 (hS.isUnitIn_of_isLiftOf_isUnit hf.1 hl hu)⟩
    obtain ⟨f', hf', hl'⟩ := hS.exists_mem_span_isLiftOf_of_nonunit hzn
    have hd := lift_sub hl hl'
    rw [sub_self] at hd
    have hPs : f - f' ∈ sharpNonUnits D co h := ⟨sub_mem hf.1 (mem_of_mem_span_of_subset_subalgebra hS.maximalIdealGenerators_subset hf'), (lift_zero_iff_mem_nonunitsIn hS.isResidueMap_centerAlgebra).1 hd⟩
    rw [hS.spannedByNormalizedMonomials] at hPs
    have h2 : f - f' ∈ span (sharpCenterAlgebra D co h) (maximalIdealGenerators D co h) :=
      Submodule.span_mono (fun x hx => Or.inl (Or.inl hx)) hPs
    have := add_mem_span h2 hf'
    rwa [sub_add_cancel] at this

theorem LocalBlowupConditions.aeval_mem_and_isLiftOf (hS : LocalBlowupConditions D co h M' ν) {σ : Type} (x : σ → X.L.FormField) (xb : σ → X.K') (hx : ∀ o, x o ∈ sharpCenterAlgebra D co h ∧ X.IsLiftOf (x o) (xb o))
    (q : MvPolynomial σ X.L.valuation.integer) :
    MvPolynomial.aeval x q ∈ sharpCenterAlgebra D co h ∧ X.IsLiftOf (MvPolynomial.aeval x q) (MvPolynomial.aeval xb (MvPolynomial.map X.L.toDiscreteSubfieldOver.residueMap q)) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C]
    exact ⟨Subalgebra.algebraMap_mem _ c, lift_algebraMap hS.isResidueMap_centerAlgebra c⟩
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    exact ⟨add_mem hp.1 hq.1, lift_add hp.2 hq.2⟩
  | mul_X p o hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.aeval_X]
    exact ⟨mul_mem hp.1 (hx o).1, lift_mul hp.2 (hx o).2⟩

theorem residueSeparable (g : RankOneBase kk) : ResidueSeparable g := by
  intro X D P co h M' ν hS f hf
  obtain ⟨z, hz, hl⟩ := hS.exists_mem_residueImage_isLiftOf hf
  obtain ⟨qb, hq1, hq2⟩ := co.C.sep z hz
  obtain ⟨q0, rfl⟩ := MvPolynomial.map_surjective _ (DiscreteSubfield.residueMap_surjective X.L.toDiscreteSubfieldOver) qb
  have hx : ∀ o : Option (Fin co.C.d), (Option.elim o f co.W) ∈ sharpCenterAlgebra D co h ∧ X.IsLiftOf (Option.elim o f co.W) (Option.elim o z co.C.W) := by
    rintro (_ | i)
    · exact ⟨hf, hl⟩
    · exact ⟨hS.residualCoords_mem i, hS.isLiftOf_residualCoords i⟩
  refine ⟨MvPolynomial.map (algebraMap X.L.valuation.integer X.L.E) q0, fun n => ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_map]; exact (q0.coeff n).2
  · rw [MvPolynomial.aeval_map_algebraMap]
    obtain ⟨h1, h2⟩ := hS.aeval_mem_and_isLiftOf _ _ hx q0
    exact hS.mem_nonunitsIn_of_isLiftOf h1 h2 hq1
  · rw [MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap]
    obtain ⟨h1, h2⟩ := hS.aeval_mem_and_isLiftOf _ _ hx (MvPolynomial.pderiv none q0)
    rw [← MvPolynomial.pderiv_map] at h2
    exact hS.isUnitIn_of_isLiftOf_isUnit h1 h2 hq2

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
