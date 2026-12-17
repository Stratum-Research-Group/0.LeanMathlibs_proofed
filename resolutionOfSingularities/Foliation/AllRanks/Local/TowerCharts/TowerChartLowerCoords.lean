import Foliation.AllRanks.Local.TowerCharts.TowerChartMonomials

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations RuleLists GradedData TowerCharts Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

def IsLowerTowerCoordIndex (S : StrictHenselianSetting k Ω E) (q : S.extendedTower.Index) : S.CoordIndex → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr q') => q'.1.val < q.1.val

def IsLowerTowerCoordIndexAt (S : StrictHenselianSetting k Ω E) (p : Fin (Fintype.card (TowerCoordIdx S))) (i : S.CoordIndex) : Prop :=
  match towerCoordIdxOfFin S p with
  | .inl q => IsLowerTowerCoordIndex S q i
  | .inr _ => False

noncomputable def numLowerTowerLifts (S : StrictHenselianSetting k Ω E) (p : Fin (Fintype.card (TowerCoordIdx S))) : ℕ := Nat.card {i // IsLowerTowerCoordIndexAt S p i}

noncomputable def lowerTowerLift (S : StrictHenselianSetting k Ω E) (p : Fin (Fintype.card (TowerCoordIdx S))) : Fin (numLowerTowerLifts S p) → E :=
  fun n => S.residueCoordLift ((Finite.equivFin {i // IsLowerTowerCoordIndexAt S p i}).symm n).1

variable {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}
  {D : Statement.RationalCharts.UniformizationData k Ω E}

theorem mem_lowerTowerSet_iff (q : S.extendedTower.Index) {w : Ω} : w ∈ lowerTowerSet S q ↔ ∃ i, IsLowerTowerCoordIndex S q i ∧ S.residueCoord i = w := by
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨q', hq', rfl⟩)
    · exact ⟨.inl i, trivial, rfl⟩
    · exact ⟨.inr (.inl j), trivial, rfl⟩
    · exact ⟨.inr (.inr q'), hq', rfl⟩
  · rintro ⟨i | j | q', hi, rfl⟩
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr ⟨q', hi, rfl⟩

theorem isLowerTowerCoordIndexAt_iff {p : Fin (Fintype.card (TowerCoordIdx S))} {q : S.extendedTower.Index} (hq : towerCoordIdxOfFin S p = .inl q) (i : S.CoordIndex) :
    IsLowerTowerCoordIndexAt S p i ↔ IsLowerTowerCoordIndex S q i := by
  unfold IsLowerTowerCoordIndexAt; rw [hq]

theorem residueCoordLift_mem_K (hS : S.IsStandardRings) (q : S.CoordIndex) : S.residueCoordLift q ∈ S.functionField := by
  obtain ⟨a, b, -, -, he⟩ := hS.residueCoordLift_fraction q
  rw [he]; exact div_mem (hS.affineRing_le a.2) (hS.affineRing_le b.2)

theorem lowerTowerSet_subset_Ka (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (q : S.extendedTower.Index) : lowerTowerSet S q ⊆ algClosureInCompletion S.residueField := by
  intro w hw
  obtain ⟨i, -, rfl⟩ := (mem_lowerTowerSet_iff q).1 hw
  exact Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_residueField (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueCoord_mem_residueField_of_isStandardRings hS h1 i)

theorem algebraicIndependent_lowerTowerSet (hS : S.IsStandardRings) (q : S.extendedTower.Index) : AlgebraicIndependent k ((↑) : lowerTowerSet S q → Ω) := by
  refine ((algebraicIndependent_residueCoord_of_isStdRg hS).comp (Subtype.val : {i // IsLowerTowerCoordIndex S q i} → S.CoordIndex)
    Subtype.val_injective).to_subtype_range' ?_
  ext w
  rw [mem_lowerTowerSet_iff]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩

theorem range_lowerTowerLift (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {p : Fin (Fintype.card (TowerCoordIdx S))} {q : S.extendedTower.Index}
    (hq : towerCoordIdxOfFin S p = .inl q) : Set.range (lowerTowerLift S p) = S.residueEvalInv '' lowerTowerSet S q := by
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    have hi := ((Finite.equivFin {i // IsLowerTowerCoordIndexAt S p i}).symm n).2
    rw [isLowerTowerCoordIndexAt_iff hq] at hi
    exact ⟨_, (mem_lowerTowerSet_iff q).2 ⟨_, hi, rfl⟩, Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_residueCoord_of_isStandardRings hS h1 _⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (mem_lowerTowerSet_iff q).1 hw
    refine ⟨Finite.equivFin {i // IsLowerTowerCoordIndexAt S p i} ⟨i, (isLowerTowerCoordIndexAt_iff hq i).2 hi⟩, ?_⟩
    simp only [lowerTowerLift, Equiv.symm_apply_apply]
    exact (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_residueCoord_of_isStandardRings hS h1 i).symm

theorem algebraicIndependent_lowerTowerLift (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (p : Fin (Fintype.card (TowerCoordIdx S))) :
    AlgebraicIndependent k (lowerTowerLift S p) :=
  (CodimOne.CurvesInputs.residueCoordLift_algebraicIndependent hS h1).comp _
    (Subtype.val_injective.comp (Finite.equivFin {i // IsLowerTowerCoordIndexAt S p i}).symm.injective)

noncomputable def adjoinLowerTowerSetEquiv (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {p : Fin (Fintype.card (TowerCoordIdx S))} {q : S.extendedTower.Index}
    (hq : towerCoordIdxOfFin S p = .inl q) : Algebra.adjoin k (lowerTowerSet S q) ≃+* Algebra.adjoin k (Set.range (lowerTowerLift S p)) :=
  (adjoinEquiv_up hS h1 (lowerTowerSet_subset_Ka hS h1 q)).trans
    (Subalgebra.equivOfEq _ _ (by rw [range_lowerTowerLift hS h1 hq])).toRingEquiv

theorem coe_adjoinLowerTowerSetEquiv (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {p : Fin (Fintype.card (TowerCoordIdx S))} {q : S.extendedTower.Index}
    (hq : towerCoordIdxOfFin S p = .inl q) (z : Algebra.adjoin k (lowerTowerSet S q)) :
    ((adjoinLowerTowerSetEquiv hS h1 hq z : Algebra.adjoin k (Set.range (lowerTowerLift S p))) : E) = S.residueEvalInv z := rfl

theorem aeval_mem_Ka_of_subset (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {s : Set Ω} (hs : s ⊆ algClosureInCompletion S.residueField)
    (Q : Polynomial (Algebra.adjoin k s)) {x : Ω} (hx : x ∈ algClosureInCompletion S.residueField) : aeval x Q ∈ algClosureInCompletion S.residueField := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (up_mem_adjoin_image hS h1 hs _ (Q.coeff i).2).1 (pow_mem hx i)

theorem exists_up_conj_eq_root_map (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {p : Fin (Fintype.card (TowerCoordIdx S))} {q : S.extendedTower.Index}
    (hq : towerCoordIdxOfFin S p = .inl q) (Q : Polynomial (Algebra.adjoin k (lowerTowerSet S q))) (hQ : Irreducible Q)
    (hQa : aeval (c.center q) Q = 0) {a' : E}
    (ha' : a' ∈ ((Q.map (adjoinLowerTowerSetEquiv hS h1 hq).toRingHom).map (algebraMap (Algebra.adjoin k (Set.range (lowerTowerLift S p))) E)).roots) :
    S.residueEval a' ∈ conjugates (S.lowerTowerField q.1.val) (c.center q) ∧ S.residueEvalInv (S.residueEval a') = a' ∧ S.residueEval a' ∈ algClosureInCompletion S.residueField := by
  obtain ⟨hne, hroot⟩ := Polynomial.mem_roots'.1 ha'
  have hPp0 : Q.map (adjoinLowerTowerSetEquiv hS h1 hq).toRingHom ≠ 0 := fun h => hne (by rw [h, Polynomial.map_zero])
  have haeval : aeval a' (Q.map (adjoinLowerTowerSetEquiv hS h1 hq).toRingHom) = 0 := by
    rw [aeval_def, ← eval_map]; exact hroot
  have hle : ∀ z ∈ Algebra.adjoin k (Set.range (lowerTowerLift S p)), z ∈ Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureIntermediateField h1 := by
    intro z hz
    have hsub : Algebra.adjoin k (Set.range (lowerTowerLift S p)) ≤ (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureIntermediateField h1).toSubalgebra := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨n, rfl⟩
      exact (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosureIntermediateField_iff h1).2
        (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosure_of_mem_liftField_of_isStandardRings hS h1 (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueCoordLift_mem_liftField _))
    exact hsub hz
  let φ : Algebra.adjoin k (Set.range (lowerTowerLift S p)) →+* Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureIntermediateField h1 :=
    { toFun := fun z => ⟨z.1, hle z.1 z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun x y h =>
    Subtype.ext (congrArg (fun z : Foliation.Curves.LocalToGlobal.StrictHenselianSetting.liftFieldAlgClosureIntermediateField h1 => (z : E)) h)
  have hFTa : a' ∈ S.liftFieldAlgClosure := by
    refine Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_liftFieldAlgClosure_of_aeval_eq_zero_of_isStandardRings hS h1 (p := (Q.map (adjoinLowerTowerSetEquiv hS h1 hq).toRingHom).map φ)
      ((Polynomial.map_ne_zero_iff hφ).2 hPp0) ?_
    rw [aeval_def, eval₂_map]
    exact haeval
  have hβK : S.residueEval a' ∈ algClosureInCompletion S.residueField := hS.residueEval_mem a' hFTa.1
  have hup : S.residueEvalInv (S.residueEval a') = a' := up_ev_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg h1 hS hFTa
  have hQβ : aeval (S.residueEval a') Q = 0 := by
    have h2 := aeval_map_up hS h1 (lowerTowerSet_subset_Ka hS h1 q) (adjoinLowerTowerSetEquiv hS h1 hq).toRingHom (fun z => rfl) Q hβK
    rw [hup, haeval] at h2
    have hm := aeval_mem_Ka_of_subset hS h1 (lowerTowerSet_subset_Ka hS h1 q) Q hβK
    rw [← CodimOne.CurvesInputs.ev_up_of_coefficientFieldLifts h1 hm, ← h2, CodimOne.CurvesInputs.ev_zero_of_isStdRg hS]
  obtain ⟨hmp0, hmpβ⟩ := aeval_minpoly_eq_zero_of_irreducible (lowerTowerSet S q) (algebraicIndependent_lowerTowerSet hS q) Q hQ hQa hQβ
  refine ⟨?_, hup, hβK⟩
  show S.residueEval a' ∈ (minpoly (IntermediateField.adjoin k (lowerTowerSet S q)) (c.center q)).rootSet Ω
  letI : Algebra (IntermediateField.adjoin k (lowerTowerSet S q)) Ω :=
    (IntermediateField.adjoin k (lowerTowerSet S q)).toAlgebra
  letI : Module.IsTorsionFree (IntermediateField.adjoin k (lowerTowerSet S q)) Ω :=
    DivisionSemiring.to_moduleIsTorsionFree
  exact (Polynomial.mem_rootSet).2 ⟨hmp0, hmpβ⟩

theorem laurentMonomial_eq_X_of_eq_sum (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) {eps : S.chartScaledHenselization c M →ₐ[k] Ω} {mp : ℕ}
    {qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ} {nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ}
    {rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ} {je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ}
    {e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E}
    {P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))}
    {γ : ℝ} (n : Fin S.frame.valueRank → ℤ) (hn : γ = ∑ j, n j • c.exponent j) :
    (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).laurentMonomial n = S.liftedMonomial γ := by
  have hF := hS.frame_standard.2
  show ∏ j, ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c j) : S.chartScaledHenselization c M) : E) ^ n j = S.liftedMonomial γ
  simp_rw [coe_toSubalgebraOrZero_chartMonomialCoord (c := c) (M := M) hS hP hc]
  rw [← up_prod_zpow hS hP.b2L1 Finset.univ (fun j => c.monomial j) n
      (fun j => CodimOne.CurvesInputs.chart_coord_mem_Ka_of_chartRingsRegularHenselisation_of_isStdRg hS hP.c1L7 hc (.inl j)), ← xpow_sum_zsmul_gam hF hc.isBaseChart, ← hn]
  rfl

end Foliation.AllRanks.Local.TowerCharts
