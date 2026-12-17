import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleHorizontalCut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ChartSpecDescent
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.IdealDefinedOverForm
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FormFieldTranscendence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RankOneBaseAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LocallyGeneratedIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HomogeneousAwayCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.CoherentHorizontalClosure
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem numVertices_eq_zero_of_one_mem {R : Subalgebra vk.integer K} {πR : Set K} (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) (h1 : (1 : K) ∈ πR) : C.m = 0 := by
  by_contra hm
  obtain ⟨ϖ, h0, hlt, hrad⟩ := C.bdry
  have hR1 : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R πR := ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
  rw [hrad] at hR1
  obtain ⟨n, hn⟩ := hR1.2
  rw [one_pow] at hn
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  rw [Subalgebra.smul_def, smul_eq_mul] at ha
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap k K ϖ) :=
    ⟨R.algebraMap_mem (⟨ϖ, hlt.le⟩ : vk.integer), (map_ne_zero _).2 h0, by rw [← eq_inv_of_mul_eq_one_left ha]; exact a.2⟩
  have hv0 : vk ϖ ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have hq : algebraMap k K ϖ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
    rw [C.maxl]
    refine Submodule.subset_span (Or.inl ⟨(ϖ, 0), ?_, h0, fun hmem => ?_, ?_⟩)
    · simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid, Set.mem_setOf_eq]
      intro s
      simpa using hlt.le
    · simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid, Set.mem_setOf_eq] at hmem
      have h2 := hmem ⟨0, Nat.pos_of_ne_zero hm⟩
      simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀] at h2
      have : (1 : ℝ≥0) ≤ vk ϖ := by
        calc (1 : ℝ≥0) = vk ϖ * (vk ϖ)⁻¹ := (mul_inv_cancel₀ hv0).symm
          _ ≤ vk ϖ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = vk ϖ := mul_one _
      exact absurd hlt (not_lt.2 this)
    · simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]
  exact hq.2 hU

theorem exists_basicOpen_span_eq_of_span_eq (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A)
    {S T : Set K} (hS : S.Finite) (hT : T.Finite) (hST : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T) :
    ∃ u ∈ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R u ∧ ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' u → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' T := by
  classical
  have hloc := (hB.spec_iff.1 hR).2
  have h1 : ∀ x ∈ S, ∃ β ∈ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R β ∧ β * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T := fun x hx =>
    (hB.span_loc hloc).1 (hST ▸ Submodule.subset_span hx)
  have h2 : ∀ x ∈ T, ∃ β ∈ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R β ∧ β * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A S := fun x hx =>
    (hB.span_loc hloc).1 (hST.symm ▸ Submodule.subset_span hx)
  choose! β hβA hβU hβS using h1
  choose! β' hβ'A hβ'U hβ'S using h2
  have hfin : ((fun x => (β x)⁻¹) '' S ∪ (fun x => (β' x)⁻¹) '' T).Finite := (hS.image _).union (hT.image _)
  have hsub : ((fun x => (β x)⁻¹) '' S ∪ (fun x => (β' x)⁻¹) '' T) ⊆ (R : Set K) := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact (hβU x hx).2.2
    · exact (hβ'U x hx).2.2
  obtain ⟨u, huA, huR, hu⟩ := hB.spread hR hfin hsub
  refine ⟨u, huA, huR, fun R' hR' hu' => ?_⟩
  have hAR' : A ≤ R' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.le_of_mem_spec hB hR'
  have hle : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A u ≤ R' := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact hAR' hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hu'.2.2
  have key : ∀ (S T : Set K) (γ : K → K), (∀ x ∈ S, (γ x)⁻¹ ∈ R' ∧ γ x ≠ 0 ∧ γ x * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T) →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' T := by
    intro S T γ hγ z hz
    refine (Submodule.span_le.2 (fun x hx => ?_)) hz
    obtain ⟨hi, h0, hm⟩ := hγ x hx
    have hm' : γ x * x ∈ Submodule.span R' T := FormSpace.mem_span_of_le_of_mem_span hAR' T hm
    have := Submodule.smul_mem _ (⟨(γ x)⁻¹, hi⟩ : R') hm'
    rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel_left₀ h0] at this
  exact Set.Subset.antisymm
    (key S T β fun x hx => ⟨hle (hu (Or.inl ⟨x, hx, rfl⟩)), (hβU x hx).2.1, hβS x hx⟩)
    (key T S β' fun x hx => ⟨hle (hu (Or.inr ⟨x, hx, rfl⟩)), (hβ'U x hx).2.1, hβ'S x hx⟩)

end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {j : ℕ}

theorem boundaryConstant_ne_zero_and_valuation_lt_one (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) : F.ϖ ≠ 0 ∧ g.vE F.ϖ < 1 := by
  have h := F.nrm
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, map_zero, NNReal.coe_zero] at h
    exact (Real.exp_pos (-1)).ne' h.symm
  · have : ((g.vE F.ϖ : ℝ≥0) : ℝ) < 1 := by rw [h]; exact Real.exp_lt_one_iff.2 (by norm_num)
    exact_mod_cast this

theorem one_mem_boundaryIdeal_iff_inv_mem (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) {R : Subalgebra g.vE.integer K} (hR : R ∈ F.X) :
    (1 : K) ∈ F.π R ↔ (algebraMap g.Eb K F.ϖ)⁻¹ ∈ R := by
  rw [F.const R hR]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    rw [Subalgebra.smul_def, smul_eq_mul] at ha
    rw [← eq_inv_of_mul_eq_one_left ha]; exact a.2
  · intro h
    have e : (1 : K) = (⟨_, h⟩ : R) • algebraMap g.Eb K F.ϖ := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact (inv_mul_cancel₀ ((map_ne_zero _).2 (boundaryConstant_ne_zero_and_valuation_lt_one F).1)).symm
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem isUnitIn_boundaryConstant_of_one_mem_boundaryIdeal (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) {R : Subalgebra g.vE.integer K} (hR : R ∈ F.X) (h1 : (1 : K) ∈ F.π R) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K F.ϖ) :=
  ⟨R.algebraMap_mem (⟨F.ϖ, (boundaryConstant_ne_zero_and_valuation_lt_one F).2.le⟩ : g.vE.integer), (map_ne_zero _).2 (boundaryConstant_ne_zero_and_valuation_lt_one F).1, (one_mem_boundaryIdeal_iff_inv_mem F hR).1 h1⟩

theorem inv_mem_of_isUnitIn_of_valuation_lt_one {R : Subalgebra g.vE.integer K} {a : g.Eb} (ha0 : a ≠ 0) (hav : g.vE a < 1) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K a))
    {c : g.Eb} (hc : c ≠ 0) : (algebraMap g.Eb K c)⁻¹ ∈ R := by
  have hv0 : 0 < g.vE c := by rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 hc
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hv0 hav
  have hz : g.vE (a ^ N / c) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one hv0]; exact hN.le
  have e : (algebraMap g.Eb K c)⁻¹ = algebraMap g.Eb K (a ^ N / c) * ((algebraMap g.Eb K a)⁻¹) ^ N := by
    rw [map_div₀, map_pow, inv_pow, div_eq_mul_inv, mul_comm (algebraMap g.Eb K a ^ N), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ ((map_ne_zero _).2 ha0)), mul_one]
  rw [e]
  exact R.mul_mem (R.algebraMap_mem (⟨_, hz⟩ : g.vE.integer)) (R.pow_mem hU.2.2 N)

end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def IsEtaleCutChart (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (A₃ : Subalgebra g.vE.integer A.K) : Prop :=
  ∃ (c' d : ℕ) (y : Fin c' → A.K) (W : Fin d → A.K) (b : Fin c ↪ Fin c') (a₀ : g.Eb × (Fin 0 → ℤ)),
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart A.F.π A₃ (Fin.elim0 : Fin 0 → A.Kˣ) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (Fin.elim0 : Fin 0 → Fin 0 → g.Ebˣ)) y W a₀ ∧
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₃ ⊆ A.variety ∧ (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₃, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Set.range fun l => y (b l))) ∧
    ∀ l, y (b l) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ

theorem exists_isEtaleCutChart_mem_spec (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint g.vE) (hCl : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsCoherentClosureOfHorizontal g.vE) (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ)
    (hξ : ξ ∈ A.variety) (hne : ξ ≠ ⊤) (h1 : (1 : A.K) ∈ A.F.π ξ)
    (hcut : ∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ R 0 c)
    (R : Subalgebra g.vE.integer A.K) (hR : R ∈ A.variety) (hle : R ≤ ξ) (hR1 : (1 : A.K) ∈ A.F.π R) :
    ∃ A₃, IsEtaleCutChart A ξ c A₃ ∧ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₃ := by
  classical
  have hB := NormalizedBlowupCharts.specLocalization_rankOneBase g
  have hV := NormalizedBlowupCharts.varietyProperties_rankOneBase g
  obtain ⟨affineChart, hA0, hRA0, hA0X⟩ := hV.pt A.F.var hR
  obtain ⟨C, b, -, hr, hcl⟩ := hcut R hR hle hR1
  have hm := numVertices_eq_zero_of_one_mem C hR1
  obtain ⟨S, hSf, hSA, -, hSgen⟩ := hCl A.K A.variety ξ A.F.var hξ hne ⟨A.F.ϖ, A.F.nrm, isUnitIn_boundaryConstant_of_one_mem_boundaryIdeal A.F hξ h1⟩ affineChart hA0 hA0X
  have hcl' : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Set.range fun l => C.y (b l)) := by
    rw [hcl]
    have : IsEmpty (Fin C.r) := by rw [hr]; infer_instance
    rw [Set.range_eq_empty, Set.empty_union]
  obtain ⟨u, huA, huR, hu⟩ := exists_basicOpen_span_eq_of_span_eq hB hRA0 hSf (Set.finite_range _) ((hSgen R hRA0).symm.trans hcl')
  have hu0 : u ≠ 0 := huR.2.1
  have hA2 := (hB.away_chart hA0 huA hu0)
  have hRA2 : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away affineChart u) := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.mem_spec_away_iff hB hA0 huA hu0).2 ⟨hRA0, huR⟩
  have hA2X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away affineChart u) ⊆ A.variety := fun R' h => hA0X ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.mem_spec_away_iff hB hA0 huA hu0).1 h).1
  obtain ⟨P, hPf, hPA, -, hPgen⟩ := A.F.idl _ hA2.1 hA2X
  obtain ⟨s, hsA, hsR, a₀, hLC⟩ := hGC A.K A.F.π _ R hA2.1 hRA2 ⟨P, hPf, hPA, hPgen⟩ C
  have hs0 : s ≠ 0 := hsR.2.1
  have hsp3 : ∀ R', R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away affineChart u) s) → R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec affineChart ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' u := fun R' h =>
    (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.mem_spec_away_iff hB hA0 huA hu0).1 ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.mem_spec_away_iff hB hA2.1 hsA hs0).1 h).1
  have hyN : ∀ l, C.y (b l) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := fun l => by
    have : C.y (b l) ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R := by rw [hcl']; exact Submodule.subset_span ⟨l, rfl⟩
    exact this.2 hle
  have hclA3 : ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away affineChart u) s),
      Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' (Set.range fun l => C.y (b l)) := fun R' h => by
    rw [hSgen R' (hsp3 R' h).1]; exact hu R' (hsp3 R' h).1 (hsp3 R' h).2
  have hA3X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away affineChart u) s) ⊆ A.variety := fun R' h => hA0X (hsp3 R' h).1
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away affineChart u) s, ?_, (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.mem_spec_away_iff hB hA2.1 hsA hs0).2 ⟨hRA2, hsR⟩⟩
  clear hcut hcl hcl' hu hSgen
  revert b hr hm hLC hyN hclA3
  obtain ⟨r, c', d, m, e, t, y, W, -, -, -, -, -, -, -⟩ := C
  intro b hr hm hLC hyN hclA3
  dsimp only at hr hm b hLC hyN hclA3
  subst hr hm
  obtain rfl : e = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : t = Fin.elim0 := funext fun i => i.elim0
  exact ⟨c', d, y, W, b, a₀, hLC, hA3X, hclA3, hyN⟩

theorem spec_subset_variety_and_isAffineChart_of_isEtaleCutChart {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} {A₃ : Subalgebra g.vE.integer A.K} (h : IsEtaleCutChart A ξ c A₃) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₃ ⊆ A.variety ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A₃ ∧ ∀ a : g.Eb, algebraMap g.Eb A.K a ∈ A₃ := by
  obtain ⟨c', d, y, W, b, a₀, hLC, hX, -, -⟩ := h
  obtain ⟨hle, -⟩ := hLC.2.2.1
  refine ⟨hX, hLC.1, fun a => hle (Algebra.subset_adjoin (Or.inl (Or.inl ⟨(a, 0), ?_, ?_⟩)))⟩
  · simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid, Set.mem_setOf_eq]
    intro s; exact s.elim0
  · simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]

end
end Desingularization.SemistableReduction.LevelIdeals
