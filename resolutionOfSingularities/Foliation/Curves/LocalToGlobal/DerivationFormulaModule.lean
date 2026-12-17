import Foliation.Curves.LocalToGlobal.DerivationFormulaLifts

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation ChartDerivationExponent StrictHenselianSetting HenselisationDerivation

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace DerivationFormula

section Lam
variable {R : Subalgebra k E} {bd : Set E}

theorem add_mem_logDerivations {V W : Derivation k E E} (hV : V ∈ logDerivations R bd) (hW : W ∈ logDerivations R bd) : V + W ∈ logDerivations R bd := by
  refine ⟨fun s hs => ?_, fun x hx => ?_⟩
  · rw [Derivation.add_apply]; exact R.add_mem (hV.1 s hs) (hW.1 s hs)
  · obtain ⟨g, hg, he⟩ := hV.2 x hx
    obtain ⟨g', hg', he'⟩ := hW.2 x hx
    exact ⟨g + g', R.add_mem hg hg', by rw [Derivation.add_apply, he, he', mul_add]⟩

theorem zero_mem_logDerivations : (0 : Derivation k E E) ∈ logDerivations R bd :=
  ⟨fun s _ => by simp, fun x _ => ⟨0, R.zero_mem, by simp⟩⟩

theorem smul_mem_logDerivations {g : E} (hg : g ∈ R) {V : Derivation k E E} (hV : V ∈ logDerivations R bd) : g • V ∈ logDerivations R bd := by
  refine ⟨fun s hs => ?_, fun x hx => ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul]; exact R.mul_mem hg (hV.1 s hs)
  · obtain ⟨g', hg', he⟩ := hV.2 x hx
    exact ⟨g * g', R.mul_mem hg hg', by rw [Derivation.smul_apply, smul_eq_mul, he]; ring⟩

theorem sum_mem_logDerivations {ι : Type*} (s : Finset ι) (f : ι → Derivation k E E) (hf : ∀ i ∈ s, f i ∈ logDerivations R bd) :
    ∑ i ∈ s, f i ∈ logDerivations R bd := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DerivationFormula.zero_mem_logDerivations
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact DerivationFormula.add_mem_logDerivations (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem derivation_mem_of_generators_of_isHenselizationAt {C : Set E} {P : Set E} (hH : IsHenselizationAt (Algebra.adjoin k C) R P) (hCR : C ⊆ R)
    (W : Derivation k E E) (hW : ∀ x ∈ C, W x ∈ R) : ∀ s ∈ R, W s ∈ R := by
  have hadj : Algebra.adjoin k C ≤ R := Algebra.adjoin_le hCR
  refine derivation_mem_of_isHenselizationAt hH W fun s hs => ?_
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact hW x hx
  | algebraMap r => rw [Derivation.map_algebraMap]; exact R.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact R.add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact R.add_mem (R.mul_mem (hadj hx') hy) (R.mul_mem (hadj hy') hx)

end Lam

theorem subset_henselizationIn (O : Subalgebra k E) (P C : Set E) : C ⊆ henselizationIn O P C := fun _ hx =>
  Algebra.mem_sInf.2 fun _ hH => hH.2.1 hx

variable {S : StrictHenselianSetting k Ω E}

theorem chartRing_subset_R (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : S.chartRing c ⊆ S.chartScaledHenselization c M := fun _ hx =>
  DerivationFormula.subset_henselizationIn _ _ _ (Or.inl hx)

theorem omega_mem_R (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (i : Fin S.dim) : S.scaledParam M i ∈ S.chartScaledHenselization c M :=
  DerivationFormula.subset_henselizationIn _ _ _ (Or.inr ⟨i, rfl⟩)

section Gens
variable (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hD5 : ChartScaledHenselizationIsRegular S)
include hS hL1 hDer h7 hD5

variable {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hMG : ∀ i, M i ∈ divisibleValueGroup S.residueField)
  (hML : ∀ i, M i ∈ c.lattice)
include hc hMG hML

theorem isHenselizationAt_R : IsHenselizationAt (Algebra.adjoin k (S.chartRing c ∪ Set.range (S.scaledParam M))) (S.chartScaledHenselization c M) S.positiveValuationSet :=
  (hD5 c hc M fun i => ⟨hMG i, hML i⟩).2.1

theorem derivation_mem_R (W : Derivation k E E) (hRT : ∀ x ∈ S.chartRing c, W x ∈ S.chartScaledHenselization c M)
    (hω : ∀ j, W (S.scaledParam M j) ∈ S.chartScaledHenselization c M) : ∀ s ∈ S.chartScaledHenselization c M, W s ∈ S.chartScaledHenselization c M := by
  refine derivation_mem_of_generators_of_isHenselizationAt (isHenselizationAt_R hS hL1 hDer h7 hD5 hc hMG hML)
    (Set.union_subset (DerivationFormula.chartRing_subset_R c M) (by rintro _ ⟨j, rfl⟩; exact DerivationFormula.omega_mem_R c M j)) W ?_
  rintro x (hx | ⟨j, rfl⟩)
  · exact hRT x hx
  · exact hω j

theorem chartMonomialCoord_mem_chartRing (i : Fin S.frame.valueRank) : S.chartMonomialCoord c i ∈ S.chartRing c := by
  have h0 : c.monomial i ∈ c.stageRing 0 := Local.Derivations.subset_henselizationIn _ (Or.inr ⟨i, rfl⟩)
  exact DerivationFormula.up_mem_chartRing hS hL1 h7 hc (TowerChart.R_monotone c (Nat.zero_le _) h0)

theorem mem_liftFieldAlgClosure_of_mem_chartRing {x : E} (hx : x ∈ S.chartRing c) : x ∈ S.liftFieldAlgClosure := hx.1

theorem scaledParamDerivation_mem_chartLogDerivations (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)) : S.scaledParamDerivation M l ∈ S.chartLogDerivations c M := by
  refine ⟨derivation_mem_R hS hL1 hDer h7 hD5 hc hMG hML _ (fun x hx => ?_) (fun j => ?_), ?_⟩
  · rw [scaledParamDerivation_eq_zero_of_mem_liftFieldAlgClosure hS hL1 hDer hMG l (mem_liftFieldAlgClosure_of_mem_chartRing hS hL1 hDer h7 hD5 hc hMG hML hx)]; exact (S.chartScaledHenselization c M).zero_mem
  · rw [(DerivationFormula.scaledParamDerivation_spec hS hL1 hDer hMG l).2 j]; split_ifs
    · exact (S.chartScaledHenselization c M).one_mem
    · exact (S.chartScaledHenselization c M).zero_mem
  · rintro x (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨0, (S.chartScaledHenselization c M).zero_mem, by
        rw [scaledParamDerivation_eq_zero_of_mem_liftFieldAlgClosure hS hL1 hDer hMG l (mem_liftFieldAlgClosure_of_mem_chartRing hS hL1 hDer h7 hD5 hc hMG hML
          (chartMonomialCoord_mem_chartRing hS hL1 hDer h7 hD5 hc hMG hML i)), mul_zero]⟩
    · refine ⟨0, (S.chartScaledHenselization c M).zero_mem, ?_⟩
      rw [(DerivationFormula.scaledParamDerivation_spec hS hL1 hDer hMG l).2 i, if_neg (fun h => by subst h; omega), mul_zero]

theorem omega_smul_scaledParamDerivation_mem_chartLogDerivations (i : Fin S.dim) (hi : (i : ℕ) < S.numRoots) : S.scaledParam M i • S.scaledParamDerivation M i ∈ S.chartLogDerivations c M := by
  have hD : ∀ s ∈ S.chartScaledHenselization c M, S.scaledParamDerivation M i s ∈ S.chartScaledHenselization c M := by
    refine derivation_mem_R hS hL1 hDer h7 hD5 hc hMG hML _ (fun x hx => ?_) (fun j => ?_)
    · rw [scaledParamDerivation_eq_zero_of_mem_liftFieldAlgClosure hS hL1 hDer hMG i (mem_liftFieldAlgClosure_of_mem_chartRing hS hL1 hDer h7 hD5 hc hMG hML hx)]; exact (S.chartScaledHenselization c M).zero_mem
    · rw [(DerivationFormula.scaledParamDerivation_spec hS hL1 hDer hMG i).2 j]; split_ifs
      · exact (S.chartScaledHenselization c M).one_mem
      · exact (S.chartScaledHenselization c M).zero_mem
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul]; exact (S.chartScaledHenselization c M).mul_mem (DerivationFormula.omega_mem_R c M i) (hD s hs)
  · rintro x (⟨j, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨0, (S.chartScaledHenselization c M).zero_mem, by
        rw [Derivation.smul_apply, smul_eq_mul, scaledParamDerivation_eq_zero_of_mem_liftFieldAlgClosure hS hL1 hDer hMG i (mem_liftFieldAlgClosure_of_mem_chartRing hS hL1 hDer h7 hD5 hc hMG hML
          (chartMonomialCoord_mem_chartRing hS hL1 hDer h7 hD5 hc hMG hML j)), mul_zero, mul_zero]⟩
    · have hmem : (if i = j then (1 : E) else 0) ∈ S.chartScaledHenselization c M := by
        split_ifs
        · exact (S.chartScaledHenselization c M).one_mem
        · exact (S.chartScaledHenselization c M).zero_mem
      refine ⟨if i = j then 1 else 0, hmem, ?_⟩
      rw [Derivation.smul_apply, smul_eq_mul, (DerivationFormula.scaledParamDerivation_spec hS hL1 hDer hMG i).2 j]
      split_ifs with h
      · subst h; ring
      · ring

theorem X_smul_coordDerivationScaled_mem_chartLogDerivations {CT : ℝ} (hCT : CT ∈ divisibleValueGroup S.residueField) (p : S.CoordIndex) (θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks))
    (hθ : θ ∈ c.logDerivations) (hθv : ∀ h : S.extendedTower.stageField S.frame S.extendedTower.numBlocks, (θ h : Ω) = S.frame.valuePow CT * derivationToFun (S.coordDerivation p) (h : Ω)) :
    S.liftedMonomial CT • S.coordDerivationScaled M p ∈ S.chartLogDerivations c M := by
  have hLJ := towerTop_eq_Ka hS
  have hR_LJ : ∀ {a : Ω}, a ∈ c.stageRing S.extendedTower.numBlocks → a ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := fun ha =>
    (((h7 S.extendedTower (ChartDerivationExponent.isTower_T' hS) c hc).2 S.extendedTower.numBlocks le_rfl).1 ha).1

  have hval : ∀ x (hx : x ∈ S.chartRing c), (S.liftedMonomial CT • S.coordDerivationScaled M p) x =
      S.residueEvalInv ((θ ⟨S.residueEval x, hR_LJ hx.2⟩ : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) : Ω) := by
    intro x hx
    rw [Derivation.smul_apply, smul_eq_mul, (coordDerivationScaled_apply_of_mem_liftFieldAlgClosure hS hL1 hDer hMG p hx.1).1, hθv]
    have hxK : S.residueEval x ∈ algClosureInCompletion S.residueField := DerivationFormula.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hx.1
    rw [DerivationFormula.up_mul hS hL1 ((ChartDerivationExponent.isMonomialFrame_Fr hS).valuePow_mem _ hCT) (by rw [derivationToFun_eq_apply _ hxK]; exact ((S.coordDerivation p) ⟨_, hxK⟩).2)]
    rfl
  refine ⟨derivation_mem_R hS hL1 hDer h7 hD5 hc hMG hML _ (fun x hx => ?_) (fun j => ?_), ?_⟩
  · rw [hval x hx]
    exact DerivationFormula.chartRing_subset_R c M (DerivationFormula.up_mem_chartRing hS hL1 h7 hc (hθ.1 ⟨S.residueEval x, hR_LJ hx.2⟩ hx.2))
  · rw [Derivation.smul_apply, smul_eq_mul, (DerivationFormula.coordDerivationScaled_spec hS hL1 hDer hMG p).2 j, mul_zero]
    exact (S.chartScaledHenselization c M).zero_mem
  · rintro x (⟨i, rfl⟩ | ⟨j, hj, rfl⟩)
    · have hx := chartMonomialCoord_mem_chartRing hS hL1 hDer h7 hD5 hc hMG hML i
      rw [hval _ hx]
      have hev : S.residueEval (S.chartMonomialCoord c i) = c.monomial i := (liftedMonomial_spec hS hL1 (hc.isBaseChart.exponent_mem i)).2
      obtain ⟨g, hg, he⟩ := hθ.2 i ⟨S.residueEval (S.chartMonomialCoord c i), hR_LJ hx.2⟩ hev
      have hgK : g ∈ algClosureInCompletion S.residueField := by rw [← hLJ]; exact hR_LJ hg
      refine ⟨S.residueEvalInv g, DerivationFormula.chartRing_subset_R c M (DerivationFormula.up_mem_chartRing hS hL1 h7 hc hg), ?_⟩
      rw [he, DerivationFormula.up_mul hS hL1 (show c.monomial i ∈ algClosureInCompletion S.residueField from (ChartDerivationExponent.isMonomialFrame_Fr hS).valuePow_mem _ (hc.isBaseChart.exponent_mem i)) hgK]
      rfl
    · refine ⟨0, (S.chartScaledHenselization c M).zero_mem, ?_⟩
      rw [Derivation.smul_apply, smul_eq_mul, (DerivationFormula.coordDerivationScaled_spec hS hL1 hDer hMG p).2 j, mul_zero, mul_zero]

end Gens

end DerivationFormula

end Foliation.Curves.LocalToGlobal
