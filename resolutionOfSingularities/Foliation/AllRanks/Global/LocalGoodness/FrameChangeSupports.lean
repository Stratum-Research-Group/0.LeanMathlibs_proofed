import Foliation.AllRanks.Global.LocalGoodness.UnitsAtLocalRings
import Foliation.AllRanks.Global.EtaleSpreading.AdaptedNbhdStatements

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem exists_dominates_of_isFrameBlowupModel {W W' : Model k K} {β : IdealSheaf k K} (hBM : IsFrameBlowupModel W β W') {R : Subalgebra k K}
    (hR : R ∈ W') : ∃ R₀ ∈ W, Dominates R R₀ := by
  obtain ⟨J, -, rfl⟩ := hBM
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hR
  exact ⟨R₀, hR₀, hdom⟩

section
variable [Desingularization.PerfectBaseField k]

theorem not_isOverResidualLocus_of_le (ff : FrameData K F X π) {R R' : Subalgebra k K} (hRl : IsLocalSubalgebra R) (hR'l : IsLocalSubalgebra R')
    (hR : ∃ R₀ ∈ ff.model, Dominates R R₀) (hR' : ∃ R₀ ∈ ff.model, Dominates R' R₀) (hle : R ≤ R')
    (hn : ¬ ff.IsOverResidualLocus R) : ¬ ff.IsOverResidualLocus R' := by
  obtain ⟨R₀, hR₀, hd₀⟩ := hR
  obtain ⟨R₀', hR₀', hd₀'⟩ := hR'
  have h01 : R₀ ≤ R₀' := le_centre_of_le_of_dominates ff.isNormalVariety hR₀ hR₀' hR'l (le_trans hd₀.1 hle) hd₀'
  have h1 : (1 : K) ∈ pullback ff.model ff.β R := not_not.1 hn
  rw [Seeing.pull_eq_spanIn ff.isNormalVariety ff.β hR₀ hRl hd₀] at h1
  have hnoB : ∀ R'' ∈ ff.model, R₀ ≤ R'' → R'' ≤ ff.ξ → R'' ∉ ff.Vξ → False := by
    intro R'' hR'' h0 hξ hV
    have hsub : ff.β R₀ ⊆ nonUnits R := by
      intro f hf
      have hfn : f ∈ nonUnits R'' := hf.2 R'' hR'' h0 hξ hV
      have hf0 : f ∈ nonUnits R₀ := ⟨hf.1, fun hu => hfn.2 (isUnitIn_mono h0 hu)⟩
      exact hd₀.2 hf0
    exact one_not_mem_nonUnits R (spanIn_subset_nonUnits hRl hsub h1)
  intro hO
  apply hO
  apply Submodule.subset_span
  exact ⟨R₀', hR₀', hd₀', one_mem _, fun R'' hR'' h0 hξ hV => (hnoB R'' hR'' (le_trans h01 h0) hξ hV).elim⟩

theorem isOverResidualLocus_of_generators (ff : FrameData K F X π) {R : Subalgebra k K} (hRl : IsLocalSubalgebra R)
    (hR : ∃ R₀ ∈ ff.model, Dominates R R₀) {Sβ : Set K} (hpull : pullback ff.model ff.β R = spanIn R Sβ) {g : K} {m₁ : ℕ}
    (hm : 0 < m₁) (hg : g ∈ nonUnits R) (hg0 : g ≠ 0) (hq : ∀ s ∈ Sβ, s ^ m₁ / g ∈ R) : ff.IsOverResidualLocus R := by
  obtain ⟨R₀, hR₀, hd₀⟩ := hR
  have hSR : ∀ s ∈ Sβ, s ∈ R := by
    intro s hs
    have : s ∈ pullback ff.model ff.β R := by rw [hpull]; exact Submodule.subset_span hs
    rw [Seeing.pull_eq_spanIn ff.isNormalVariety ff.β hR₀ hRl hd₀] at this
    exact Seeing.spanIn_subset_of_subset (S := ff.β R₀) (fun x hx => hd₀.1 hx.1) this
  have hsub : Sβ ⊆ nonUnits R := by
    intro s hs
    have hpow : s ^ m₁ ∈ nonUnits R := by
      have : s ^ m₁ = s ^ m₁ / g * g := (div_mul_cancel₀ _ hg0).symm
      rw [this]; exact mul_mem_nonUnits hRl (hq s hs) hg
    exact mem_nonUnits_of_pow (hSR s hs) hm hpow
  intro h1
  rw [hpull] at h1
  exact one_not_mem_nonUnits R (spanIn_subset_nonUnits hRl hsub h1)

theorem isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd {ff ff₁ : FrameData K F X π} (S : FrameChangeData K F X π ff ff₁) {R : Subalgebra k K}
    (hR : R ∈ ff₁.Vξ) : IsLocalSubalgebra R ∧ ∃ R₀ ∈ ff.model, Dominates R R₀ :=
  ⟨Seeing.isLocalSubalgebra_of_mem_isVariety ff₁.isNormalVariety (ff₁.isOpenIn_adaptedNbhd.1 hR), exists_dominates_of_isFrameBlowupModel S.isFrameBlowupModel_innerModel (ff₁.isOpenIn_adaptedNbhd.1 hR)⟩

end

theorem frameChange_equation_isUnitIn (h5 : EtaleSpreading.AdaptedNbhdBoundaryDecomposition K F X π) (h1a : EtaleSpreading.BoundaryLocusIsFrame K F X π) (hS : FoliationSetting K F X π)
    (ff ff₁ : FrameData K F X π) (S : FrameChangeData K F X π ff ff₁) (l : Fin S.numCoords) :
    ∀ R ∈ ff₁.Vξ, ¬ ff.IsOverResidualLocus R → IsUnitIn R (ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.castAdd S.nonunitIndices.card l))) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨-, hG⟩ := h5 hS ff₁.toStrongVGPoint ff₁.Vξ (EtaleSpreading.frame_isAdaptedNbhd ff₁)
  obtain ⟨hreg, P, hPV, -, hyP, hiff⟩ := hG (Fin.cast S.innerNumEquations_eq.symm (Fin.castAdd S.nonunitIndices.card l))
  dsimp only [FrameData.toStrongVGPoint] at hreg hyP hiff
  obtain ⟨Sβ, hSβ, hq⟩ := S.pull_β_eq_spanIn
  have hm1 : 0 < S.innerRootDegree := S.innerRootDegree_eq ▸ ff₁.rootDegree_pos
  have hg0 := ff₁.equations_ne_zero (Fin.cast S.innerNumEquations_eq.symm (Fin.castAdd S.nonunitIndices.card l))
  have hq' : ∀ s ∈ (Sβ : Set K), s ^ S.innerRootDegree / ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.castAdd S.nonunitIndices.card l)) ∈ ff₁.ξ :=
    fun s hs => hq s (Finset.mem_coe.1 hs) l
  have hgy := (hiff ff₁.ξ ff₁.mem_adaptedNbhd).2 hyP
  have hyO : ff.IsOverResidualLocus ff₁.ξ :=
    isOverResidualLocus_of_generators ff (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S ff₁.mem_adaptedNbhd).1 (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S ff₁.mem_adaptedNbhd).2 hSβ hm1 hgy hg0 hq'
  have hBne : ff.residualLocus.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact not_isOverResidualLocus_of_residualLocus_eq_empty ff h S.isFrameBlowupModel_innerModel ff₁.hξ hyO
  have hβ : IsCoherentIdeal ff.model ff.β := ((h1a hS ff).2.2.2.2 hBne).2.2.1
  have hPO : ff.IsOverResidualLocus P := by
    have hpull : pullback ff.model ff.β P = spanIn P (Sβ : Set K) := by
      rw [pull_eq_spanIn_pull_of_le ff.isNormalVariety hβ (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S ff₁.mem_adaptedNbhd).1 (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S hPV).1 (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S ff₁.mem_adaptedNbhd).2 (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S hPV).2 hyP, hSβ,
        Seeing.spanIn_spanIn_of_le hyP]
    exact isOverResidualLocus_of_generators ff (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S hPV).1 (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S hPV).2 hpull hm1 ((hiff P hPV).2 le_rfl) hg0
      (fun s hs => hyP (hq' s hs))
  intro R hR hn
  refine isUnitIn_of_mem_of_not_nonUnits (hreg R hR) (fun hnu => ?_)
  exact not_isOverResidualLocus_of_le ff (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S hR).1 (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S hPV).1 (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S hR).2 (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S hPV).2 ((hiff R hR).1 hnu) hn hPO

theorem frameChange_ratio_eq (ff ff₁ : FrameData K F X π) (S : FrameChangeData K F X π ff ff₁) (j : Fin S.nonunitIndices.card) :
    ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.natAdd S.numCoords j)) ^ ff.rootDegree / ff.equations (S.nonunitIndices.equivFin.symm j) ^ S.innerRootDegree =
      S.unitFactor (S.nonunitIndices.equivFin.symm j) ^ S.innerRootDegree *
        ∏ l, ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.castAdd S.nonunitIndices.card l)) ^ (-((ff.rootDegree : ℤ) * S.exponents (S.nonunitIndices.equivFin.symm j) l)) := by
  apply Subtype.ext
  have hσ : ((ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.natAdd S.numCoords j)) : K) : E) = S.σ (S.nonunitIndices.equivFin.symm j) ^ S.innerRootDegree := by
    have := S.hG₁σ (S.nonunitIndices.equivFin.symm j)
    rwa [Equiv.apply_symm_apply] at this
  have hn' := (S.unitFactor_spec (S.nonunitIndices.equivFin.symm j)).2
  have hG0 : ((ff.equations (S.nonunitIndices.equivFin.symm j) : K) : E) ≠ 0 := fun h => ff.equations_ne_zero _ (Subtype.ext h)
  have key : ∀ l, (S.coords l ^ (-(S.exponents (S.nonunitIndices.equivFin.symm j) l))) ^ (ff.rootDegree * S.innerRootDegree) =
      (S.coords l ^ S.innerRootDegree) ^ (-((ff.rootDegree : ℤ) * S.exponents (S.nonunitIndices.equivFin.symm j) l)) := by
    intro l
    rw [← zpow_natCast, ← zpow_natCast (S.coords l) S.innerRootDegree, ← zpow_mul, ← zpow_mul]
    congr 1; push_cast; ring
  have hz : ∀ (x : K) (z : ℤ), ((x ^ z : K) : E) = (x : E) ^ z := fun x z => map_zpow₀ K.val x z
  push_cast
  simp only [hz, S.innerEquation_eq_pow_coords]
  rw [hσ, S.kummerRatio_eq_monomial, ← pow_mul, mul_comm S.innerRootDegree ff.rootDegree, mul_pow, ← Finset.prod_pow,
    Finset.prod_congr rfl (fun l _ => key l), pow_mul (S.normalizedRoots _) ff.rootDegree S.innerRootDegree, hn']
  push_cast
  rw [mul_pow]
  field_simp

theorem frameChange_ratio_isUnitIn (h5 : EtaleSpreading.AdaptedNbhdBoundaryDecomposition K F X π) (h1a : EtaleSpreading.BoundaryLocusIsFrame K F X π) (hS : FoliationSetting K F X π)
    (ff ff₁ : FrameData K F X π) (S : FrameChangeData K F X π ff ff₁) (j : Fin S.nonunitIndices.card) :
    ∀ R ∈ ff₁.Vξ, ¬ ff.IsOverResidualLocus R →
      IsUnitIn R (ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.natAdd S.numCoords j)) ^ ff.rootDegree / ff.equations (S.nonunitIndices.equivFin.symm j) ^ S.innerRootDegree) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hT1, hTn, hT2, -⟩ := S.hξT
  have hm1 : 0 < S.innerRootDegree := S.innerRootDegree_eq ▸ ff₁.rootDegree_pos
  have hm : 0 < ff.rootDegree := ff.rootDegree_pos
  have hGne := ff.equations_ne_zero (S.nonunitIndices.equivFin.symm j)
  have hepT : IsUnitIn S.ξT (ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.natAdd S.numCoords j)) ^ ff.rootDegree /
      ff.equations (S.nonunitIndices.equivFin.symm j) ^ S.innerRootDegree) := by
    rw [frameChange_ratio_eq]
    exact isUnitIn_mul (isUnitIn_pow (S.unitFactor_spec _).1 _)
      (isUnitIn_prod _ (fun l _ => isUnitIn_zpow (frameChange_equation_isUnitIn h5 h1a hS ff ff₁ S l _ hT2 hTn) _))
  obtain ⟨-, hG1⟩ := h5 hS ff₁.toStrongVGPoint ff₁.Vξ (EtaleSpreading.frame_isAdaptedNbhd ff₁)
  obtain ⟨hreg1, Q, hQV, hQ1, -, hiffQ⟩ := hG1 (Fin.cast S.innerNumEquations_eq.symm (Fin.natAdd S.numCoords j))
  dsimp only [FrameData.toStrongVGPoint] at hreg1 hiffQ
  obtain ⟨-, hG0⟩ := h5 hS ff.toStrongVGPoint ff.Vξ (EtaleSpreading.frame_isAdaptedNbhd ff)
  obtain ⟨hreg0, P, hPV, hP1, -, hiffP⟩ := hG0 ((S.nonunitIndices.equivFin.symm j : S.nonunitIndices) : Fin ff.numEquations)
  dsimp only [FrameData.toStrongVGPoint] at hreg0 hiffP
  have hGT : ff.equations (S.nonunitIndices.equivFin.symm j) ∈ nonUnits S.ξT := (S.mem_nonunitIndices_iff _).1 (S.nonunitIndices.equivFin.symm j).2
  have hTP : S.ξT ≤ P := (hiffP S.ξT hT1).1 hGT
  have hgsT : ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.natAdd S.numCoords j)) ∈ nonUnits S.ξT := by
    have h : ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.natAdd S.numCoords j)) ^ ff.rootDegree =
        ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.natAdd S.numCoords j)) ^ ff.rootDegree / ff.equations (S.nonunitIndices.equivFin.symm j) ^ S.innerRootDegree *
          ff.equations (S.nonunitIndices.equivFin.symm j) ^ S.innerRootDegree := (div_mul_cancel₀ _ (pow_ne_zero _ hGne)).symm
    apply mem_nonUnits_of_pow (hreg1 _ hT2) hm
    rw [h]
    exact mul_mem_nonUnits (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S hT2).1 hepT.1 (pow_mem_nonUnits (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S hT2).1 hGT hm1)
  have hTQ : S.ξT ≤ Q := (hiffQ S.ξT hT2).1 hgsT
  have hepQ := isUnitIn_mono hTQ hepT
  have hepP := isUnitIn_mono hTP hepT
  intro R hR hn
  have key : ∀ E', IsPrimeDivisorPoint ff₁.model E' → R ≤ E' → IsUnitIn E' (ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.natAdd S.numCoords j)) ^ ff.rootDegree /
      ff.equations (S.nonunitIndices.equivFin.symm j) ^ S.innerRootDegree) := by
    intro E' hE' hRE'
    obtain ⟨A, -, hRA, hAV⟩ := ff₁.isOpenIn_adaptedNbhd.2 R hR
    have hAR : A ≤ R := by
      obtain ⟨p, -, rfl⟩ := hRA
      exact fun a ha => Algebra.subset_adjoin (Or.inl ha)
    have hE'A : E' ∈ spec A :=
      (ChartProperties.normalVarietyProperties k).chart_mem ff₁.isNormalVariety (fun x hx => ff₁.isOpenIn_adaptedNbhd.1 (hAV hx)) hE'.1 (le_trans hAR hRE')
    have hE'V : E' ∈ ff₁.Vξ := hAV hE'A
    have hE'n : ¬ ff.IsOverResidualLocus E' :=
      not_isOverResidualLocus_of_le ff (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S hR).1 (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S hE'V).1 (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S hR).2 (isLocalSubalgebra_and_dominates_of_mem_innerAdaptedNbhd S hE'V).2 hRE' hn
    have hE'V0 : E' ∈ ff.Vξ := S.mem_adaptedNbhd_of_not_isOverResidualLocus E' hE'V hE'n
    by_cases hq : ff₁.equations (Fin.cast S.innerNumEquations_eq.symm (Fin.natAdd S.numCoords j)) ∈ nonUnits E'
    · have := eq_of_le_of_ringKrullDim_eq_one ff₁.isNormalVariety hE'.1 (ff₁.isOpenIn_adaptedNbhd.1 hQV) ((hiffQ E' hE'V).1 hq) hE'.2 hQ1
      rw [this]; exact hepQ
    by_cases hp : ff.equations (S.nonunitIndices.equivFin.symm j) ∈ nonUnits E'
    · have := eq_of_le_of_ringKrullDim_eq_one ff.isNormalVariety (ff.isOpenIn_adaptedNbhd.1 hE'V0) (ff.isOpenIn_adaptedNbhd.1 hPV) ((hiffP E' hE'V0).1 hp) hE'.2 hP1
      rw [this]; exact hepP
    exact isUnitIn_div (isUnitIn_pow (isUnitIn_of_mem_of_not_nonUnits (hreg1 E' hE'V) hq) _)
      (isUnitIn_pow (isUnitIn_of_mem_of_not_nonUnits (hreg0 E' hE'V0) hp) _)
  have hmem : ∀ x : K, (∀ E', IsPrimeDivisorPoint ff₁.model E' → R ≤ E' → x ∈ E') → x ∈ R := by
    intro x hx
    exact memOfNonnegAtPrimeDivisors k K ff₁.model ff₁.isNormalVariety R (ff₁.isOpenIn_adaptedNbhd.1 hR) x (fun E' hE' hRE' ν hν => by
      have : x ∈ {f : K | 0 ≤ ν f} := by rw [hν.1]; exact hx E' hE' hRE'
      exact this)
  refine ⟨hmem _ (fun E' h1 h2 => (key E' h1 h2).1), div_ne_zero (pow_ne_zero _ (ff₁.equations_ne_zero _))
    (pow_ne_zero _ hGne), hmem _ (fun E' h1 h2 => (key E' h1 h2).2.2)⟩

theorem frameChangeUnitsOffResidualLocus (h5 : EtaleSpreading.AdaptedNbhdBoundaryDecomposition K F X π) (h1a : EtaleSpreading.BoundaryLocusIsFrame K F X π) :
    FrameChangeUnitsOffResidualLocus K F X π :=
  fun hS ff ff₁ S R hR hn =>
    ⟨fun l => frameChange_equation_isUnitIn h5 h1a hS ff ff₁ S l R hR hn, fun j => frameChange_ratio_isUnitIn h5 h1a hS ff ff₁ S j R hR hn⟩

end Foliation.AllRanks.Global.LocalGoodness
