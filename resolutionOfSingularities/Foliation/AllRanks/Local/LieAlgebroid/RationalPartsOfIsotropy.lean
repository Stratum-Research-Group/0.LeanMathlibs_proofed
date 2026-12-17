import Foliation.AllRanks.Local.LieAlgebroid.GradingOfResidueData
import Foliation.AllRanks.Local.TerminalCase.AnchorPreservesResidueField
import Foliation.Curves.Local.ThickTowers.GaloisConjugateBasisFields

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

set_option linter.style.haveILetI false

open IsLocalRing Curves.Local.Derivations Curves.Local.ThickTowers Statement.RationalCharts Slicing LieAlgebroid Splitting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem boundedDerivation_eq_zero_of_kills [CharZero k] {K : IntermediateField k Ω} (hS : IsCompletedAlgClosureSetup K) (δ : Derivation k Ω Ω)
    (hK : ∀ c ∈ K, δ c = 0) (C : ℝ) (hC0 : 0 < C) (hC : ∀ z, ‖δ z‖ ≤ C * ‖z‖) : δ = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hKa : ∀ a ∈ algClosureInCompletion K, δ a = 0 := by
    intro a ha
    have halg : IsAlgebraic K a := by
      have : a ∈ algebraicClosure K Ω := ha
      exact mem_algebraicClosure_iff.mp this
    exact derivation_eq_zero_of_isAlgebraic_of_kills_field (E := K) δ (fun c => hK c c.2) halg
  ext h
  rw [Derivation.zero_apply]
  by_contra hne
  have hpos : 0 < ‖δ h‖ := norm_pos_iff.2 hne
  obtain ⟨a, ha, hda⟩ := hS.dense_relAlgClosure.exists_dist_lt h (div_pos hpos (by linarith : (0 : ℝ) < C + 1))
  have e : δ h = δ (h - a) := by rw [map_sub, hKa a ha, sub_zero]
  have h2 := hC (h - a)
  rw [← e, ← dist_eq_norm] at h2
  have h3 : C * dist h a < ‖δ h‖ := by
    calc C * dist h a ≤ C * (‖δ h‖ / (C + 1)) := by gcongr
      _ < ‖δ h‖ := by
        rw [mul_div_assoc']
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
  linarith

section Dec

variable (K : IntermediateField k Ω)

theorem exists_field_basis_coordinates {ρ : ℕ} (g : Fin ρ → Ω) :
    ∃ (S : Finset (Module.Basis.ofVectorSpaceIndex K Ω)) (c : Module.Basis.ofVectorSpaceIndex K Ω →
      Fin ρ → K), ∀ j, g j = ∑ α ∈ S, (c α j : Ω) * Module.Basis.ofVectorSpace K Ω α := by
  classical
  let bs := Module.Basis.ofVectorSpace K Ω
  refine ⟨Finset.univ.biUnion (fun j => (bs.repr (g j)).support), fun α j => bs.repr (g j) α, fun j => ?_⟩
  have := bs.linearCombination_repr (g j)
  have hsub : (bs.repr (g j)).support ⊆ Finset.univ.biUnion (fun j => (bs.repr (g j)).support) :=
    fun α hα => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hα⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (bs.repr (g j)) hsub
    (fun i a => a • bs i) (fun i _ => zero_smul _ _)] at this
  conv_lhs => rw [← this]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Algebra.smul_def]; rfl

theorem linearEquation_parts_eq_zero {ρ : ℕ} (S : Finset (Module.Basis.ofVectorSpaceIndex K Ω))
    (c : Module.Basis.ofVectorSpaceIndex K Ω → Fin ρ → K) (w : Fin ρ → K)
    (h : ∑ j, (∑ α ∈ S, (c α j : Ω) * Module.Basis.ofVectorSpace K Ω α) * (w j : Ω) = 0) :
    ∀ α ∈ S, ∑ j, (c α j : Ω) * (w j : Ω) = 0 := by
  classical
  let bs := Module.Basis.ofVectorSpace K Ω
  have e1 : ∑ α ∈ S, (∑ j, c α j * w j) • bs α = 0 := by
    rw [← h]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    push_cast
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring
  intro α hα
  have := linearIndependent_iff'.1 bs.linearIndependent S _ e1 α hα
  have h2 : ((∑ j, c α j * w j : K) : Ω) = 0 := by rw [this]; rfl
  push_cast at h2
  exact h2

end Dec

variable {D : UniformizationData k Ω E}

theorem isotropy_parts_rational [CharZero k] {n ρ : ℕ} {ch : FrameAndBasisChoice D ρ} (hok : ch.IsAdmissible n)
    {bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength} (hbd : bd.IsOfChoice ch) (Y : Fin ρ → Ω) (hY : bd.toAlgebroid.MemIsotropy Y) :
    ∃ (S : Finset (Module.Basis.ofVectorSpaceIndex D.residueField Ω))
      (c : Module.Basis.ofVectorSpaceIndex D.residueField Ω → Fin ρ → D.residueField),
      (∀ j, Y j = ∑ α ∈ S, (c α j : Ω) * Module.Basis.ofVectorSpace D.residueField Ω α) ∧
      ∀ α ∈ S, bd.toAlgebroid.MemIsotropy (fun j => (c α j : Ω)) := by
  classical
  have hv : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have h15 : MaxThickTowerDerivationStructure D.residueField ch.frameOfResidueField :=
    (allStatements_of_std D.residueField ch.frameOfResidueField hok.isStandardFrame).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKT : ∀ j, ∀ w ∈ D.residueField, bd.anchor j w ∈ D.residueField := fun j =>
    TerminalCase.anchor_maps_KT hv (hok.isHomogeneousBasis.inTTxi j) (hbd.isResidueDerivation j)
  have habK : ∀ j i, bd.boundaryCoefficients j i ∈ D.residueField := fun j i => isResidue_mem_KT (hbd.isBoundaryCoefficients j i)
  obtain ⟨S, c, hdec⟩ := exists_field_basis_coordinates D.residueField Y
  refine ⟨S, c, hdec, fun α hα => ⟨?_, fun i => ?_⟩⟩
  ·
    let δ : Derivation k Ω Ω := ∑ j, (c α j : Ω) • bd.anchor j
    have hδDD : δ ∈ Curves.Local.Derivations.boundedDerivations k Ω :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hbd.isResidueDerivation j).1
    obtain ⟨C, hC0, hC⟩ := exists_norm_bound_of_mem_boundedDerivations (F := ch.frameOfResidueField) h15 δ hδDD
    have hkill : ∀ t ∈ D.residueField, δ t = 0 := by
      intro t ht
      have h0 : bd.toAlgebroid.anchor Y t = 0 := by rw [hY.1]; rfl
      have e0 : ∑ j, (∑ α ∈ S, (c α j : Ω) * Module.Basis.ofVectorSpace D.residueField Ω α) *
          ((⟨bd.anchor j t, hKT j t ht⟩ : D.residueField) : Ω) = 0 := by
        rw [← h0]
        simp only [AlgebroidData.anchor, derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [← hdec j]
      have := linearEquation_parts_eq_zero D.residueField S c (fun j => ⟨bd.anchor j t, hKT j t ht⟩) e0 α hα
      simp only [δ, derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul]
      exact this
    exact boundedDerivation_eq_zero_of_kills hok.isValid.2 δ hkill C hC0 hC
  · have h0 : bd.toAlgebroid.boundaryCoeffApply Y i = 0 := hY.2 i
    have e0 : ∑ j, (∑ α ∈ S, (c α j : Ω) * Module.Basis.ofVectorSpace D.residueField Ω α) *
        ((⟨bd.boundaryCoefficients j i, habK j i⟩ : D.residueField) : Ω) = 0 := by
      rw [← h0]
      simp only [AlgebroidData.boundaryCoeffApply]
      exact Finset.sum_congr rfl fun j _ => by rw [← hdec j]
    exact linearEquation_parts_eq_zero D.residueField S c (fun j => ⟨bd.boundaryCoefficients j i, habK j i⟩) e0 α hα

theorem derivation_eq_zero_of_kills_boundaryNormalization [CharZero k] {n ρ : ℕ} (hV : D.IsValidWithoutGoodOrDensity n ρ) (hn : ∀ i, D.n i ∈ D.boundaryNormalization)
    (Y : Derivation k E E) (hY : ∀ z ∈ D.boundaryNormalization, Y z = 0) : Y = 0 := by
  let S : Subfield E :=
    { carrier := {x | Y x = 0}
      mul_mem' := fun {a b} ha hb => by
        show Y (a * b) = 0
        rw [Derivation.leibniz, show Y a = 0 from ha, show Y b = 0 from hb, smul_zero, smul_zero, add_zero]
      one_mem' := by show Y 1 = 0; exact Derivation.map_one_eq_zero Y
      add_mem' := fun {a b} ha hb => by
        show Y (a + b) = 0
        rw [map_add, show Y a = 0 from ha, show Y b = 0 from hb, add_zero]
      zero_mem' := by show Y 0 = 0; exact map_zero Y
      neg_mem' := fun {a} ha => by
        show Y (-a) = 0
        rw [map_neg, show Y a = 0 from ha, neg_zero]
      inv_mem' := fun a ha => by
        show Y a⁻¹ = 0
        have ha' : Y a = 0 := ha
        by_cases h0 : a = 0
        · rw [h0, inv_zero, map_zero]
        · have h1 : Y (a * a⁻¹) = 0 := by rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero]
          rw [Derivation.leibniz, ha', smul_zero, add_zero, smul_eq_mul] at h1
          exact (mul_eq_zero.1 h1).resolve_left h0 }
  have hOS : ∀ z ∈ D.boundaryNormalization, z ∈ S := fun z hz => hY z hz
  apply derivation_eq_zero_of_kills_homogeneous hV Y
  rintro δ z ⟨k0, hk0, rfl⟩
  have hk : k0 ∈ S := by
    obtain ⟨a, ha, b, hb, -, hab⟩ := hV.K_eq_fractions k0 hk0
    rw [hab]
    exact S.div_mem (hOS _ (coe_A_mem_boundaryNormalization hV ⟨a, ha⟩)) (hOS _ (coe_A_mem_boundaryNormalization hV ⟨b, hb⟩))
  have hz : laurentMonomial D.n δ ∈ S := prod_mem fun i _ => zpow_mem (hOS _ (hn i)) _
  exact S.mul_mem hk hz

end Foliation.AllRanks.Local.LieAlgebroid
