import Foliation.CodimOne.CurvesInputs.DerivationComplementStatement
import Foliation.Curves.Local.ThickTowers.GaloisConjugateBasisFields
import Foliation.Curves.Local.ThickTowers.DerivationsOnAlgebraicExtensions
namespace Foliation.AllRanks.Local.TerminalCase end Foliation.AllRanks.Local.TerminalCase

universe u

namespace Foliation.AllRanks.Local.TerminalCase

set_option linter.style.haveILetI false

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem _root_.Foliation.AllRanks.Local.TerminalCase.gdec_symm_mem {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) : σ.symm ∈ decompositionGroup K := by
  refine ⟨fun a ha => ?_, fun a => ?_⟩
  · have h := hσ.1 a ha
    calc σ.symm a = σ.symm (σ a) := by rw [h]
      _ = a := σ.symm_apply_apply a
  · have := hσ.2 (σ.symm a)
    rw [σ.apply_symm_apply] at this
    exact this.symm

theorem _root_.Foliation.AllRanks.Local.TerminalCase.dz_comm_of_mem_decompositionGroup (S : DenseBlockData F) (hS : Foliation.Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (hdz : S.PartialDenseExists)
    (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (hσ : σ ∈ decompositionGroup K) (q : Fin S.trdeg) (y : algClosureInCompletion K) : S.partialDense q (σ y) = σ (S.partialDense q y) := by
  obtain ⟨D', hD'⟩ := Foliation.Curves.Local.ThickTowers.exists_derivation_transport_algEquiv σ (S.partialDense q)
  set δ : Derivation k (algClosureInCompletion K) Ω := (Algebra.linearMap (algClosureInCompletion K) Ω).compDer (D' - S.partialDense q) with hδ
  have hval : ∀ a, δ a = ((D' a : algClosureInCompletion K) : Ω) - ((S.partialDense q a : algClosureInCompletion K) : Ω) := fun a => by simp [hδ]
  have hLJ0 : ∀ a : algClosureInCompletion K, (a : Ω) ∈ S.towerTopField → S.partialDense q a = 0 := fun a ha =>
    Subtype.ext (by have := Foliation.CodimOne.CurvesInputs.partialDenseDerivation_eq_zero_of_mem_towerTopField S hdz q a ha; rw [Foliation.CodimOne.CurvesInputs.partialDenseDerivation_apply] at this; simpa using this)
  have hW : δ ∈ S.relativeDerivations := by
    intro a ha
    have h1 : (((σ.symm a) : algClosureInCompletion K) : Ω) ∈ S.towerTopField :=
      DenseBlockData.isTowerTopGaloisStable_of_dFree S hS hB σ.symm (Foliation.AllRanks.Local.TerminalCase.gdec_symm_mem hσ) a ha
    have h2 : D' a = 0 := by
      have := hD' (σ.symm a)
      rw [σ.apply_symm_apply, hLJ0 _ h1, map_zero] at this
      exact this
    rw [hval, h2, hLJ0 a ha]; simp
  have hz : ∀ l, δ (Foliation.CodimOne.CurvesInputs.zInKa S hS l) = 0 := by
    intro l
    have hfix : σ (Foliation.CodimOne.CurvesInputs.zInKa S hS l) = Foliation.CodimOne.CurvesInputs.zInKa S hS l := hσ.1 _ (hS.z_mem l)
    have h3 : D' (Foliation.CodimOne.CurvesInputs.zInKa S hS l) = S.partialDense q (Foliation.CodimOne.CurvesInputs.zInKa S hS l) := by
      have := hD' (Foliation.CodimOne.CurvesInputs.zInKa S hS l)
      rw [hfix] at this
      rw [this]
      have h4 := Foliation.CodimOne.CurvesInputs.partialDenseDerivation_zInKa S hS hdz q l
      rw [Foliation.CodimOne.CurvesInputs.partialDenseDerivation_apply] at h4
      have h5 : S.partialDense q (Foliation.CodimOne.CurvesInputs.zInKa S hS l) = if l = q then 1 else 0 := by
        apply Subtype.ext; rw [h4]; split_ifs <;> simp
      rw [h5]; split_ifs <;> simp
    rw [hval, h3, sub_self]
  have h0 := Foliation.CodimOne.CurvesInputs.eq_zero_of_mem_Wz_of_z_eq_zero S hS hB δ hW hz
  have h4 : D' (σ y) = S.partialDense q (σ y) := by
    have := congrArg (fun θ : Derivation k (algClosureInCompletion K) Ω => θ (σ y)) h0
    simp only [Derivation.zero_apply] at this
    rw [hval] at this
    exact Subtype.val_injective (sub_eq_zero.mp this)
  rw [← h4, hD']

theorem _root_.Foliation.AllRanks.Local.TerminalCase.liftToNormal_mem_normalSubmodule_and_restrictToRelative_eq (S : DenseBlockData F) (hbij : Function.Bijective (fun ω : normalSubmodule K => S.restrictToRelative (ω : DerivationDual k (algClosureInCompletion K) Ω)))
    (lam : Module.Dual Ω S.relativeDerivations) : S.liftToNormal lam ∈ normalSubmodule K ∧ S.restrictToRelative (S.liftToNormal lam) = lam := by
  obtain ⟨ω, hω⟩ := hbij.2 lam
  have h : ∃ ω ∈ normalSubmodule K, S.restrictToRelative ω = lam := ⟨ω, ω.2, hω⟩
  unfold DenseBlockData.liftToNormal
  rw [dif_pos h]
  exact h.choose_spec

theorem _root_.Foliation.AllRanks.Local.TerminalCase.eq_sum_liftToNormal_relativeDifferentialDense_of_mem_normalSubmodule (S : DenseBlockData F) (hS : Foliation.Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (hdz : S.PartialDenseExists)
    (hbij : Function.Bijective (fun ω : normalSubmodule K => S.restrictToRelative (ω : DerivationDual k (algClosureInCompletion K) Ω)))
    (ω : DerivationDual k (algClosureInCompletion K) Ω) (hω : ω ∈ normalSubmodule K) :
    ω = ∑ q, ω (S.partialDenseDerivation q) • S.liftToNormal (S.relativeDifferentialDense q) := by
  classical
  have hspec := fun q => Foliation.AllRanks.Local.TerminalCase.liftToNormal_mem_normalSubmodule_and_restrictToRelative_eq S hbij (S.relativeDifferentialDense q)
  have hmem : ∑ q, ω (S.partialDenseDerivation q) • S.liftToNormal (S.relativeDifferentialDense q) ∈ normalSubmodule K :=
    Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hspec q).1
  have key : S.restrictToRelative ω = S.restrictToRelative (∑ q, ω (S.partialDenseDerivation q) • S.liftToNormal (S.relativeDifferentialDense q)) := by
    apply (Foliation.CodimOne.CurvesInputs.dzBasis S hS hB hdz).ext
    intro p
    have hp : ((Foliation.CodimOne.CurvesInputs.dzBasis S hS hB hdz p : S.relativeDerivations) : Derivation k (algClosureInCompletion K) Ω) = S.partialDenseDerivation p :=
      Foliation.CodimOne.CurvesInputs.dzBasis_apply S hS hB hdz p
    show ω ((Foliation.CodimOne.CurvesInputs.dzBasis S hS hB hdz p : S.relativeDerivations) : Derivation k (algClosureInCompletion K) Ω) =
      (∑ q, ω (S.partialDenseDerivation q) • S.liftToNormal (S.relativeDifferentialDense q)) ((Foliation.CodimOne.CurvesInputs.dzBasis S hS hB hdz p : S.relativeDerivations) : Derivation k (algClosureInCompletion K) Ω)
    rw [hp, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    have hpair : ∀ q, S.liftToNormal (S.relativeDifferentialDense q) (S.partialDenseDerivation p) = if q = p then 1 else 0 := by
      intro q
      have h1 := congrArg (fun f : Module.Dual Ω S.relativeDerivations => f (Foliation.CodimOne.CurvesInputs.dzBasis S hS hB hdz p)) (hspec q).2
      have h2 : S.restrictToRelative (S.liftToNormal (S.relativeDifferentialDense q)) (Foliation.CodimOne.CurvesInputs.dzBasis S hS hB hdz p) = S.liftToNormal (S.relativeDifferentialDense q) (S.partialDenseDerivation p) := by
        show S.liftToNormal (S.relativeDifferentialDense q) ((Foliation.CodimOne.CurvesInputs.dzBasis S hS hB hdz p : S.relativeDerivations) : Derivation k (algClosureInCompletion K) Ω) = _
        rw [hp]
      rw [← h2, h1]
      show differentialOf K (S.denseBlock q) ((Foliation.CodimOne.CurvesInputs.dzBasis S hS hB hdz p : S.relativeDerivations) : Derivation k (algClosureInCompletion K) Ω) = _
      rw [hp]
      have hzK : S.denseBlock q ∈ algClosureInCompletion K := (Foliation.CodimOne.CurvesInputs.zInKa S hS q).2
      unfold differentialOf
      rw [dif_pos hzK]
      have h3 := Foliation.CodimOne.CurvesInputs.partialDenseDerivation_zInKa S hS hdz p q
      rw [dform_apply]
      exact h3
    simp only [hpair, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have := hbij.1 (a₁ := ⟨ω, hω⟩) (a₂ := ⟨_, hmem⟩) key
  exact congrArg Subtype.val this

theorem _root_.Foliation.AllRanks.Local.TerminalCase.liftToNormal_coord_mem_completionIn (hstd : IsStandardFramedSetup K F) (S0 S1 : DenseBlockData F) (h0 : Foliation.Statement.IsStandardDenseData S0) (h1 : Foliation.Statement.IsStandardDenseData S1)
    (l : Fin S1.trdeg) (q : Fin S0.trdeg) : S1.liftToNormal (S1.relativeDifferentialDense l) (S0.partialDenseDerivation q) ∈ completionIn K := by
  classical
  haveI : CharZero k := hstd.1.1
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hL2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL15, -, -, -, -, -, -,
    -, hB, -, -, -, -⟩ := allStatements_of_std K F hstd
  obtain ⟨⟨-, hc1⟩, -, -, -, -, hbij1⟩ := Foliation.CodimOne.CurvesInputs.derivationComplement_partialDerivatives_of_dFree S1 h1
  obtain ⟨-, hdz0, -, -, -, -⟩ := Foliation.CodimOne.CurvesInputs.derivationComplement_partialDerivatives_of_dFree S0 h0
  set e := S1.liftToNormal (S1.relativeDifferentialDense l) with he
  obtain ⟨heN, heR⟩ := Foliation.AllRanks.Local.TerminalCase.liftToNormal_mem_normalSubmodule_and_restrictToRelative_eq S1 hbij1 (S1.relativeDifferentialDense l)
  have hx : S0.partialDenseDerivation q ∈ boundedDerivationsRestricted K ⊔ S1.relativeDerivations := by rw [hc1.sup_eq_top]; trivial
  obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp hx
  obtain ⟨θ, hθ, rfl⟩ := Submodule.mem_map.mp hu
  set z1 : algClosureInCompletion K := Foliation.CodimOne.CurvesInputs.zInKa S1 h1 l with hz1
  have heu : e (derivationRestrictKa K θ) = 0 := (Submodule.mem_dualAnnihilator e).mp heN _ hu
  have hew : e w = w z1 := by
    have h2 := congrArg (fun f : Module.Dual Ω S1.relativeDerivations => f ⟨w, hw⟩) heR
    have h3 : S1.restrictToRelative e ⟨w, hw⟩ = e w := rfl
    rw [← h3, h2]
    show differentialOf K (S1.denseBlock l) w = _
    have hzK : S1.denseBlock l ∈ algClosureInCompletion K := z1.2
    unfold differentialOf
    rw [dif_pos hzK, dform_apply]
    rfl
  have hC : e (S0.partialDenseDerivation q) = w z1 := by rw [← hsum, map_add, heu, zero_add, hew]
  rw [hC]
  obtain ⟨c, hc0, hc⟩ := Foliation.Curves.Local.ThickTowers.exists_norm_bound_of_mem_boundedDerivations hL15 θ hθ
  have hkey : ∀ b : algClosureInCompletion K, (b : Ω) ∈ S1.towerTopField →
      w z1 - ((S0.partialDense q (z1 - b) : algClosureInCompletion K) : Ω) = -θ ((z1 : Ω) - b) := by
    intro b hb
    have h1' : ((S0.partialDense q (z1 - b) : algClosureInCompletion K) : Ω) = S0.partialDenseDerivation q (z1 - b) := rfl
    rw [h1', ← hsum]
    simp only [Derivation.add_apply, derivationRestrictKa_apply, map_sub]
    rw [hw b hb]
    push_cast
    ring
  apply Foliation.Curves.Local.ThickTowers.mem_completionIn_of_gmaps hL2
  intro σ hσ ε hε
  have hbr : breadth S1.towerTopField (z1 : Ω) = ⊤ := h1.maxThick.2.2 _ (h1.z_mem l)
  have hpos : 0 < ε / c := div_pos hε hc0
  obtain ⟨β, hβ⟩ : ∃ β : S1.towerTopField, ‖(z1 : Ω) - β‖ < ε / c := by
    have hN : ((-Real.log (ε / c) : ℝ) : EReal) < ⊤ := EReal.coe_lt_top _
    rw [← hbr] at hN
    obtain ⟨β, hβ⟩ := lt_iSup_iff.mp hN
    refine ⟨β, ?_⟩
    by_cases h0 : (z1 : Ω) - β = 0
    · rw [h0, norm_zero]; exact hpos
    · unfold addVal at hβ
      rw [if_neg h0] at hβ
      have := EReal.coe_lt_coe_iff.1 hβ
      exact (Real.log_lt_log_iff (norm_pos_iff.2 h0) hpos).1 (by linarith)
  have hβKa : (β : Ω) ∈ algClosureInCompletion K := DenseBlockData.towerTopField_le_Ka_of_dFree S1 h1 hB β.2
  set βK : algClosureInCompletion K := ⟨β, hβKa⟩ with hβK
  have hfix : σ z1 = z1 := hσ.1 z1 (h1.z_mem l)
  refine ⟨S0.partialDense q (z1 - βK), ?_, ?_⟩
  · rw [hkey βK β.2, norm_neg]
    calc ‖θ ((z1 : Ω) - β)‖ ≤ c * ‖(z1 : Ω) - β‖ := hc _
      _ < c * (ε / c) := mul_lt_mul_of_pos_left hβ hc0
      _ = ε := by field_simp
  · have hcomm : σ (S0.partialDense q (z1 - βK)) = S0.partialDense q (z1 - σ βK) := by
      rw [← Foliation.AllRanks.Local.TerminalCase.dz_comm_of_mem_decompositionGroup S0 h0 hB hdz0 σ hσ, map_sub, hfix]
    have hσβ : ((σ βK : algClosureInCompletion K) : Ω) ∈ S1.towerTopField := DenseBlockData.isTowerTopGaloisStable_of_dFree S1 h1 hB σ hσ βK β.2
    rw [hcomm, hkey (σ βK) hσβ, norm_neg]
    have hnorm : ‖(z1 : Ω) - ((σ βK : algClosureInCompletion K) : Ω)‖ = ‖(z1 : Ω) - β‖ := by
      have := hσ.2 (z1 - βK)
      rw [map_sub, hfix] at this
      simpa using this
    calc ‖θ ((z1 : Ω) - ((σ βK : algClosureInCompletion K) : Ω))‖ ≤ c * ‖(z1 : Ω) - ((σ βK : algClosureInCompletion K) : Ω)‖ := hc _
      _ = c * ‖(z1 : Ω) - β‖ := by rw [hnorm]
      _ < c * (ε / c) := mul_lt_mul_of_pos_left hβ hc0
      _ = ε := by field_simp

end Foliation.AllRanks.Local.TerminalCase
