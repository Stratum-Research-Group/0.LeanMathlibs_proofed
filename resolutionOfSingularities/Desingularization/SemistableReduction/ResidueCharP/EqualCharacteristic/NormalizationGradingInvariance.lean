import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizationGradingInvariance
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TaylorExpansionStability
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationGrading
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationGradingInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization MvPowerSeries
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem normalizationGradingInvariant_of_taylorExpansionStable (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) (hK : Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.TaylorExpansionStable vk K) : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationGradingInvariant vk K := by
  classical
  intro j G A hA hfg hfrac
  have hfrac0 := hfrac
  have memN : ∀ {x : K}, x ∈ GlobalPrincipalization.normalization A ↔ IsIntegral A x := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff
  have hAN : ∀ {x : K}, x ∈ A → x ∈ GlobalPrincipalization.normalization A := fun {x} hx =>
    memN.2 (by simpa using isIntegral_algebraMap (R := A) (A := K) (x := (⟨x, hx⟩ : A)))
  obtain ⟨_, T, hT, hNormalizationEq⟩ := hN hfg hfrac
  choose a ha b hb hb0 hab using hfrac
  set d : K := ∏ t ∈ hT.toFinset, b t with hd_def
  have hdA : d ∈ A := Subalgebra.prod_mem _ fun t _ => hb t
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hb0 t
  have hdT : ∀ t ∈ T, d * t ∈ A := by
    intro t ht
    have ht' : t ∈ hT.toFinset := hT.mem_toFinset.2 ht
    rw [hd_def, ← Finset.prod_erase_mul _ _ ht', mul_assoc]
    have : b t * t = a t := by rw [mul_comm]; exact (eq_div_iff (hb0 t)).1 (hab t)
    rw [this]
    exact A.mul_mem (Subalgebra.prod_mem _ fun t' _ => hb t') (ha t)
  have hdN : ∀ y ∈ GlobalPrincipalization.normalization A, d * y ∈ A := by
    intro y hy
    have hy' : y ∈ Submodule.span A T := by
      have : y ∈ (GlobalPrincipalization.normalization A : Set K) := hy
      rw [hNormalizationEq] at this
      exact this
    clear hy
    induction hy' using Submodule.span_induction with
    | mem x hx => exact hdT x hx
    | zero => rw [mul_zero]; exact A.zero_mem
    | add x y _ _ h1 h2 => rw [mul_add]; exact A.add_mem h1 h2
    | smul r x _ h1 =>
      rw [Algebra.smul_def, mul_left_comm]
      exact A.mul_mem r.2 h1
  have hτ : ∀ l, ∀ f ∈ G.pc l, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom G f = C f * Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.character K l :=
    fun l f hf => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom_of_mem_component G l f hf
  have hτ' : ∀ l, ∀ f ∈ G.pc l, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom (neg G) f = C f * Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.character K (-l) :=
    fun l f hf => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom_of_mem_component (neg G) (-l) f (by show f ∈ G.pc (-(-l)); rwa [neg_neg])
  have kA : ∀ x ∈ A, ∀ e, coeff e (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom G x) ∈ A :=
    fun x hx e => coeff_mem_of_isHomogeneousSubalgebra hA _ (fun l => l) hτ hx e
  have kA' : ∀ x ∈ A, ∀ e, coeff e (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom (neg G) x) ∈ A :=
    fun x hx e => coeff_mem_of_isHomogeneousSubalgebra hA _ (fun l => -l) hτ' hx e
  have kN : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom G) (GlobalPrincipalization.normalization A : Set K) :=
    hK.mapsCoeffsInto_normalization (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom G) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.constantCoeff_torusAlgHom G) hfg hfrac0 (fun f hf e => hAN (kA f hf e))
  have kN' : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom (neg G)) (GlobalPrincipalization.normalization A : Set K) :=
    hK.mapsCoeffsInto_normalization (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom (neg G)) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.constantCoeff_torusAlgHom (neg G)) hfg hfrac0
      (fun f hf e => hAN (kA' f hf e))
  obtain ⟨s, c, hc, hds⟩ := exists_eq_sum_component_mem hA hdA
  have hcN : ∀ l ∈ s, ∀ y ∈ GlobalPrincipalization.normalization A, c l * y ∈ A := by
    intro l hl y hy
    let M : AddSubgroup K :=
      { carrier := {z | z * y ∈ A}
        add_mem' := fun {a b} ha hb => by
          show (a + b) * y ∈ A
          rw [add_mul]; exact A.add_mem ha hb
        zero_mem' := by
          show (0 : K) * y ∈ A
          rw [zero_mul]; exact A.zero_mem
        neg_mem' := fun {a} ha => by
          show -a * y ∈ A
          rw [neg_mul]; exact A.neg_mem ha }
    have hinj : Set.InjOn (fun l : Fin j → ℤ => l) (s : Set (Fin j → ℤ)) := fun _ _ _ _ h => h
    have key : ∀ e, coeff e (∑ l ∈ s, C (c l) * Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.character K ((fun l : Fin j → ℤ => l) l)) ∈ M := by
      intro e
      show coeff e (∑ l ∈ s, C (c l) * Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.character K l) * y ∈ A
      have e1 : ∑ l ∈ s, C (c l) * Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.character K l = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom G d := by
        rw [hds, map_sum]; exact Finset.sum_congr rfl fun l _ => (hτ l _ (hc l).1).symm
      have e2 : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom G d * C y = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree.evalCoeffsRingHom
          (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom G : K →+* MvPowerSeries (Fin j) K) (C d * Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom (neg G) y) := by
        rw [map_mul, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree.evalCoeffsRingHom_C, evalCoeffsRingHom_torusAlgHom_neg]
        rfl
      rw [e1, ← coeff_mul_C, e2, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree.coeff_evalCoeffsRingHom]
      refine Subalgebra.sum_mem _ fun p _ => kA _ ?_ p.1
      rw [coeff_C_mul]
      exact hdN _ (kN' y hy p.2)
    exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.mem_of_coeff_sum_C_mul_character_mem M s c (fun l => l) hinj key l hl
  obtain ⟨m, hms, hm0⟩ : ∃ m ∈ s, c m ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hds]; exact hd0)
  have hmpc := (hc m).1
  unfold TorusGrading.IsHomogeneousSubalgebra
  intro x hx
  have hxN : x ∈ GlobalPrincipalization.normalization A := hx
  obtain ⟨s', e, he, hes⟩ := exists_eq_sum_component_mem hA (hcN m hms x hxN)
  have hxsum : x = ∑ l ∈ s', e l * (c m)⁻¹ := by
    rw [← Finset.sum_mul, ← hes, mul_comm (c m) x, mul_assoc, mul_inv_cancel₀ hm0, mul_one]
  have hpc : ∀ l, e l * (c m)⁻¹ ∈ G.pc (l + -m) := fun l => G.mul _ _ _ _ (he l).1 (G.inv m _ hmpc)
  have hyN : ∀ l ∈ s', e l * (c m)⁻¹ ∈ GlobalPrincipalization.normalization A := by
    have hinj : Set.InjOn (fun l : Fin j → ℤ => l + -m) (s' : Set (Fin j → ℤ)) := by
      intro a _ b _ h
      simpa using h
    have key : ∀ d', coeff d' (∑ l ∈ s', C (e l * (c m)⁻¹) *
        Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.character K ((fun l : Fin j → ℤ => l + -m) l)) ∈
        (Subalgebra.toSubmodule (GlobalPrincipalization.normalization A)).toAddSubgroup := by
      intro d'
      have e1 : ∑ l ∈ s', C (e l * (c m)⁻¹) * Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.character K (l + -m) = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom G x := by
        conv_rhs => rw [hxsum]
        rw [map_sum]; exact Finset.sum_congr rfl fun l _ => (hτ _ _ (hpc l)).symm
      show coeff d' (∑ l ∈ s', C (e l * (c m)⁻¹) * Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.character K (l + -m)) ∈ GlobalPrincipalization.normalization A
      rw [e1]; exact kN x hxN d'
    intro l hl
    exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.mem_of_coeff_sum_C_mul_character_mem _ s' (fun l => e l * (c m)⁻¹) (fun l => l + -m) hinj key l hl
  rw [hxsum]
  exact Submodule.sum_mem _ fun l hl =>
    Submodule.mem_iSup_of_mem (l + -m) ⟨hpc l, hyN l hl⟩

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationGrading
