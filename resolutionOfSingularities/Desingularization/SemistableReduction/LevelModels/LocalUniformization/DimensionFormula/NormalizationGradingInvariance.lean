import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TorusActionOnDirectSum
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LinearExtensionDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationGradingInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization MvPowerSeries
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ} {G : TorusGrading vk K j}

theorem exists_eq_sum_component_mem {A : Subalgebra vk.integer K} (hA : G.IsHomogeneousSubalgebra A) {x : K} (hx : x ∈ A) :
    ∃ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K), (∀ l, c l ∈ G.pc l ∧ c l ∈ A) ∧ x = ∑ l ∈ s, c l := by
  have h1 := hA (show x ∈ Subalgebra.toSubmodule A from hx)
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h1
  exact ⟨f.support, f, fun l => ⟨(hf l).1, (hf l).2⟩, rfl⟩

def neg (G : TorusGrading vk K j) : TorusGrading vk K j where
  pc l := G.pc (-l)
  one := by simpa using G.one
  mul l l' x y hx hy := by
    show x * y ∈ G.pc (-(l + l'))
    rw [neg_add]; exact G.mul _ _ x y hx hy
  inv l x hx := G.inv _ x hx
  indep := G.indep.comp neg_injective
  frac x := by
    have e : (⨆ l, G.pc (-l)) = ⨆ l, G.pc l := (Equiv.neg (Fin j → ℤ)).iSup_comp (g := G.pc)
    show ∃ a ∈ ⨆ l, G.pc (-l), ∃ b ∈ ⨆ l, G.pc (-l), b ≠ 0 ∧ x = a / b
    rw [e]; exact G.frac x

theorem coeff_mem_of_isHomogeneousSubalgebra {A : Subalgebra vk.integer K} (hA : G.IsHomogeneousSubalgebra A) (τ : K →ₐ[k] MvPowerSeries (Fin j) K)
    (w : (Fin j → ℤ) → (Fin j → ℤ)) (hτ : ∀ l, ∀ f ∈ G.pc l, τ f = C f * Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.character K (w l))
    {a : K} (ha : a ∈ A) (d : Fin j →₀ ℕ) : coeff d (τ a) ∈ A := by
  obtain ⟨s, c, hc, rfl⟩ := exists_eq_sum_component_mem hA ha
  rw [map_sum, map_sum]
  refine Subalgebra.sum_mem _ fun l _ => ?_
  rw [hτ l _ (hc l).1, coeff_C_mul]
  exact A.mul_mem (hc l).2 (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.coeff_character_mem A _ d)

theorem evalCoeffsRingHom_prodOneAddXPow (τ : K →+* MvPowerSeries (Fin j) K) (a : Fin j → ℕ) :
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree.evalCoeffsRingHom τ (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.prodOneAddXPow K a) = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.prodOneAddXPow K a := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.prodOneAddXPow, map_prod, map_pow, map_add, map_one, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree.evalCoeffsRingHom_X]

theorem evalCoeffsRingHom_character (τ : K →+* MvPowerSeries (Fin j) K) (l : Fin j → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree.evalCoeffsRingHom τ (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.character K l) = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.character K l := by
  have e := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.character_mul_prodOneAddXPow K l
  have e1 := congrArg (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree.evalCoeffsRingHom τ) e
  rw [map_mul, evalCoeffsRingHom_prodOneAddXPow, evalCoeffsRingHom_prodOneAddXPow] at e1
  exact (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.isUnit_prodOneAddXPow K _).mul_right_cancel (e1.trans e.symm)

theorem evalCoeffsRingHom_torusAlgHom_neg (G : TorusGrading vk K j) (y : K) :
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree.evalCoeffsRingHom (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom G : K →+* MvPowerSeries (Fin j) K)
      (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom (neg G) y) = C y := by
  set τ : K →+* MvPowerSeries (Fin j) K := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom G : K →+* MvPowerSeries (Fin j) K) with hτdef
  let φ : K →ₐ[k] MvPowerSeries (Fin j) K :=
    AlgHom.mk ((Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree.evalCoeffsRingHom τ).comp (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom (neg G) : K →+* MvPowerSeries (Fin j) K))
      (by
        intro r
        show Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree.evalCoeffsRingHom τ (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom (neg G) (algebraMap k K r)) = algebraMap k _ r
        rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree.evalCoeffsRingHom_C]
        have h1 := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom G).commutes r
        rw [MvPowerSeries.algebraMap_apply] at h1
        exact h1)
  let ψ : K →ₐ[k] MvPowerSeries (Fin j) K := (Algebra.ofId K (MvPowerSeries (Fin j) K)).restrictScalars k
  have hψ : ∀ f, ψ f = C f := fun f => by
    simp only [ψ, AlgHom.restrictScalars_apply, Algebra.ofId_apply]
    rfl
  have hφ : φ = ψ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.algHom_ext_torusGrading G φ ψ (fun l f hf => by
    rw [hψ]
    show Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree.evalCoeffsRingHom τ (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom (neg G) f) = C f
    have hf' : f ∈ (neg G).pc (-l) := by show f ∈ G.pc (-(-l)); rwa [neg_neg]
    rw [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom_of_mem_component (neg G) (-l) f hf', map_mul, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree.evalCoeffsRingHom_C, evalCoeffsRingHom_character, hτdef,
      RingHom.coe_coe, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.torusAlgHom_of_mem_component G l f hf, mul_assoc, ← Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.character_add, add_neg_cancel,
      Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.character_zero, mul_one])
  have := DFunLike.congr_fun hφ y
  rw [hψ] at this
  exact this

theorem of_normalizationFinite (hN : NormalizationFinite vk) (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties vk) : NormalizationGradingInvariant vk := by
  classical
  intro K _ _ j G A hA hfg hfrac
  have hfrac0 := hfrac
  have memN : ∀ {x : K}, x ∈ GlobalPrincipalization.normalization A ↔ IsIntegral A x := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff
  have hAN : ∀ {x : K}, x ∈ A → x ∈ GlobalPrincipalization.normalization A := fun {x} hx =>
    memN.2 (by simpa using isIntegral_algebraMap (R := A) (A := K) (x := (⟨x, hx⟩ : A)))
  obtain ⟨_, T, hT, hNormEqSpan⟩ := hN hfg hfrac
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
      rw [hNormEqSpan] at this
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
    have := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.mem_of_coeff_sum_C_mul_character_mem M s c (fun l => l) hinj key l hl
    exact this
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
    have := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties.mem_of_coeff_sum_C_mul_character_mem _ s' (fun l => e l * (c m)⁻¹) (fun l => l + -m) hinj key l hl
    exact this
  rw [hxsum]
  exact Submodule.sum_mem _ fun l hl =>
    Submodule.mem_iSup_of_mem (l + -m) ⟨hpc l, hyN l hl⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationGradingInvariant
