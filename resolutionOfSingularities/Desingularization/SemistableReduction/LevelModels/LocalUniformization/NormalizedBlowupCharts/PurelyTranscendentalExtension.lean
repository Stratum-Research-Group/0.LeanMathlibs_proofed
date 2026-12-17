import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CellDecompositions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' Kc : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc]
  {ι : Type}

theorem eval₂Hom_injective_of_algebraicIndependent (i : K →ₐ[k] K') (v : ι → K') (hV : AlgebraicIndependent i.fieldRange v) :
    Function.Injective (MvPolynomial.eval₂Hom (i : K →+* K') v) := by
  let g : K →+* i.fieldRange :=
    { toFun := fun f => ⟨i f, (AlgHom.mem_fieldRange).2 ⟨f, rfl⟩⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun a b => Subtype.ext (map_mul i a b)
      map_zero' := Subtype.ext (map_zero i)
      map_add' := fun a b => Subtype.ext (map_add i a b) }
  have hg : Function.Injective g := fun a b h => i.toRingHom.injective (congrArg Subtype.val h)
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h1 : MvPolynomial.aeval v (MvPolynomial.map g P) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact hP
  have h2 := hV.eq_zero_of_aeval_eq_zero _ h1
  exact MvPolynomial.map_injective g hg (by rw [h2, map_zero])

theorem exists_eval₂_eq_of_mem_adjoin {x : K'} (i : K →ₐ[k] K') (v : ι → K') (hx : x ∈ Algebra.adjoin k (Set.range i ∪ Set.range v)) :
    ∃ P : MvPolynomial ι K, MvPolynomial.eval₂ (i : K →+* K') v P = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨MvPolynomial.C f, by simp⟩
    · exact ⟨MvPolynomial.X a, by simp⟩
  | algebraMap c =>
    exact ⟨MvPolynomial.C (algebraMap k K c), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P * Q, by simp⟩

theorem exists_eq_eval₂_div_eval₂ (i : K →ₐ[k] K') (v : ι → K') (hV : IsPurelyTranscendentalBy i v) (x : K') : ∃ P Q : MvPolynomial ι K,
    x = MvPolynomial.eval₂ (i : K →+* K') v P / MvPolynomial.eval₂ (i : K →+* K') v Q := by
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV.2]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  obtain ⟨P, rfl⟩ := exists_eval₂_eq_of_mem_adjoin i v hr
  obtain ⟨Q, rfl⟩ := exists_eval₂_eq_of_mem_adjoin i v hs
  exact ⟨P, Q, rfl⟩

theorem exists_algHom_extend_of_isPurelyTranscendentalBy (ic : K →ₐ[k] Kc) (μ : ι → Kc) (i₁ : K →ₐ[k] K') (w : ι → K') (hc : IsPurelyTranscendentalBy ic μ)
    (hw : AlgebraicIndependent i₁.fieldRange w) :
    ∃ κ : Kc →ₐ[k] K', (∀ f, κ (ic f) = i₁ f) ∧ ∀ b, κ (μ b) = w b := by
  letI : Algebra (MvPolynomial ι K) Kc := (MvPolynomial.eval₂Hom (ic : K →+* Kc) μ).toAlgebra
  have hinj := eval₂Hom_injective_of_algebraicIndependent ic μ hc.1
  haveI : FaithfulSMul (MvPolynomial ι K) Kc := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : IsFractionRing (MvPolynomial ι K) Kc := IsFractionRing.of_field _ Kc (fun z => by
    obtain ⟨P, Q, h⟩ := exists_eq_eval₂_div_eval₂ ic μ hc z
    exact ⟨P, Q, h⟩)
  have hg := eval₂Hom_injective_of_algebraicIndependent i₁ w hw
  let κ0 : Kc →+* K' := IsFractionRing.lift hg
  have hκ0 : ∀ P, κ0 (MvPolynomial.eval₂Hom (ic : K →+* Kc) μ P) = MvPolynomial.eval₂Hom (i₁ : K →+* K') w P :=
    fun P => IsFractionRing.lift_algebraMap hg P
  refine ⟨{ κ0 with commutes' := fun c => ?_ }, fun f => ?_, fun b => ?_⟩
  · have h1 := hκ0 (MvPolynomial.C (algebraMap k K c))
    simp only [MvPolynomial.eval₂Hom_C, RingHom.coe_coe, AlgHom.commutes] at h1
    exact h1
  · have h1 := hκ0 (MvPolynomial.C f)
    simp only [MvPolynomial.eval₂Hom_C, RingHom.coe_coe] at h1
    exact h1
  · have h1 := hκ0 (MvPolynomial.X b)
    simp only [MvPolynomial.eval₂Hom_X'] at h1
    exact h1
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
