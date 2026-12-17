import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.StableIdealMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem eval₂Hom_injective_of_algebraicIndependent {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (hV : AlgebraicIndependent i.fieldRange v) :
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

theorem exists_eq_eval₂Hom_div_eval₂Hom {ι : Type} (i : K →ₐ[k] K') (v : ι → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (x : K') : ∃ P Q : MvPolynomial ι K,
    x = MvPolynomial.eval₂Hom (i : K →+* K') v P / MvPolynomial.eval₂Hom (i : K →+* K') v Q := by
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hgen]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  have key : ∀ r ∈ Algebra.adjoin k (Set.range i ∪ Set.range v), ∃ P : MvPolynomial ι K,
      MvPolynomial.eval₂Hom (i : K →+* K') v P = r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨f, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨MvPolynomial.C f, by simp⟩
      · exact ⟨MvPolynomial.X a, by simp⟩
    | algebraMap c => exact ⟨MvPolynomial.C (algebraMap k K c), by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, rfl⟩ := hx
      obtain ⟨Q, rfl⟩ := hy
      exact ⟨P + Q, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨P, rfl⟩ := hx
      obtain ⟨Q, rfl⟩ := hy
      exact ⟨P * Q, map_mul _ _ _⟩
  obtain ⟨P, rfl⟩ := key r hr
  obtain ⟨Q, rfl⟩ := key s hs
  exact ⟨P, Q, rfl⟩

theorem exists_algEquiv_of_algebraicIndependent_of_adjoin_eq_top {K₂ : Type u} [Field K₂] [Algebra k K₂] {ι ι' : Type} (i : K →ₐ[k] K') (v : ι → K')
    (i' : K →ₐ[k] K₂) (v' : ι' → K₂) (e : ι ≃ ι')
    (hind : AlgebraicIndependent i.fieldRange v) (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (hind' : AlgebraicIndependent i'.fieldRange v')
    (hgen' : IntermediateField.adjoin k (Set.range i' ∪ Set.range v') = ⊤) :
    ∃ κ : K' ≃ₐ[k] K₂, (∀ f, κ (i f) = i' f) ∧ ∀ a, κ (v a) = v' (e a) := by
  classical
  let φ : MvPolynomial ι K →+* K' := MvPolynomial.eval₂Hom (i : K →+* K') v
  let φ' : MvPolynomial ι K →+* K₂ := MvPolynomial.eval₂Hom (i' : K →+* K₂) (fun a => v' (e a))
  have hφ : Function.Injective φ := eval₂Hom_injective_of_algebraicIndependent i v hind
  have hφ' : Function.Injective φ' := eval₂Hom_injective_of_algebraicIndependent i' _ (hind'.comp e e.injective)
  letI : Algebra (MvPolynomial ι K) K' := φ.toAlgebra
  letI : Algebra (MvPolynomial ι K) K₂ := φ'.toAlgebra
  haveI : FaithfulSMul (MvPolynomial ι K) K' := (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  haveI : FaithfulSMul (MvPolynomial ι K) K₂ := (faithfulSMul_iff_algebraMap_injective _ _).2 hφ'
  have hgen'' : IntermediateField.adjoin k (Set.range i' ∪ Set.range (fun a => v' (e a))) = ⊤ := by
    rw [← hgen']; congr 2; ext y; simp only [Set.mem_range]
    exact ⟨fun ⟨a, h⟩ => ⟨e a, h⟩, fun ⟨a', h⟩ => ⟨e.symm a', by simpa using h⟩⟩
  haveI : IsFractionRing (MvPolynomial ι K) K' := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨P, Q, h⟩ := exists_eq_eval₂Hom_div_eval₂Hom i v hgen z; exact ⟨P, Q, h⟩
  haveI : IsFractionRing (MvPolynomial ι K) K₂ := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨P, Q, h⟩ := exists_eq_eval₂Hom_div_eval₂Hom i' _ hgen'' z; exact ⟨P, Q, h⟩
  let κR : K' ≃ₐ[MvPolynomial ι K] K₂ := IsLocalization.algEquiv (nonZeroDivisors (MvPolynomial ι K)) K' K₂
  have hκ : ∀ P, κR (φ P) = φ' P := fun P => κR.commutes P
  have hi : ∀ f, κR (i f) = i' f := by
    intro f
    have := hκ (MvPolynomial.C f)
    simpa [φ, φ'] using this
  refine ⟨AlgEquiv.ofRingEquiv (f := κR.toRingEquiv) fun c => ?_, hi, fun a => ?_⟩
  · show κR (algebraMap k K' c) = algebraMap k K₂ c
    rw [← i.commutes, hi, i'.commutes]
  · show κR (v a) = v' (e a)
    have := hκ (MvPolynomial.X a)
    simpa [φ, φ'] using this

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
