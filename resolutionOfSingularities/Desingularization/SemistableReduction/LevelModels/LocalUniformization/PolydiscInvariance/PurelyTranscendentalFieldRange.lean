import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateDirections
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries IntermediateField
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant.RationalFunctionExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def toFieldRange (i : K →ₐ[k] K') : K →+* i.fieldRange where
  toFun x := ⟨i x, x, rfl⟩
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem toFieldRange_surjective (i : K →ₐ[k] K') : Function.Surjective (toFieldRange i) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

theorem isPurelyTranscendentalBy_ratFuncX : IsPurelyTranscendentalBy (IsScalarTower.toAlgHom k K (RatFunc K)) ![(RatFunc.X : RatFunc K)] := by
  set i := IsScalarTower.toAlgHom k K (RatFunc K)
  refine ⟨?_, ?_⟩
  · rw [algebraicIndependent_unique_type_iff]
    show Transcendental i.fieldRange (RingHom.id (RatFunc K) RatFunc.X)
    refine Transcendental.ringHom_of_comp_eq (toFieldRange i) (RingHom.id (RatFunc K)) RatFunc.transcendental_X
      (toFieldRange_surjective i) (fun _ _ h => h) ?_
    ext x
    rfl
  · rw [eq_top_iff]
    intro f _
    set L := adjoin k (Set.range i ∪ Set.range ![(RatFunc.X : RatFunc K)])
    have hC : ∀ c : K, algebraMap K (RatFunc K) c ∈ L := fun c => subset_adjoin _ _ (Or.inl ⟨c, rfl⟩)
    have hX : (RatFunc.X : RatFunc K) ∈ L := subset_adjoin _ _ (Or.inr ⟨0, rfl⟩)
    have hP : ∀ p : Polynomial K, algebraMap (Polynomial K) (RatFunc K) p ∈ L := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        exact L.mul_mem (hC c) (L.pow_mem hX n)
    induction f using RatFunc.induction_on with
    | f p q _ => exact L.div_mem (hP p) (hP q)

theorem isPurelyTranscendentalBy_div (i : K →ₐ[k] K') (u : K') (c : K) (hV : IsPurelyTranscendentalBy i ![u]) (hc : c ≠ 0) : IsPurelyTranscendentalBy i ![u / i c] := by
  have hic : i c ≠ 0 := (map_ne_zero_iff i i.toRingHom.injective).2 hc
  refine ⟨?_, ?_⟩
  · rw [algebraicIndependent_unique_type_iff]
    have h0 := hV.1
    rw [algebraicIndependent_unique_type_iff] at h0
    intro halg
    apply h0
    have e : ((![u] : Fin 1 → K') default) = ((⟨i c, c, rfl⟩ : i.fieldRange) • ((![u / i c] : Fin 1 → K') default)) := by
      show u = i c * (u / i c)
      field_simp
    rw [e]
    exact halg.smul _
  · rw [eq_top_iff, ← hV.2, adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact subset_adjoin _ _ (Or.inl ⟨f, rfl⟩)
    · rw [Fin.fin_one_eq_zero a]
      have h1 : u / i c ∈ adjoin k (Set.range i ∪ Set.range ![u / i c]) := subset_adjoin _ _ (Or.inr ⟨0, rfl⟩)
      have h2 : i c ∈ adjoin k (Set.range i ∪ Set.range ![u / i c]) := subset_adjoin _ _ (Or.inl ⟨c, rfl⟩)
      have e : (![u] : Fin 1 → K') 0 = (u / i c) * i c := by
        show u = u / i c * i c
        field_simp
      rw [e]
      exact mul_mem h1 h2

theorem isSeparable_map_of_isSeparable_adjoin (i : K →ₐ[k] K') {ι : Type} (x : ι → K) (L : IntermediateField k K') (hL : ∀ a, i (x a) ∈ L)
    (f : K) (hf : IsSeparable (adjoin k (Set.range x)) f) : IsSeparable L (i f) := by
  set F0 := adjoin k (Set.range x)
  have hle : F0.map i ≤ L := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact hL a
  have hmem : ∀ y : F0, i y ∈ L := fun y => hle ⟨y, y.2, rfl⟩
  let φ : F0 →+* L :=
    { toFun := fun y => ⟨i y, hmem y⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hsep : ((minpoly F0 f).map φ).Separable := (show (minpoly F0 f).Separable from hf).map
  have hcomp : (algebraMap L K').comp φ = i.toRingHom.comp (algebraMap F0 K) := by
    ext y; rfl
  have hev : Polynomial.aeval (i f) ((minpoly F0 f).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    have h0 := minpoly.aeval F0 f
    rw [Polynomial.aeval_def] at h0
    have h1 := Polynomial.hom_eval₂ (minpoly F0 f) (algebraMap F0 K) (i : K →+* K') f
    rw [h0, map_zero] at h1
    exact h1.symm
  exact hsep.of_dvd (minpoly.dvd L (i f) hev)

theorem isSeparablyGenerated_sumElim_of_isPurelyTranscendentalBy (i : K →ₐ[k] K') {ι σ : Type} (v : ι → K') (x : σ → K) (hv : IsPurelyTranscendentalBy i v) (hs : IsSeparablyGenerated vk x) :
    IsSeparablyGenerated vk (Sum.elim (fun a => i (x a)) v) := by
  intro g
  set L := adjoin k (Set.range (Sum.elim (fun a => i (x a)) v))
  have hT : ∀ a, v a ∈ L := fun a => subset_adjoin _ _ ⟨Sum.inr a, rfl⟩
  have hx : ∀ a, i (x a) ∈ L := fun a => subset_adjoin _ _ ⟨Sum.inl a, rfl⟩
  have htop : (separableClosure L K').restrictScalars k = ⊤ := by
    rw [eq_top_iff, ← hv.2, adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · show i f ∈ separableClosure L K'
      rw [mem_separableClosure_iff]
      exact isSeparable_map_of_isSeparable_adjoin i x L hx f (hs f)
    · show v a ∈ separableClosure L K'
      rw [mem_separableClosure_iff]
      exact isSeparable_algebraMap (⟨v a, hT a⟩ : L)
  have hg : g ∈ (separableClosure L K').restrictScalars k := htop ▸ mem_top
  exact mem_separableClosure_iff.1 hg

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant.RationalFunctionExtension
