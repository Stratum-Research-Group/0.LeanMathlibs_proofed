import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.ReductionProperties
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TiltAlgClosed.AlgClosedTilt
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TiltSubring.CompletedAlgebraicClosureTilt
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

section
variable (p : ℕ) {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
  {Ωf : Type u} [Field Ωf] (wf : Valuation Ωf ℝ≥0) (sh : Ωf →*₀ Ω)

noncomputable def root (N : ℕ) (z : Ωf) : Ωf := Function.invFun (fun y : Ωf => y ^ p ^ N) z

noncomputable def comparison (N : ℕ) (z : Ωf) : Ω := sh (root p N z)

noncomputable def level (K : IntermediateField k Ω) {n : ℕ} (τf : Fin n → Ωf) (N : ℕ) : IntermediateField k Ω :=
  K ⊔ adjoin k (Set.range fun i => comparison p sh N (τf i))

def IsFlatOverValuationRing (K : IntermediateField k Ω) {n : ℕ} (τf : Fin n → Ωf) : Set Ωf :=
  {z | wf z ≤ 1 ∧ ∀ N, ∃ a ∈ level p sh K τf N, w (comparison p sh N z - a) ^ 2 ≤ w (p : Ω)}

theorem flatValuationRing_mono {K L : IntermediateField k Ω} (h : K ≤ L) {n : ℕ} (τf : Fin n → Ωf) :
    IsFlatOverValuationRing p w wf sh K τf ⊆ IsFlatOverValuationRing p w wf sh L τf := fun _ hz =>
  ⟨hz.1, fun N => let ⟨a, ha, h'⟩ := hz.2 N; ⟨a, sup_le_sup_right h _ ha, h'⟩⟩

structure TiltingDatum (E : ℝ≥0) (K : IntermediateField k Ω) {n : ℕ} (τf : Fin n → Ωf) {kf : Subfield Ωf}
    (LL : IntermediateField kf Ωf) : Prop where
  ring : ∀ z, wf z ≤ 1 → (z ∈ LL ↔ z ∈ IsFlatOverValuationRing p w wf sh K τf)
  closed : ∀ z, (∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ LL, wf (z - y) < ε) → z ∈ LL
  onto : ∀ N, ∀ a ∈ level p sh K τf N, w a ≤ 1 → ∃ z ∈ IsFlatOverValuationRing p w wf sh K τf, w (comparison p sh N z - a) ^ 2 ≤ w (p : Ω)
  der : ∃ (t : Fin n → LL) (d : Fin n → Derivation kf LL LL), (∀ i, (t i : Ωf) = τf i) ∧
    (∀ i j, d i (t j) = if i = j then t j else 0) ∧ ∀ i (g : LL), wf (d i g : Ωf) ≤ E * wf (g : Ωf)
  pbasis : ∀ z ∈ LL, ∃ c : (Fin n → Fin p) → Ωf, (∀ a, c a ∈ LL) ∧ z = ∑ a, c a ^ p * ∏ i, τf i ^ (a i : ℕ)

def IsModel (K : IntermediateField k Ω) {kf : Subfield Ωf} (LL Lf : IntermediateField kf Ωf) : Prop :=
  IsValuedFunctionFieldOverGround kf (restrict wf Lf) ∧ IsBroad wf Lf ∧ Lf ≤ LL ∧ (∀ z ∈ LL, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ Lf, wf (z - y) < ε) ∧
    Algebra.trdeg kf Lf = Algebra.trdeg k K ∧ rationalRank kf (restrict wf Lf) = rationalRank k (restrict w K) ∧
    residueTranscendenceDegree kf (restrict wf Lf) = residueTranscendenceDegree k (restrict w K)

end

theorem root_eq (p : ℕ) [Fact p.Prime] {Ωf : Type u} [Field Ωf] [CharP Ωf p] [PerfectRing Ωf p] (N : ℕ) (z : Ωf) :
    root p N z = TiltOfAlgebraicClosure.root p N z := by
  have hinj : Function.Injective (fun y : Ωf => y ^ p ^ N) := fun a b h => iterateFrobenius_inj Ωf p N (by simpa [iterateFrobenius_def] using h)
  have h := Function.leftInverse_invFun hinj (TiltOfAlgebraicClosure.root p N z)
  simpa [root, TiltOfAlgebraicClosure.pthRoot_pow] using h

def ExistsTiltingDatumForAll (X : ∀ (_ : ℕ) (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (_ : Valuation Ω ℝ≥0)
    (Ωf : Type u) [Field Ωf] (_ : Valuation Ωf ℝ≥0) (_ : Ωf →*₀ Ω) (_ : Subfield Ωf), Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharZero k] (Ω : Type u) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) [Tilting.MixedCharValuedField p w], Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) →
    X p k Ω w (Tilting.tiltMaximalIdeal p w) (Tilting.tiltFieldValuation p w) (Tilting.untiltField p w) (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k)

def HausdorffProperty : Prop := ExistsTiltingDatumForAll.{u} fun p k _ Ω _ _ w Ωf _ wf sh kf =>
  ∀ (K : IntermediateField k Ω) (n : ℕ) (τ : Fin n → valuationRing w K) (E : ℝ≥0), IsValuedFunctionFieldOverGround k (restrict w K) → IsGoodBasis w E K τ → IsSmall w p n E →
    ∀ τf : Fin n → Ωf, (∀ i, sh (τf i) = τ i) → ∃ LL : IntermediateField kf Ωf, TiltingDatum p w wf sh E K τf LL

def AbhyankarProperty : Prop := ExistsTiltingDatumForAll.{u} fun p k _ Ω _ _ w Ωf _ wf sh kf =>
  ∀ (K : IntermediateField k Ω) (n : ℕ) (τ : Fin n → valuationRing w K) (E : ℝ≥0), IsValuedFunctionFieldOverGround k (restrict w K) → IsGoodBasis w E K τ → IsSmall w p n E →
    ∀ τf : Fin n → Ωf, (∀ i, sh (τf i) = τ i) → ∀ LL : IntermediateField kf Ωf, TiltingDatum p w wf sh E K τf LL →
      ∃ Lf : IntermediateField kf Ωf, IsModel w wf K LL Lf

def ApproximationProperty : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] (Ω : Type u) [Field Ω] [CharP Ω p] [Algebra k Ω] [IsAlgClosed Ω]
    (w : Valuation Ω ℝ≥0), Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) →
    ∀ K : IntermediateField k Ω, IsValuedFunctionFieldOverGround k (restrict w K) → IsBroad w K → ∀ δ : ℝ≥0, δ < 1 →
      ∃ C : LocalUniformization.MonomialChart w K, δ < C.expNegEpsilon ∧ δ < w (algebraMap k Ω C.π)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications
