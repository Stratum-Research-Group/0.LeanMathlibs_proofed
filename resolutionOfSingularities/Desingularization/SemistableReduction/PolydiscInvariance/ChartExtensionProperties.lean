import Desingularization.SemistableReduction.PolydiscInvariance.Directions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k]

def VarsFactorThroughRatFunc : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') {s : ℕ}
  (v : Fin (s + 1) → K'), IsPureTranscendentalExtension i v → ∃ i₁ : RatFunc K →ₐ[k] K', (∀ f, i₁ (algebraMap K (RatFunc K) f) = i f) ∧
    i₁ RatFunc.X = v 0 ∧ IsPureTranscendentalExtension i₁ (fun b : Fin s => v b.succ)

def VarsSnocTrdeg : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (u : K') {j : ℕ}
  (K₀ : IntermediateField k K) (χ : Fin j → K), IsPureTranscendentalExtension i ![u] → IsPureTranscendentalExtension K₀.val χ →
  IsPureTranscendentalExtension (K₀.map i).val (Fin.snoc (α := fun _ => K') (fun a => i (χ a)) u) ∧
    Algebra.trdeg k (K₀.map i) = Algebra.trdeg k K₀

def liftCoordinateIndex {r c d r' c' d' s : ℕ} (hr : r' = r + s) (hc : c' = c) (hd : d' = d) :
    Fin r ⊕ Fin c ⊕ Fin d → Fin r' ⊕ Fin c' ⊕ Fin d' :=
  Sum.map (fun a => Fin.cast hr.symm (Fin.castAdd s a)) (Sum.map (Fin.cast hc.symm) (Fin.cast hd.symm))

def CoordinateLineExtends : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'}
  (C : LogCoordinateSystem η) (C' : LogCoordinateSystem η') (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K') (hr : C'.r = C.r + s) (hc : C'.c = C.c)
  (hd : C'.d = C.d), IsPureTranscendentalExtension i v → (∀ a, C'.x a = Fin.append (fun b => i (C.x b)) v (Fin.cast hr a)) →
  (∀ a, C'.y a = i (C.y (Fin.cast hc a))) → (∀ a, C'.W a = i (C.W (Fin.cast hd a))) →
  ∀ (l : C.CoordinateIndex) (α : SeriesAlgHom k K Unit) (α' : SeriesAlgHom k K' Unit), C.IsCoordinateTranslation l α → ExtendsFixing i v α α' →
    C'.IsCoordinateTranslation (liftCoordinateIndex hr hc hd l) α'

def ExistsCenterOfBoundedSubalgebra : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (w : Desingularization.LogRegularModels.SeminormPoint k K) (A : Subalgebra k K), w.R = ⊤ → SpansFractionField A →
  (∀ f ∈ A, w.v f ≤ 1) → ∃ ξ ∈ Desingularization.LogRegularModels.spec A, w.HasCenter ξ

def AwayIsNoetherianNormal : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (z : Subalgebra k K) (f : K), IsPoint z → f ∈ z → f ≠ 0 →
  IsNoetherianRing (away z f) ∧ IsNormal (away z f)

def ScaledDeformationPreservesCoeffs : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type} [Finite σ] {s : ℕ}
  (i : K →ₐ[k] K') (v : Fin s → K') (τ : SeriesAlgHom k K σ) (τ' : SeriesAlgHom k K' σ) (R : Subalgebra k K) (p h : K) (g : K')
  (E : Set K') (R' Z : Subalgebra k K'),
  IsPureTranscendentalExtension i v → IsPoint R → IsDeformation τ → p ∈ R → p ≠ 0 → h ∈ R → h ≠ 0 → PreservesCoeffs (rescaleSeries (fun _ => h) τ) (R : Set K) →
  MapsToUnitMultiple (R : Set K) (rescaleSeries (fun _ => h) τ) p →
  (∀ f d, coeff d (τ' (i f)) = g ^ Finsupp.degree d * i (h ^ Finsupp.degree d * coeff d (τ f))) →
  (∀ b, MapsToUnitMultiple ((⊥ : Subalgebra k K') : Set K') τ' (v b)) →
  E.Finite → Set.range v ⊆ E →
  (∀ e ∈ E, ∃ a ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, ∃ b ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t) →
  IsPoint R' → R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (R : Set K) ∪ E))) →
  R' ≤ Z → IsNoetherianRing Z → IsNormal Z → g ∈ Z → (∀ f, Desingularization.LogRegularModels.IsUnitIn R' f → Desingularization.LogRegularModels.IsUnitIn Z f) →
  (∀ f ∈ R', HasCoeffsIn (Z : Set K') (τ' f)) ∧ MapsToUnitMultiple (Z : Set K') τ' (i p * ∏ t, v t)

end Desingularization.SemistableReduction.CubeTranslations
