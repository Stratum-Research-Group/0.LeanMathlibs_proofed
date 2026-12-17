import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeparablyGeneratedMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem span_singleton_one (R : Subalgebra vk.integer K) : span R {1} = (R : Set K) := by
  ext x; rw [mem_span_singleton_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩; rw [mul_one]; exact hr
  · intro hx; exact ⟨x, hx, (mul_one x).symm⟩

theorem scalesByUnit_of_isBallTranslation (hBallPresentationProperties : BallPresentationProperties vk) (i : K →ₐ[k] K') (π : IdealSheaf vk K) (T : K') (y : Subalgebra vk.integer K)
    (z : Subalgebra vk.integer K') (hyz : y.map (i.restrictScalars vk.integer) ≤ z) (hTz : T ∈ z) {σ : Type} [Fintype σ] {x : σ → K}
    {ε : σ → Bool} {τ₀ : PowerSeriesHom vk K σ} (hL : IsLogCoordSystem π y x ε τ₀) (q : LocalPresentation vk K') (e : Fin q.N ≃ σ)
    (hq : IsBallTranslation i x ε T q e) {g : K} (hg : ScalesByUnit y τ₀ g) : ScalesByUnit z q.τ (i g) := by
  obtain ⟨u, hu, hu1, hτ⟩ := hg
  obtain ⟨u', hcu⟩ : ∃ u' : MvPowerSeries (Fin q.N) K', ∀ d,
      coeff d u' = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) u) := ⟨fun d => _, fun d => rfl⟩
  refine ⟨u', fun d => by
    rw [hcu]; exact z.mul_mem (z.pow_mem hTz _) (hyz (Subalgebra.mem_map.2 ⟨_, hu _, rfl⟩)), ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hcu, Finsupp.equivMapDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hu1, map_one]
    simp
  · ext d
    rw [hBallPresentationProperties.coef i T x ε τ₀ q e hL.move hL.tr hL.sep hq g d, hτ, coeff_C_mul, coeff_C_mul, hcu, map_mul]
    ring

theorem mapsCoeffsInto_of_isBallPresentationAt (hA : CoeffSpanProperties vk) {i : K →ₐ[k] K'} {π : IdealSheaf vk K} {V : ModelSpace vk K} {T : K'} {z : Subalgebra vk.integer K'}
    {q : LocalPresentation vk K'} (hq : IsBallPresentationAt i π V ![T] T z q)
    (hkeep : ∀ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) → ∀ p, IsBallPresentation i π y ![T] T p → MapsCoeffsInto p.τ z) :
    MapsCoeffsInto q.τ z := by
  obtain ⟨-, R, hR, hzR, p'', hp'', c, hc, hrep⟩ := hq
  have hk := hkeep R hR hzR p'' hp''
  intro f hf
  rw [hrep f]
  have h1 : HasCoeffsIn (span z {1}) (p''.τ f) := by rw [span_singleton_one]; exact hk f hf
  have := hA.coefIn_subst (S := {1}) (fun a => ⟨(hc.1 a).1, (hc.1 a).2.1⟩) h1
  rwa [span_singleton_one] at this

theorem coeff_inl_composeExpansions {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K) (s : σ₁) :
    coeff (Finsupp.single (Sum.inl s) 1) (composeExpansions τ₁ τ₂ f) = coeff (Finsupp.single s 1) (τ₁ (constantCoeff (τ₂ f))) := by
  classical
  have h1 : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl s : σ₁ ⊕ σ₂) 1)).1 = Finsupp.single s 1 := by
    ext t; rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]; simp [Finsupp.single_apply]
  have h2 : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl s : σ₁ ⊕ σ₂) 1)).2 = 0 := by
    ext t; rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]; simp [Finsupp.single_apply]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [h1, h2, coeff_zero_eq_constantCoeff_apply]

theorem coeff_inr_composeExpansions {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (h1m : IsDeformationMap τ₁)
    (f : K) (t : σ₂) :
    coeff (Finsupp.single (Sum.inr t) 1) (composeExpansions τ₁ τ₂ f) = coeff (Finsupp.single t 1) (τ₂ f) := by
  classical
  have h1 : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr t : σ₁ ⊕ σ₂) 1)).1 = 0 := by
    ext a; rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]; simp [Finsupp.single_apply]
  have h2 : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr t : σ₁ ⊕ σ₂) 1)).2 = Finsupp.single t 1 := by
    ext a; rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]; simp [Finsupp.single_apply]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [h1, h2, coeff_zero_eq_constantCoeff_apply, h1m]

theorem constantCoeff_composeExpansions {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (h1m : IsDeformationMap τ₁)
    (h2m : IsDeformationMap τ₂) (f : K) : constantCoeff (composeExpansions τ₁ τ₂ f) = f := by
  have h : (Finsupp.sumFinsuppEquivProdFinsupp (0 : (σ₁ ⊕ σ₂) →₀ ℕ)) = (0, 0) := by
    ext a <;> simp
  rw [← coeff_zero_eq_constantCoeff_apply]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [h]
  simp only [coeff_zero_eq_constantCoeff_apply]
  rw [h2m, h1m]

def wordFirstVar (t q : LocalPresentation vk K) (s : Fin t.N) : (expansionOfList [t, q]).σ := Sum.inl s
def wordSecondVar (t q : LocalPresentation vk K) (a : Fin q.N) : (expansionOfList [t, q]).σ := Sum.inr (Sum.inl a)

theorem coeff_wordFirstVar_expansionOfList_pair (t q : LocalPresentation vk K) (f : K) (s : Fin t.N) :
    coeff (Finsupp.single (wordFirstVar t q s) 1) ((expansionOfList [t, q]).τ f) = coeff (Finsupp.single s 1) (t.τ f) := by
  refine (coeff_inl_composeExpansions (K := K) t.τ (expansionOfList [q]).τ f s).trans ?_
  congr 2
  show constantCoeff (composeExpansions q.τ (expansionOfList []).τ f) = f
  exact constantCoeff_composeExpansions _ _ q.id0 (fun g => by show constantCoeff (C g) = g; simp) f

theorem coeff_wordSecondVar_expansionOfList_pair (t q : LocalPresentation vk K) (f : K) (a : Fin q.N) :
    coeff (Finsupp.single (wordSecondVar t q a) 1) ((expansionOfList [t, q]).τ f) = coeff (Finsupp.single a 1) (q.τ f) := by
  refine (coeff_inr_composeExpansions (K := K) t.τ (expansionOfList [q]).τ t.id0 f (Sum.inl a : (expansionOfList [q]).σ)).trans ?_
  exact (coeff_inl_composeExpansions (K := K) q.τ (expansionOfList []).τ f a).trans (by congr 2)
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AdmissibleMoves
