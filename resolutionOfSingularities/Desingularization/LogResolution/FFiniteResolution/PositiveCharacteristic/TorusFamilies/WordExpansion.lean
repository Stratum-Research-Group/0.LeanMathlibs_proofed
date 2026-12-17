import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PthPowerGeneration
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spanIn_singleton_one (R : Subalgebra k K) : spanIn R {1} = (R : Set K) := by
  ext x
  rw [mem_spanIn_singleton_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [mul_one]
    exact hr
  · intro hx
    exact ⟨x, hx, (mul_one x).symm⟩

theorem isUnitMultiple_map_of_isBallTranslation (hBallTranslationProperties : BallTranslationProperties k) (i : K →ₐ[k] K') (π : IdealSheaf k K) (T : K') (y : Subalgebra k K)
    (z : Subalgebra k K') (hyz : y.map i ≤ z) (hTz : T ∈ z) {σ : Type} [Fintype σ] {x : σ → K}
    {ε : σ → Bool} {τ₀ : PowerSeriesHom k K σ} (hL : IsLogCoordinateSystem π y x ε τ₀) (q : LocalPresentation k K') (e : Fin q.N ≃ σ)
    (hq : IsBallTranslation i x ε T q e) {g : K} (hg : IsUnitMultiple y τ₀ g) : IsUnitMultiple z q.τ (i g) := by
  obtain ⟨u, hu, hu1, hτ⟩ := hg
  obtain ⟨u', hcu⟩ : ∃ u' : MvPowerSeries (Fin q.N) K', ∀ d,
      coeff d u' = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) u) :=
    ⟨fun d => _, fun d => rfl⟩
  refine ⟨u', fun d => by
    rw [hcu]
    exact z.mul_mem (z.pow_mem hTz _) (hyz (Subalgebra.mem_map.2 ⟨_, hu _, rfl⟩)), ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hcu, Finsupp.equivMapDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hu1, map_one]
    simp
  · ext d
    rw [hBallTranslationProperties.coef i T x ε τ₀ q e hL.move hL.tr hL.sep hq g d, hτ, coeff_C_mul, coeff_C_mul, hcu,
      map_mul]
    ring

theorem preserves_of_isBallPresentationAt (hA : PowerSeriesMapProperties k) {i : K →ₐ[k] K'} {π : IdealSheaf k K} {V : BirationalSpace k K} {T : K'}
    {z : Subalgebra k K'}
    {q : LocalPresentation k K'} (hq : IsBallPresentationAt i π V ![T] T z q)
    (hkeep : ∀ y ∈ V, Dominates z (y.map i) → ∀ p, IsBallPresentation i π y ![T] T p → Preserves p.τ z) :
    Preserves q.τ z := by
  obtain ⟨-, R, hR, hzR, p'', hp'', c, hc, hrep⟩ := hq
  have hk := hkeep R hR hzR p'' hp''
  intro f hf
  rw [hrep f]
  have h1 : HasCoeffsIn (spanIn z {1}) (p''.τ f) := by
    rw [spanIn_singleton_one]
    exact hk f hf
  have h2 := hA.coefIn_subst (S := {1}) (fun a => hc.1 a) h1
  rwa [spanIn_singleton_one] at h2

theorem coeff_inl_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (f : K) (s : σ₁) :
    coeff (Finsupp.single (Sum.inl s) 1) (compExpansion τ₁ τ₂ f) =
      coeff (Finsupp.single s 1) (τ₁ (constantCoeff (τ₂ f))) := by
  classical
  have h1 : (Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.single (Sum.inl s : σ₁ ⊕ σ₂) 1)).1 = Finsupp.single s 1 := by
    ext t
    rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]
    simp [Finsupp.single_apply]
  have h2 : (Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.single (Sum.inl s : σ₁ ⊕ σ₂) 1)).2 = 0 := by
    ext t
    rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]
    simp [Finsupp.single_apply]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [h1, h2, coeff_zero_eq_constantCoeff_apply]

theorem coeff_inr_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (h1m : IsConstantCoeffSection τ₁) (f : K) (t : σ₂) :
    coeff (Finsupp.single (Sum.inr t) 1) (compExpansion τ₁ τ₂ f) = coeff (Finsupp.single t 1) (τ₂ f) := by
  classical
  have h1 : (Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.single (Sum.inr t : σ₁ ⊕ σ₂) 1)).1 = 0 := by
    ext a
    rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]
    simp [Finsupp.single_apply]
  have h2 : (Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.single (Sum.inr t : σ₁ ⊕ σ₂) 1)).2 = Finsupp.single t 1 := by
    ext a
    rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]
    simp [Finsupp.single_apply]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [h1, h2, coeff_zero_eq_constantCoeff_apply, h1m]

theorem constantCoeff_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (h1m : IsConstantCoeffSection τ₁) (h2m : IsConstantCoeffSection τ₂) (f : K) : constantCoeff (compExpansion τ₁ τ₂ f) = f := by
  have h : (Finsupp.sumFinsuppEquivProdFinsupp (0 : (σ₁ ⊕ σ₂) →₀ ℕ)) = (0, 0) := by
    ext a <;> simp
  rw [← coeff_zero_eq_constantCoeff_apply]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = _
  rw [h]
  simp only [coeff_zero_eq_constantCoeff_apply]
  rw [h2m, h1m]

def wordTorusVar (t q : LocalPresentation k K) (s : Fin t.N) : (wordExpansion [t, q]).σ := Sum.inl s

def wordBallVar (t q : LocalPresentation k K) (a : Fin q.N) : (wordExpansion [t, q]).σ := Sum.inr (Sum.inl a)

theorem coeff_wordTorusVar_wordExpansion (t q : LocalPresentation k K) (f : K) (s : Fin t.N) :
    coeff (Finsupp.single (wordTorusVar t q s) 1) ((wordExpansion [t, q]).τ f) =
      coeff (Finsupp.single s 1) (t.τ f) := by
  refine (coeff_inl_compExpansion (K := K) t.τ (wordExpansion [q]).τ f s).trans ?_
  congr 2
  show constantCoeff (compExpansion q.τ (wordExpansion []).τ f) = f
  exact constantCoeff_compExpansion _ _ q.id0 (fun g => by show constantCoeff (C g) = g; simp) f

theorem coeff_wordBallVar_wordExpansion (t q : LocalPresentation k K) (f : K) (a : Fin q.N) :
    coeff (Finsupp.single (wordBallVar t q a) 1) ((wordExpansion [t, q]).τ f) =
      coeff (Finsupp.single a 1) (q.τ f) := by
  refine (coeff_inr_compExpansion (K := K) t.τ (wordExpansion [q]).τ t.id0 f (Sum.inl a : (wordExpansion [q]).σ)).trans ?_
  exact (coeff_inl_compExpansion (K := K) q.τ (wordExpansion []).τ f a).trans (by congr 2)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
