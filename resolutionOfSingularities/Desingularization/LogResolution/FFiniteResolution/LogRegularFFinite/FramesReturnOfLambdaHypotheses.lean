import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.WallRelativeEquivalence
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.CodimensionBounds.ChainMovesConstants
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullPresentation
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def NullExtensionFrameProperties : Prop := ∀ {e : ℕ} (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (D : ℕ) (B : LocalizedFrame k)
    (M M₀ N₁ : ℕ) (C : LocalizedFrame k) (i : B.K →ₐ[k] C.K) (lam : C.K) (F' : TorusVarietyWithBoundary k C.K C.j) (c'' : PresentationChain F' F'.X)
    (hpp : BoundaryIdealPrincipal F'), IsNullFrameOver k s δ D B M M₀ N₁ C i lam F' c'' →
  (∀ R ∈ F'.X, lam ∈ monomials (pullback F'.X F'.π) R) ∧
  (∀ m, B.HasCodimLE m → LocalizedFrame.HasCodimLE (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k) m) ∧
  LocalizedFrame.IsStable (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k) (principalIdeal lam) ∧
  LocalizedFrame.IsStable (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k) (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k))

namespace PolynomialApproximationChart

section
variable {k : Type u} [Field k]

private theorem exists_mem_left_of_forall₂_of_mem_right {α β : Type*} {r : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ → ∀ {b}, b ∈ l₂ → ∃ a ∈ l₁, r a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hr ht, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hra⟩ := exists_mem_left_of_forall₂_of_mem_right ht h
      exact ⟨a, List.mem_cons_of_mem _ ha, hra⟩

theorem essFiniteType_of_isAffineChart {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} (h : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A) :
    Algebra.EssFiniteType k K := by
  obtain ⟨σ, hσ⟩ := h.1
  refine ⟨σ, (Algebra.essFiniteType_cond_iff k K σ).2 fun x => ?_⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := h.2.1 x
  refine ⟨b, hσ ▸ hb, IsUnit.mk0 b hb0, ?_⟩
  rw [div_mul_cancel₀ a hb0]
  exact hσ ▸ ha

theorem essFiniteType_of_torusVarietyWithBoundary {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) :
    Algebra.EssFiniteType k K := by
  obtain ⟨⟨s, -, ⟨A, hA⟩, hch, -⟩, -⟩ := F.var
  exact essFiniteType_of_isAffineChart (hch A hA)

theorem hasPolynomialApproximation_of_isAdaptedToChart {K : Type u} [Field K] [Algebra k K] (p : LocalPresentation k K) (A : Subalgebra k K) (h : p.IsAdaptedToChart A) :
    HasPolynomialApproximation p A := by
  refine ⟨h.1, fun f hf n => ?_⟩
  obtain ⟨hh, P, G, hh1, hP, h0, hG, he⟩ := h.2.2.1 f hf n
  refine ⟨hh, P, hh1, hP, ?_, fun β => ⟨coeff β G, hG β, ?_⟩⟩
  · rw [MvPolynomial.constantCoeff_eq]; exact h0
  · rw [he, coeff_C_mul]

theorem hasCoeffsIn_one {K : Type u} [Field K] [Algebra k K] {σ : Type} (A : Subalgebra k K) :
    HasCoeffsIn (A : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact A.one_mem
  · exact A.zero_mem

theorem isUnitMultiple_of_expansion_eq_C {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) (p : LocalPresentation k K) (lam : K)
    (h : p.τ lam = C lam) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.IsUnitMultiple (A : Set K) p.τ lam :=
  ⟨1, hasCoeffsIn_one A, map_one _, by rw [h, mul_one]⟩

theorem localizationAt_bot_mem_spec {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) :
    localizationAt A ⊥ ∈ spec A :=
  ⟨⊥, Ideal.isPrime_bot, rfl⟩

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem scalesOnChartRings_of_isNullFrameOver {e : ℕ} {s : Fin e → k} {δ : Fin e → Derivation ℤ k k} {D : ℕ} {B : LocalizedFrame k} {M M₀ N₁ : ℕ}
    {C : LocalizedFrame k} {i : B.K →ₐ[k] C.K} {lam : C.K} {F' : TorusVarietyWithBoundary k C.K C.j} {c'' : PresentationChain F' F'.X}
    (hne : IsNullFrameOver k s δ D B M M₀ N₁ C i lam F' c'') : ScalesOnChartRings c'' lam := by
  obtain ⟨sl, c', Nf, -, hlocC, -, -, -, hM, hNf⟩ := hne.loc
  intro m hm l
  rw [hM] at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨m₁, hm₁, hrel⟩ := exists_mem_left_of_forall₂_of_mem_right hlocC.lifts hm
    obtain ⟨m₀, -, hrel₀⟩ := exists_mem_left_of_forall₂_of_mem_right hne.cube.lifts hm₁
    have hR := localizationAt_bot_mem_spec (m.A l)
    have hRX : localizationAt (m.A l) ⊥ ∈ F'.X := (m.chart l).2.1 hR
    have hp : m.p l ∈ m.presentationsAt (localizationAt (m.A l) ⊥) := ⟨l, rfl, _, hR, le_rfl, subset_rfl⟩
    rw [hrel _ hRX] at hp
    obtain ⟨l₁, hl₁, R₀, hR₀, -⟩ := hp
    have hR₀X : R₀ ∈ C.F.X := (m₁.chart l₁).2.1 hR₀
    have hp₁ : m₁.p l₁ ∈ m₁.presentationsAt R₀ := ⟨l₁, rfl, R₀, hR₀, le_rfl, subset_rfl⟩
    obtain ⟨p, -, hind⟩ := (hrel₀ R₀ hR₀X).1 _ hp₁
    apply isUnitMultiple_of_expansion_eq_C
    rw [hl₁]
    exact hind.2 ()
  · rw [List.mem_singleton] at hm
    subst hm
    apply isUnitMultiple_of_expansion_eq_C
    have h := (m.p l).apply_radius
    rw [(hNf l).1.T_eq] at h
    exact h

end PolynomialApproximationChart

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
