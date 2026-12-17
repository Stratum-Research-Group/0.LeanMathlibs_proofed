import Foliation.AllRanks.Global.Stages.AdmissibleOffZ
import Foliation.AllRanks.Global.Stages.EtaleChartPrimesLieOver
import Foliation.AllRanks.Global.Stages.NormalizationRootChartBasics
import Foliation.AllRanks.Global.Stages.LyingOverAndGaloisTranslates

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def QuotientChartAtZ (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys →
      ∀ x ∈ S.coarseSpace S.length, ¬ PointOffZ K X π x →
        ∃ Bx : Subalgebra k E, ∃ Sx : Subgroup (E ≃ₐ[K] E),
          IsEtaleChart K ((sys S.length).charts K) Bx ∧ (∀ σ ∈ Sx, autImage K σ Bx = Bx) ∧
          (∃! Q : Ideal Bx, Q.IsPrime ∧ LiesOverPoint K Bx Q x) ∧
          (∀ P : Ideal (fixedSubalgebra K Bx Sx), P.IsPrime → EtaleOverCoarseAt K (S.coarseSpace S.length) (fixedSubalgebra K Bx Sx) (idealSet P)) ∧
          IsAdmissibleCoverE K X π (fixedSubalgebra K Bx Sx) Bx

def GoodNearPrimesPassesToEtaleCharts (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys →
      (∀ a (Q : Ideal ((sys S.length).chart K a)), Q.IsPrime →
        ∃ g ∈ (sys S.length).chart K a, g ∉ idealSet Q ∧ Good K F X π (awayE ((sys S.length).chart K a) g)) →
      ∀ B : Subalgebra k E, IsEtaleChart K ((sys S.length).charts K) B → ∀ Q : Ideal B, Q.IsPrime →
        ∃ h ∈ B, h ∉ idealSet Q ∧ Good K F X π (awayE B h)

section Orbit

variable (K : IntermediateField k E)

theorem exists_prime_of_subalgebra_eq {B B' : Subalgebra k E} (e : B = B') {Q : Ideal B} (hQ : Q.IsPrime) {R : Subalgebra k K}
    (hl : LiesOverPoint K B Q R) : ∃ Q' : Ideal B', Q'.IsPrime ∧ idealSet Q' = idealSet Q ∧ LiesOverPoint K B' Q' R := by
  subst e; exact ⟨Q, hQ, rfl, hl⟩

theorem idealSet_eq_image_of_unique_liesOver {B : Subalgebra k E} {σ : E ≃ₐ[K] E} (hσ : autImage K σ B = B) {x : Subalgebra k K}
    {Qx : Ideal B} (hQx : Qx.IsPrime) (hlox : LiesOverPoint K B Qx x)
    (huniq : ∀ Q : Ideal B, Q.IsPrime ∧ LiesOverPoint K B Q x → Q = Qx) : idealSet Qx = σ '' idealSet Qx := by
  let e := B.equivMapOfInjective (σ.toAlgHom.restrictScalars k) σ.injective
  let φ : autImage K σ B →+* B := e.symm.toAlgHom.toRingHom
  let Q' : Ideal (autImage K σ B) := Qx.comap φ
  have hQ' : Q'.IsPrime := Ideal.comap_isPrime _ _
  have hQQ' : idealSet Q' = σ '' idealSet Qx := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(e.symm z : E), ⟨e.symm z, hz, rfl⟩, ?_⟩
      have : e (e.symm z) = z := e.apply_symm_apply z
      exact congrArg Subtype.val this
    · rintro ⟨b, ⟨b', hb', rfl⟩, rfl⟩
      refine ⟨e b', ?_, rfl⟩
      show e.symm (e b') ∈ Qx
      rw [e.symm_apply_apply]; exact hb'
  have hl' := CentreLocus.liesOver_autImage K σ hQx hQ' hQQ' hlox
  obtain ⟨Q'', hQ'', hps, hl''⟩ := exists_prime_of_subalgebra_eq K hσ hQ' hl'
  have e2 := huniq Q'' ⟨hQ'', hl''⟩
  rw [e2] at hps
  exact hps.trans hQQ'

theorem apply_mem_rootSet_minpoly (hKE : Algebra.IsAlgebraic K E) (h : E) (σ : E ≃ₐ[K] E) :
    σ h ∈ (minpoly K h).rootSet E := by
  have hint : IsIntegral K h := (hKE.isAlgebraic h).isIntegral
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero hint, ?_⟩
  rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]

def galoisOrbit (S : Subgroup (E ≃ₐ[K] E)) (h : E) : Set E := {y | ∃ σ ∈ S, y = σ h}

theorem galoisOrbit_finite (hKE : Algebra.IsAlgebraic K E) (S : Subgroup (E ≃ₐ[K] E)) (h : E) :
    (galoisOrbit K S h).Finite := by
  refine Set.Finite.subset (Polynomial.rootSet_finite (minpoly K h) E) ?_
  rintro y ⟨σ, -, rfl⟩
  exact apply_mem_rootSet_minpoly K hKE h σ

def galoisOrbitProd (hKE : Algebra.IsAlgebraic K E) (S : Subgroup (E ≃ₐ[K] E)) (h : E) : E :=
  ∏ y ∈ (galoisOrbit_finite K hKE S h).toFinset, y

theorem apply_galoisOrbitProd (hKE : Algebra.IsAlgebraic K E) (S : Subgroup (E ≃ₐ[K] E)) (h : E) {σ : E ≃ₐ[K] E}
    (hσ : σ ∈ S) : σ (galoisOrbitProd K hKE S h) = galoisOrbitProd K hKE S h := by
  unfold galoisOrbitProd
  rw [map_prod]
  refine Finset.prod_nbij' (fun y => σ y) (fun y => σ.symm y) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rw [Set.Finite.mem_toFinset] at hy ⊢
    obtain ⟨τ, hτ, rfl⟩ := hy
    exact ⟨σ * τ, S.mul_mem hσ hτ, rfl⟩
  · intro y hy
    rw [Set.Finite.mem_toFinset] at hy ⊢
    obtain ⟨τ, hτ, rfl⟩ := hy
    exact ⟨σ⁻¹ * τ, S.mul_mem (S.inv_mem hσ) hτ, rfl⟩
  · intro y _; simp
  · intro y _; simp
  · intro y _; rfl

theorem galoisOrbitProd_induction (hKE : Algebra.IsAlgebraic K E) (S : Subgroup (E ≃ₐ[K] E)) (h : E) (p : E → Prop)
    (h1 : p 1) (hmul : ∀ a b, p a → p b → p (a * b)) (hor : ∀ σ ∈ S, p (σ h)) : p (galoisOrbitProd K hKE S h) := by
  unfold galoisOrbitProd
  refine Finset.prod_induction _ p hmul h1 (fun y hy => ?_)
  rw [Set.Finite.mem_toFinset] at hy
  obtain ⟨σ, hσ, rfl⟩ := hy
  exact hor σ hσ

open Classical in
theorem galoisOrbitProd_eq_mul_prod_erase (hKE : Algebra.IsAlgebraic K E) (S : Subgroup (E ≃ₐ[K] E)) (h : E) :
    galoisOrbitProd K hKE S h = h * ∏ y ∈ ((galoisOrbit_finite K hKE S h).toFinset.erase h), y := by
  unfold galoisOrbitProd
  have hmem : h ∈ (galoisOrbit_finite K hKE S h).toFinset := by
    rw [Set.Finite.mem_toFinset]; exact ⟨1, S.one_mem, rfl⟩
  exact (Finset.mul_prod_erase _ (fun y => y) hmem).symm

end Orbit

end Foliation.AllRanks.Global.Stages
