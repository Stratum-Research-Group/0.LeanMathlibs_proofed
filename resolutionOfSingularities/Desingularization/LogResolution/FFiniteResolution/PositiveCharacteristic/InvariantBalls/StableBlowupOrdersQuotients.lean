import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.StablePairPullback
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem exists_isStable_isPrincipalAt_orders_quotients (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hMonomialIsQuotientOfStable : BallFamilies.MonomialIsQuotientOfStable k) (hc : IsCube A B i v N)
    {s : IdealSheaf k A.K} (hs : A.IsStable s) {y : Subalgebra k A.K} (hy : y ∈ normalizedBlowup A.space s) (S : Finset B.K)
    (hS : ∀ f ∈ S, ∃ a ∈ monomials A.boundaryIdeal y, ∃ b ∈ monomials A.boundaryIdeal y, ∃ n : ι → ℤ, f = i a / i b * ∏ t, v t ^ n t)
    (Q : Finset (B.K × B.K)) (hQ : ∀ q ∈ Q, q.1 ∈ S ∧ q.2 ∈ S) :
    ∃ I, B.IsStable I ∧ ∀ z : Subalgebra k B.K, BirationalSubalgebras.IsLocalSubalgebra z → (∃ R ∈ B.space, Dominates z R) → Dominates z (y.map i) →
      (∃ T ⊆ monomials B.boundaryIdeal z, T.Finite ∧ T.Nonempty ∧ pullback B.space I z = spanIn z T) ∧
      (IsPrincipalAt (pullback B.space I) z → ∀ q ∈ Q, q.1 / q.2 ∈ z ∨ q.2 / q.1 ∈ z) := by
  classical
  revert hQ
  refine Finset.induction_on Q ?_ ?_
  · intro _
    refine ⟨B.oneIdeal, (C.see.st B).1, fun z hz ⟨R₁, h₁, hz1⟩ _ => ⟨⟨{1}, ?_, Set.finite_singleton _,
      Set.singleton_nonempty _, ?_⟩, fun _ q hq => by simp at hq⟩⟩
    · rw [Set.singleton_subset_iff]
      exact one_mem_monomials (boundaryIdeal_subset L hz h₁ hz1)
    · rw [L.idls.pull_at B.F.var h₁ hz hz1, spanIn_one]
      exact spanIn_coe_of_le hz1.1
  · intro q Q _ ih hQ
    obtain ⟨I, hI, hIz⟩ := ih (fun q' hq' => hQ q' (Finset.mem_insert_of_mem hq'))
    obtain ⟨h1, h2⟩ := hQ q (Finset.mem_insert_self q Q)
    obtain ⟨P, hP, hPz⟩ := exists_isStable_pullback_eq_spanIn_pair L Fm C hMonomialIsQuotientOfStable hc hs hy (hS _ h1) (hS _ h2)
    refine ⟨mulIdeal P I, ((C.see.st B).2.2 _ _ hP hI).1, fun z hz hzB hzy => ?_⟩
    obtain ⟨R₁, h₁, hz1⟩ := hzB
    obtain ⟨⟨T, hTm, hTf, hTn, eT⟩, hpr⟩ := hIz z hz ⟨R₁, h₁, hz1⟩ hzy
    obtain ⟨g, h, hg, hh, eP, hgh, hhg⟩ := hPz z hz ⟨R₁, h₁, hz1⟩ hzy
    have eM : pullback B.space (mulIdeal P I) z = spanIn z (({g, h} : Set B.K) * T) := by
      rw [(L.idls.pull_ops (I := P) (J := I) B.F.var hz ⟨R₁, h₁, hz1⟩).1, mulIdeal_apply_eq_spanIn_mul eP eT]
    have hF2 : (({g, h} : Set B.K) * T).Finite :=
      Set.Finite.mul ((Set.finite_singleton h).insert g) hTf
    have hN2 : (({g, h} : Set B.K) * T).Nonempty :=
      Set.Nonempty.mul (Set.insert_nonempty g {h}) hTn
    refine ⟨⟨({g, h} : Set B.K) * T, ?_, hF2, hN2, eM⟩, ?_⟩
    · rintro _ ⟨x, hx, t, ht, rfl⟩
      rcases hx with e | e
      · rw [e]
        exact mul_mem_monomials hg (hTm ht)
      · rw [Set.mem_singleton_iff.1 e]
        exact mul_mem_monomials hh (hTm ht)
    · rintro ⟨w, hw⟩
      rw [eM] at hw
      have hw' : span z ({g, h} : Set B.K) * span z T = span z {w} := by
        rw [span_mul_span]
        exact SetLike.coe_injective hw
      obtain ⟨t0, ht0⟩ := hTn
      have hw0 : w ≠ 0 := by
        rintro rfl
        have hmem : g * t0 ∈ span z ({g, h} : Set B.K) * span z T :=
          mul_mem_mul (subset_span (Set.mem_insert g _)) (subset_span ht0)
        rw [hw', Set.singleton_zero, span_zero, mem_bot] at hmem
        exact mul_ne_zero hg.2.1 (hTm ht0).2.1 hmem
      obtain ⟨a1, ha1, e1⟩ := L.base.princ_factor hz hw0 hw'
      obtain ⟨a2, -, e2⟩ := L.base.princ_factor hz hw0 (by rw [mul_comm]; exact hw')
      have prI' : IsPrincipalAt (pullback B.space I) z :=
        ⟨a2, by rw [eT]; exact congrArg (fun M : Submodule z B.K => (M : Set B.K)) e2⟩
      have hgh' : spanIn z ({g, h} : Set B.K) = spanIn z {a1} :=
        congrArg (fun M : Submodule z B.K => (M : Set B.K)) e1
      obtain ⟨t, ht, -, et⟩ := L.base.gen_of_princ hz ha1 hgh'
      intro q' hq'
      rcases Finset.mem_insert.1 hq' with e | hq'
      · subst e
        rcases ht with e | e
        · have hmem : h ∈ spanIn z {t} := by
            rw [← et]
            exact mem_spanIn_of_mem (Set.mem_insert_of_mem _ rfl)
          rw [e] at hmem
          obtain ⟨r, hr, e'⟩ := mem_spanIn_singleton_iff.1 hmem
          exact Or.inr (hgh r hr e')
        · have hmem : g ∈ spanIn z {t} := by
            rw [← et]
            exact mem_spanIn_of_mem (Set.mem_insert _ _)
          rw [Set.mem_singleton_iff.1 e] at hmem
          obtain ⟨r, hr, e'⟩ := mem_spanIn_singleton_iff.1 hmem
          exact Or.inl (hhg r hr e')
      · exact hpr prI' q' hq'
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.HomogeneousComponentsOfStableIdeal
