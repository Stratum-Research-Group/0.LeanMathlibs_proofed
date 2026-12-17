import Desingularization.FunctorialResolution.FiniteNormalization.FinitenessOverFiniteType
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.FinitenessOnMinimalPrimes
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ReesPieces
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.WeightedCentres
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGenerationOverPerfectFields
universe u

section

open scoped nonZeroDivisors

attribute [local instance] _root_.Desingularization.FunctorialResolution.FiniteNormalization.isPrime_of_mem_minimalPrimes

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.reesPiece_weightedCenter_fg {A : Type u} [CommRing A] [IsNoetherianRing A] {r : ℕ} (𝔠 𝔞 : Ideal A) (𝔡 : Fin r → Ideal A)
    (d : ℕ) (IS : Ideal A) (κ : ℕ × ℕ) : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS κ).FG := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece
  exact ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedCenter_fg (r := r) 𝔠 𝔞 𝔡 d).pow _).mul ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ofIdeal_fg (K := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) IS).pow _)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.coeff_mem_of_mem_generators {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [DecidableEq (AddMonoidAlgebra K (ℕ × ℕ))] (N : ℕ × ℕ → Submodule A K) (s1 s2 : Finset K)
    (h1 : ∀ c ∈ s1, c ∈ N (1, 0)) (h2 : ∀ c ∈ s2, c ∈ N (0, 1)) :
    ∀ x ∈ ((s1.image (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial (1, 0)) ∪ s2.image (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial (0, 1)) : Finset (AddMonoidAlgebra K (ℕ × ℕ))) :
      Set (AddMonoidAlgebra K (ℕ × ℕ))), ∀ κ, x.coeff κ ∈ N κ := by
  intro x hx κ
  rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coeff_monomial]
    split_ifs with h
    · subst h; exact h1 c hc
    · exact Submodule.zero_mem _
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coeff_monomial]
    split_ifs with h
    · subst h; exact h2 c hc
    · exact Submodule.zero_mem _

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.fg_piece_of_fg_generators {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsNoetherianRing A]
    (N : ℕ × ℕ → Submodule A K) (h0 : (1 : Submodule A K) ≤ N 0) (hmul : ∀ a b, N a * N b ≤ N (a + b))
    (hNfg : ∀ κ, (N κ).FG) (s : Set (AddMonoidAlgebra K (ℕ × ℕ))) (hs : ∀ x ∈ s, ∀ κ, x.coeff κ ∈ N κ)
    (T : Finset (AddMonoidAlgebra K (ℕ × ℕ))) (M : Submodule A K) (ν : ℕ × ℕ)
    (hM : ∀ y ∈ M, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν y ∈ Submodule.span (Algebra.adjoin A s) (T : Set (AddMonoidAlgebra K (ℕ × ℕ)))) :
    M.FG := by
  have hRc := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coeff_mem_of_mem_adjoin N h0 hmul s hs
  have hleM : M ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coefficientBound N T ν := by
    intro y hy
    have := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coeff_mem_of_mem_span N h0 hmul (Algebra.adjoin A s) hRc T _ (hM y hy) ν
    rwa [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coeff_monomial, if_pos rfl] at this
  have hWfg : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coefficientBound N T ν).FG :=
    Submodule.fg_finset_sup _ _ fun q _ => (hNfg q.2.1).mul (Submodule.fg_span_singleton _)
  haveI := isNoetherian_of_fg_of_noetherian _ hWfg
  have h1 : (M.comap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coefficientBound N T ν).subtype).FG := IsNoetherian.noetherian _
  have h2 := h1.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.coefficientBound N T ν).subtype
  rwa [Submodule.map_comap_subtype, inf_eq_right.2 hleM] at h2

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.fg_of_perfectField : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesDataFiniteGeneration.{u} := by
  intro k _ _ A _ _ _ _ r 𝔠 𝔞 IS 𝔡 d Q hQ
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  letI : Fintype (minimalPrimes A) := Fintype.ofFinite _
  have hEfg := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedCenter_fg (r := r) 𝔠 𝔞 𝔡 d
  obtain ⟨s1, hs1⟩ := hEfg
  obtain ⟨s2, hs2⟩ := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedCenter_fg (r := r) 𝔠 𝔞 𝔡 d).mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ofIdeal_fg (K := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) IS)
  have hQ' : ∀ ν, (Q.piece ν : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) = {x | _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS ν) x} := hQ.2
  let Rg : Finset (AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ)) := s1.image (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial (1, 0)) ∪ s2.image (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial (0, 1))
  let R : Subalgebra A (AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ)) := Algebra.adjoin A (Rg : Set _)
  have hRfg : R.FG := ⟨Rg, rfl⟩
  have hR1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.LiesInDegree R (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) (1, 0) := by
    rw [← hs1]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.liesInDegree_span fun x hx =>
      Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
  have hR2 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.LiesInDegree R (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (0, 1) := by
    rw [← hs2]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.liesInDegree_span fun x hx =>
      Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  have hRmem : ∀ ν, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.LiesInDegree R (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS ν) ν := by
    intro ν h hh
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece_eq] at hh
    have e : ν.1 • ((1, 0) : ℕ × ℕ) + ν.2 • (0, 1) = ν := by ext <;> simp
    have := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.liesInDegree_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.liesInDegree_pow hR1 ν.1) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.liesInDegree_pow hR2 ν.2) h hh
    rwa [e] at this
  have hmemM : ∀ ν x, x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS ν → x ∈ Q.piece ν := by
    intro ν x hx
    have : x ∈ (Q.piece ν : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) := by rw [hQ' ν]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.integralOverSubmodule_of_mem hx
    exact this
  have hRSS : R ≤ Q.bigradedAlgebra := by
    refine Algebra.adjoin_le ?_
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      exact Q.bigradedMonomial_mem (hmemM (1, 0) c (by rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece_one_zero, ← hs1]; exact Submodule.subset_span hc))
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      exact Q.bigradedMonomial_mem (hmemM (0, 1) c (by rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece_zero_one, ← hs2]; exact Submodule.subset_span hc))
  have hcase : ∀ P : minimalPrimes A,
      (∀ D : Fin r, ∃ g ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS (1, 0), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r g ≠ 0 ∧
        _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D * g ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS (1, 0)) ∨
      ∃ m : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r, ∀ ν, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS ν) (m ^ (ν.1 + ν.2)) := by
    intro P
    by_cases hg : ∃ c ∈ 𝔠, c ∉ (P : Ideal A) ∧ ∃ a0 ∈ 𝔞 ^ (2 * d), a0 ∉ (P : Ideal A)
    · left
      obtain ⟨c, hc, hcP, a0, ha0, ha0P⟩ := hg
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece_one_zero]
      exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.exists_mem_weightedCenter_of_not_mem P 𝔠 𝔞 𝔡 d hc hcP ha0 ha0P
    · right
      by_cases h𝔠 : 𝔠 ≤ P
      · exact ⟨0, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_reesPiece IS (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_of_vanishesOnComponent (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.vanishesOnComponent_mul_right (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.vanishesOnComponent_ofIdeal h𝔠) _) 0)⟩
      · obtain ⟨c, hc, hcP⟩ := Set.not_subset.1 h𝔠
        have h2d : 𝔞 ^ (2 * d) ≤ P := fun a0 ha0 => by_contra fun h => hg ⟨c, hc, hcP, a0, ha0, h⟩
        exact ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_reesPiece IS (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_weightedCenter_of_le P 𝔠 𝔞 𝔡 d h2d)⟩
  let SSR : Submodule R (AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ)) :=
    { carrier := Q.bigradedAlgebra
      add_mem' := fun ha hb => Q.bigradedAlgebra.add_mem ha hb
      zero_mem' := Q.bigradedAlgebra.zero_mem
      smul_mem' := fun c z hz => by
        rw [Algebra.smul_def]; exact Q.bigradedAlgebra.mul_mem (hRSS c.2) hz }
  let Ω := (P : minimalPrimes A) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r
  let θΩ : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ) →+* Ω := RingHom.pi fun P => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r
  letI : Algebra R Ω := (θΩ.comp R.val.toRingHom).toAlgebra
  let θL : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ) →ₗ[R] Ω :=
    { toFun := θΩ
      map_add' := map_add θΩ
      map_smul' := fun c z => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl }
  have hθinj : Function.Injective θL := by
    refine (injective_iff_map_eq_zero θL).2 fun z hz => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.eq_zero_of_toBigradedFractionField_eq_zero (A := A) z fun P => ?_
    exact congrFun hz P
  choose n e hrep using fun P => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.finite_on_minimalPrime k (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS) Q hQ' R hRfg hRmem P (hcase P)
  let W : Submodule R Ω :=
    Submodule.span R (Set.range fun p : (Σ P : minimalPrimes A, Fin (n P)) => (Pi.single p.1 (e p.1 p.2) : Ω))
  have hWfg : W.FG := Submodule.fg_span (Set.finite_range _)
  have hle : SSR.map θL ≤ W := by
    rintro _ ⟨z, hz, rfl⟩
    have hsum : θL z = ∑ P, (Pi.single P (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r z) : Ω) := (Finset.univ_sum_single _).symm
    rw [hsum]
    refine Submodule.sum_mem _ fun P _ => ?_
    obtain ⟨c, hc⟩ := hrep P z hz
    rw [hc, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.pi_single_sum R P c (e P)]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨P, i⟩, rfl⟩)
  haveI : Algebra.FiniteType A R := (Subalgebra.fg_iff_finiteType R).1 hRfg
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing A R
  haveI := isNoetherian_of_fg_of_noetherian W hWfg
  have hmapfg : (SSR.map θL).FG := by
    have h1 : ((SSR.map θL).comap W.subtype).FG := IsNoetherian.noetherian _
    have h2 := h1.map W.subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.2 hle] at h2
  obtain ⟨T, hT⟩ := Submodule.fg_of_fg_map_injective θL hθinj hmapfg
  refine ⟨⟨Rg ∪ T, le_antisymm ?_ ?_⟩, fun ν => ?_⟩
  · refine Algebra.adjoin_le ?_
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx
    · exact hRSS (Algebra.subset_adjoin (Finset.mem_coe.2 hx))
    · have : x ∈ SSR := hT ▸ Submodule.subset_span hx
      exact this
  · intro z hz
    have hz' : z ∈ SSR := hz
    clear hz
    rw [← hT] at hz'
    induction hz' using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ hx))
    | zero => exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def]
      refine Subalgebra.mul_mem _ ?_ hx
      exact Algebra.adjoin_mono (Finset.coe_subset.2 Finset.subset_union_left) c.2
  · have hmul : ∀ a b, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS a * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS b ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS (a + b) :=
      fun a b => (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece_add _ IS a b).ge
    refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.fg_piece_of_fg_generators _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.one_le_reesPiece _ IS) hmul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.reesPiece_weightedCenter_fg 𝔠 𝔞 𝔡 d IS) (Rg : Set _)
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.coeff_mem_of_mem_generators _ s1 s2 (fun c hc => by rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece_one_zero, ← hs1]; exact Submodule.subset_span hc)
        (fun c hc => by rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece_zero_one, ← hs2]; exact Submodule.subset_span hc)) T (Q.piece ν) ν fun y hy => ?_
    rw [hT]; exact Q.bigradedMonomial_mem hy

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGenerationOverPerfectFields
