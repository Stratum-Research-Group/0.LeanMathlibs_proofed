import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.WindowPersistence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PullbackUnderDomination end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PullbackUnderDomination

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace PullbackUnderDomination
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PullbackUnderDomination

end PullbackUnderDomination

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PullbackUnderDomination in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.radiusHypothesisPersists_of_chartAxioms {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (eqv : PointSpace Λ K → Prop)
    (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hM : ModelProperties Λ)
    (hδ : ∀ W W' : PointSpace Λ K, F.IsBlowupModel W → F.IsBlowupModel W' → ∀ R ∈ W, ∀ S ∈ W', Dominates S R → ∀ δ : ℕ,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p S δ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R δ) :
    RadiusHypothesisPersists F om eqv := by
  intro _hAC hKeep V V' T I₀ r₀ hW hcase hinvV' hsncV'
  have heqv : eqv V' := hKeep V V' T I₀ r₀ hW hcase hinvV' hsncV'
  obtain ⟨⟨W0, hW0, hVW0⟩, -, hinv, -, hQP, ⟨hTidl, hTinv, hTmono⟩, hTpow, hr⟩ := hW
  obtain ⟨hW0var, hW0inv, -, -, -, -⟩ := hM.var hW0
  have hVX : ∀ R ∈ V, ∃ R0 ∈ F.X, Dominates R R0 := by
    obtain ⟨J0, -, hJ0⟩ := hW0
    intro R hR
    have h := hVW0.1 hR
    rw [hJ0] at h
    exact exists_dominates_of_mem_normalizedBlowup h
  have hstep : ∃ I₁, F.IsAdmissibleIdeal V I₁ ∧ (IsOpenSubspace V' (normalizedBlowup V I₁) ∨ V' = normalizedBlowup V I₁) := by
    rcases hcase with ⟨⟨hIidl, hIinv, hIcos, -⟩, hopen⟩ | ⟨m, hmidl, hminv, hmmono, hV'm⟩
    · exact ⟨I₀, ⟨hIidl, hIinv, hIcos⟩, Or.inl hopen⟩
    · refine ⟨m, ⟨hmidl, hminv, ?_⟩, Or.inr hV'm⟩
      intro R hR
      obtain ⟨A, hA, hRA, hAV⟩ := hVW0.2 R hR
      obtain ⟨S0, -, -, ⟨f, hfS, hf0⟩, hS0⟩ := hmidl A hA hAV
      have hfm : f ∈ m R := by rw [hS0 R hRA]; exact CoherentIdeal.subset_spanIn R S0 hfS
      have hne : (m R ∩ boundaryMonoid (frameBoundaryIdeal F) R).Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty] at he
        have h0 : f ∈ spanIn R (∅ : Set K) := by rw [← he, ← hmmono R hR]; exact hfm
        simp [spanIn] at h0
        exact hf0 h0
      obtain ⟨g, hg, hgm⟩ := hne
      exact subset_radicalIn_of_mem_boundaryMonoid hg hgm
  obtain ⟨I₁, hI₁, hV'⟩ := hstep
  have hV'sub : V' ⊆ normalizedBlowup V I₁ := by
    rcases hV' with h | h
    · exact h.1
    · exact h.le
  by_cases hne : V.Nonempty
  swap
  · have hV'e : ∀ S, S ∉ V' := by
      intro S hS
      obtain ⟨R, hR, -⟩ := exists_dominates_of_mem_normalizedBlowup (hV'sub hS)
      exact hne ⟨R, hR⟩
    refine ⟨⟨F.X, (hM.self F).1, fun S hS => (hV'e S hS).elim, fun S hS => (hV'e S hS).elim⟩, hsncV', hinvV',
      heqv, hQP, ⟨?_, ?_, fun S hS => (hV'e S hS).elim⟩, fun S hS => (hV'e S hS).elim, fun S hS => (hV'e S hS).elim⟩
    · intro A _ hAV
      exact ⟨{1}, Set.finite_singleton 1, Set.singleton_subset_iff.2 A.one_mem, ⟨1, Set.mem_singleton 1, one_ne_zero⟩,
        fun R hR => (hV'e R (hAV hR)).elim⟩
    · intro A _ _ hAV
      exact ⟨∅, Set.empty_subset _, fun f hf => hf.elim, fun R hR => (hV'e R (hAV hR)).elim⟩
  obtain ⟨hI'Q, hI'eq⟩ := hM.closeUp K j F W0 V I₁ hW0 hVW0 hne hinv hI₁
  have hWmod : F.IsBlowupModel (normalizedBlowup W0 (extendByClosure V I₁)) := hM.isModel_blowup hW0 hI'Q
  obtain ⟨hWvar, hWinv, -, -, -, -⟩ := hM.var hWmod
  obtain ⟨-, hresO⟩ := hN.res hW0var hI'Q.1 hVW0
  rw [hN.congr hI'eq] at hresO
  have hV'W : IsOpenSubspace V' (normalizedBlowup W0 (extendByClosure V I₁)) := by
    rcases hV' with h | h
    · exact ⟨h.1.trans hresO.1, h.2⟩
    · rw [h]; exact hresO
  have hTcos : IsCosupportedIn V T (pullback F.X F.π) := by
    intro R hR
    obtain ⟨g, hg, hT⟩ := hTmono R hR
    exact subset_radicalIn_of_mem_boundaryMonoid (by rw [hT]; exact CoherentIdeal.subset_spanIn R _ (Set.mem_singleton g)) hg
  obtain ⟨hT'Q, hT'eq⟩ := hM.closeUp K j F W0 V T hW0 hVW0 hne hinv ⟨hTidl, hTinv, hTcos⟩
  have hover : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup W0 (extendByClosure V I₁)) W0 := fun S hS => exists_dominates_of_mem_normalizedBlowup hS
  have hWopen : IsOpenSubspace (normalizedBlowup W0 (extendByClosure V I₁)) (normalizedBlowup W0 (extendByClosure V I₁)) :=
    ⟨subset_rfl, fun R hR => hV.pt hWvar hR⟩
  obtain ⟨hpIdl, -, hpInv⟩ := hI.pull_idl hW0var hWopen hover hT'Q.1
  have hpeq : ∀ S ∈ V', pullback V T S = pullback W0 (extendByClosure V T) S := by
    intro S hS
    obtain ⟨R, hR, hd⟩ := exists_dominates_of_mem_normalizedBlowup (hV'sub hS)
    have hSl := isLocalSubalgebra_of_mem hB hV hWvar (hV'W.1 hS)
    rw [pullback_eq_spanIn_of_dominates hV hW0var hVW0.1 hSl hR hd, pullback_eq_spanIn_of_dominates hV hW0var subset_rfl hSl (hVW0.1 hR) hd, hT'eq R hR]
  have hpt : ∀ S ∈ V', ∃ m, m ∈ boundaryMonoid (pullback F.X F.π) S ∧ pullback V T S = spanIn S {m} ∧
      pullback F.X F.π S = spanIn S {m ^ r₀} := by
    intro S hS
    obtain ⟨R, hR, hd⟩ := exists_dominates_of_mem_normalizedBlowup (hV'sub hS)
    have hSl := isLocalSubalgebra_of_mem hB hV hWvar (hV'W.1 hS)
    have hRl := isLocalSubalgebra_of_mem hB hV hW0var (hVW0.1 hR)
    obtain ⟨m, hm, hTm⟩ := hTmono R hR
    obtain ⟨R0, hR0, hd0⟩ := hVX R hR
    have hπR := hTpow R hR m hTm
    have hmS : m ∈ S := hd.1 hm.1
    have hπS : pullback F.X F.π S = spanIn S {m ^ r₀} := by
      rw [pullback_eq_spanIn_of_dominates hV F.var subset_rfl hSl hR0 (CoherentIdeal.dominates_trans hd hd0), ← CoherentIdeal.spanIn_spanIn hd.1 (F.π R0),
        ← pullback_eq_spanIn_of_dominates hV F.var subset_rfl hRl hR0 hd0, hπR, CoherentIdeal.spanIn_spanIn hd.1]
    refine ⟨m, ⟨hmS, hm.2.1, ?_⟩, ?_, hπS⟩
    · rw [hπS]
      intro f hf
      refine ⟨CoherentIdeal.spanIn_subset_of_subset (Set.singleton_subset_iff.2 (S.pow_mem hmS r₀)) hf, 1, ?_⟩
      rw [pow_one]
      refine CoherentIdeal.spanIn_subset_spanIn_of_subset (Set.singleton_subset_iff.2 ?_) hf
      rcases Nat.eq_zero_or_pos r₀ with h0 | hr1
      · subst h0
        have h1R : (1 : K) ∈ pullback F.X F.π R := by rw [hπR]; exact CoherentIdeal.subset_spanIn R _ (by simp)
        obtain ⟨-, n, hn⟩ := hm.2.2 h1R
        rw [one_pow] at hn
        rw [pow_zero, ← CoherentIdeal.spanIn_spanIn hd.1 ({m} : Set K)]
        exact CoherentIdeal.subset_spanIn S _ hn
      · have he : m ^ r₀ = m ^ (r₀ - 1) * m := by rw [← pow_succ]; congr 1; omega
        rw [he]
        exact CoherentIdeal.mul_mem_spanIn (S.pow_mem hmS _) (CoherentIdeal.subset_spanIn S {m} (Set.mem_singleton m))
    · rw [pullback_eq_spanIn_of_dominates hV hW0var hVW0.1 hSl hR hd, hTm, CoherentIdeal.spanIn_spanIn hd.1]
  refine ⟨⟨normalizedBlowup W0 (extendByClosure V I₁), hWmod, hV'W⟩, hsncV', hinvV', heqv, hQP, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro A hA hAV
    obtain ⟨S0, hfin, hsub, hnz, hgen⟩ := hpIdl A hA (hAV.trans hV'W.1)
    exact ⟨S0, hfin, hsub, hnz, fun R hR => (hpeq R (hAV hR)).trans (hgen R hR)⟩
  · intro A hA hAi hAV
    obtain ⟨S0, hsub, hhom, hgen⟩ := hpInv F.G hW0inv hWinv hT'Q.2.1 A hA hAi (hAV.trans hV'W.1)
    exact ⟨S0, hsub, hhom, fun R hR => (hpeq R (hAV hR)).trans (hgen R hR)⟩
  · intro S hS
    obtain ⟨m, hm, hTS, -⟩ := hpt S hS
    exact ⟨m, hm, hTS⟩
  · intro S hS t ht
    obtain ⟨m, -, hTS, hπS⟩ := hpt S hS
    rw [hπS]
    have htm : t ∈ spanIn S {m} := by rw [← hTS, ht]; exact CoherentIdeal.subset_spanIn S {t} (Set.mem_singleton t)
    have hmt : m ∈ spanIn S {t} := by rw [← ht, hTS]; exact CoherentIdeal.subset_spanIn S {m} (Set.mem_singleton m)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 htm
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hmt
    apply Set.Subset.antisymm
    · apply CoherentIdeal.spanIn_subset_spanIn_of_subset
      rintro x rfl
      rw [← hb, Subalgebra.smul_def, smul_eq_mul, mul_pow]
      exact CoherentIdeal.mul_mem_spanIn (S.pow_mem b.2 _) (CoherentIdeal.subset_spanIn _ _ (Set.mem_singleton _))
    · apply CoherentIdeal.spanIn_subset_spanIn_of_subset
      rintro x rfl
      rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_pow]
      exact CoherentIdeal.mul_mem_spanIn (S.pow_mem a.2 _) (CoherentIdeal.subset_spanIn _ _ (Set.mem_singleton _))
  · intro S hS h1S δ hδS
    obtain ⟨R, hR, hd⟩ := exists_dominates_of_mem_normalizedBlowup (hV'sub hS)
    have hRZ : (1 : K) ∉ pullback F.X F.π R := by
      intro h1R
      apply h1S
      have hSl := isLocalSubalgebra_of_mem hB hV hWvar (hV'W.1 hS)
      have hRl := isLocalSubalgebra_of_mem hB hV hW0var (hVW0.1 hR)
      obtain ⟨R0, hR0, hd0⟩ := hVX R hR
      rw [pullback_eq_spanIn_of_dominates hV F.var subset_rfl hSl hR0 (CoherentIdeal.dominates_trans hd hd0), ← CoherentIdeal.spanIn_spanIn hd.1 (F.π R0),
        ← pullback_eq_spanIn_of_dominates hV F.var subset_rfl hRl hR0 hd0]
      exact CoherentIdeal.subset_spanIn S _ h1R
    exact hr R hR hRZ δ (hδ W0 _ hW0 hWmod R (hVW0.1 hR) S (hV'W.1 hS) hd δ hδS)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
