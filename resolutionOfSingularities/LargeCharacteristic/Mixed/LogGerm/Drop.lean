import LargeCharacteristic.Mixed.LogGerm.DropSteps
import LargeCharacteristic.Mixed.LogDescent.Completion

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

private theorem logDropAsm_reindex {D : Type u} [CommRing D] [IsLocalRing D] {s t : ℕ} {e : Fin s → D}
    {p₀ N₀ : ℕ} (hD : IsLogGerm D e p₀ N₀) (σ : Fin t ≃ Fin s) : IsLogGerm D (e ∘ σ) p₀ N₀ := by
  have hts : t = s := by simpa using Fintype.card_congr σ
  have hrange : Set.range (e ∘ σ) = Set.range e := σ.surjective.range_comp e
  refine ⟨hD.isNoetherianRing, hD.isAdicComplete, hD.isReduced, hD.infinite_residueField,
    hD.equidimensional, hD.prime_residueChar, hD.le_residueChar, ?_,
    fun j => hD.mem_maximalIdeal _, ?_⟩
  · rcases hD.vertical with h | ⟨hs, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, fun j => h _⟩
  · rw [hrange, hts]
    exact hD.dim_quotient

theorem logDrop {d p₀ : ℕ} {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {s m a f : ℕ} (e : Fin s → O) (hO : LogLocal p₀ d O e) (hdim : ringKrullDim O ≤ d)
    (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)
    (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (w : Fin a → ℚ)
    (hL : IsLogGermLift (e := fun j => algebraMap O (logCompletion O) (e j)) gau
      (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j))
      (fun k => algebraMap O (logCompletion O) (u k)) w)
    (hε : (fun j => (logEpStar (logCompletion O) (fun j => algebraMap O (logCompletion O) (e j))
        gau gau j : ℝ)) ∈ logOmega (e := fun j => algebraMap O (logCompletion O) (e j))
      (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j)) w)
    (hallowed : logEpStar (logCompletion O) (fun j => algebraMap O (logCompletion O) (e j)) gau gau ≠ 0 ∨
      ((ringChar (ResidueField O) : ℕ) : O) = 0)
    (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (hN : 0 < N) (hw : ∀ j, w j = (nY j : ℚ) / N)
    (hεN : ∀ j, logEpStar (logCompletion O) (fun j => algebraMap O (logCompletion O) (e j)) gau gau j =
      (nE j : ℚ) / N)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))] :
    IsLogGerm (logCompletion (Localization.AtPrime (logVertexIdeal x Y e N nY nE)))
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2) ∧
      logMu (logCompletion (Localization.AtPrime (logVertexIdeal x Y e N nY nE)))
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) =
        logMu (logCompletion O) (fun j => algebraMap O (logCompletion O) (e j)) ∧
      logVal (logCompletion (Localization.AtPrime (logVertexIdeal x Y e N nY nE)))
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) gau gau =
        logVal (logCompletion O) (fun j => algebraMap O (logCompletion O) (e j)) gau gau ∧
      logEpStar (logCompletion (Localization.AtPrime (logVertexIdeal x Y e N nY nE)))
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) gau gau =
        Fin.cons 0 (logEpStar (logCompletion O) (fun j => algebraMap O (logCompletion O) (e j)) gau gau) ∧
      logPStar (logCompletion (Localization.AtPrime (logVertexIdeal x Y e N nY nE)))
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) gau gau =
        Ideal.span ((fun z => algebraMap _ (logCompletion (Localization.AtPrime
            (logVertexIdeal x Y e N nY nE))) (algebraMap _ (Localization.AtPrime
              (logVertexIdeal x Y e N nY nE)) z)) ''
          (Set.range (logVertexX x Y e N nY nE) ∪ Set.range (logVertexY x Y e N nY nE) ∪
            {z | ∃ j, 0 < nE j ∧ z = logVertexE x Y e N nY nE j})) := by
  have hNO := logLocal_completion_isLogGerm hO
  have hcomap := IsLocalRing.maximalIdeal_comap (algebraMap O (logCompletion O))
  have hmemO : ∀ z : O, algebraMap O (logCompletion O) z ∈ maximalIdeal (logCompletion O) ↔
      z ∈ maximalIdeal O := by
    intro z
    rw [← Ideal.mem_comap, hcomap]
  have hxD : ∀ i, algebraMap O (logCompletion O) (x i) ∈ maximalIdeal (logCompletion O) := by
    intro i
    rw [← hL.1]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hYD : ∀ j, algebraMap O (logCompletion O) (Y j) ∈ maximalIdeal (logCompletion O) := by
    intro j
    rw [← hL.1]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have heD : ∀ j, algebraMap O (logCompletion O) (e j) ∈ maximalIdeal (logCompletion O) := by
    intro j
    rw [← hL.1]
    exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  have hxO : ∀ i, x i ∈ maximalIdeal O := fun i => (hmemO _).mp (hxD i)
  have hYO : ∀ j, Y j ∈ maximalIdeal O := fun j => (hmemO _).mp (hYD j)
  have heO : ∀ j, e j ∈ maximalIdeal O := hO.mem_maximalIdeal
  have : (logVertexIdeal (fun i => algebraMap O (logCompletion O) (x i))
      (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j))
      N nY nE).IsPrime := (logVertexIdeal_isMaximal _ _ _ N nY nE hxD hYD heD).isPrime
  have : IsNoetherianRing (logCompletion O) := Excellent.completionFacts_isNoetherianRing O
  have : IsNoetherianRing (logVertexAlgebra (fun i => algebraMap O (logCompletion O) (x i))
      (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j))
      N nY nE) := by
    have hfin : (({Laurent.tau 0} ∪
        Set.range (fun i => Laurent.monomial (fun _ => -(N : ℤ)) (algebraMap O (logCompletion O) (x i))) ∪
        Set.range (fun j => Laurent.monomial (fun _ => -(nY j : ℤ)) (algebraMap O (logCompletion O) (Y j))) ∪
        Set.range (fun j => Laurent.monomial (fun _ => -(nE j : ℤ)) (algebraMap O (logCompletion O) (e j))) :
          Set (Laurent (logCompletion O) 1))).Finite :=
      (((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)).union
        (Set.finite_range _)
    have hfg : (logVertexAlgebra (fun i => algebraMap O (logCompletion O) (x i))
        (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j))
        N nY nE).FG := ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩
    have := (Subalgebra.fg_iff_finiteType _).mp hfg
    exact Algebra.FiniteType.isNoetherianRing (logCompletion O) _
  have : IsNoetherianRing (Localization.AtPrime (logVertexIdeal
      (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j))
      (fun j => algebraMap O (logCompletion O) (e j)) N nY nE)) :=
    IsLocalization.isNoetherianRing (logVertexIdeal
      (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j))
      (fun j => algebraMap O (logCompletion O) (e j)) N nY nE).primeCompl _ inferInstance
  obtain ⟨Φ, hΦT, hΦX, hΦY, hΦE, -⟩ := logDrop_completion_equiv x Y e N nY nE hxO hYO heO
  have hgerm : IsLogGerm (logCompletion O) (fun j => algebraMap O (logCompletion O) (e j)) p₀ (d + 2) := by
    have h1 := logDropAsm_reindex hNO.1 (Fintype.equivFin (Fin s))
    convert h1 using 1
    funext j
    simp [logOFamily]
  have hS : IsLogDropData (e := fun j => algebraMap O (logCompletion O) (e j)) p₀ d gau
      (fun i => algebraMap O (logCompletion O) (x i)) (fun j => algebraMap O (logCompletion O) (Y j))
      (fun k => algebraMap O (logCompletion O) (u k)) w N nY nE :=
    { germ := hgerm
      dim_le := by rw [Excellent.completionFacts_ringKrullDim]; exact hdim
      good := hg
      lift := hL
      mem := hε
      allowed := by
        rcases hallowed with h | h
        · exact Or.inl h
        · right
          rw [hNO.2]
          have := congrArg (algebraMap O (logCompletion O)) h
          simpa using this
      N_pos := hN
      w_eq := hw
      ep_eq := hεN }
  have hGO := logDrop_isLogGerm e hO hdim gau x Y u w hL hε hallowed N nY nE hN hw hεN
  have hfamD : (fun j => Φ (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) j)) =
      logDropFamily (fun i => algebraMap O (logCompletion O) (x i))
        (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j))
        N nY nE (logVertexIdeal (fun i => algebraMap O (logCompletion O) (x i))
          (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j))
          N nY nE) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hΦT
    · exact hΦE j
  have hGD := (logGerm_ringEquiv Φ _ hGO gau).1
  rw [hfamD] at hGD
  obtain ⟨-, G2, G3, G4, G5⟩ := logDrop_germ hS hGD
  obtain ⟨-, T2, T3, T4, T5⟩ := logGerm_ringEquiv Φ.symm _ hGD gau
  have hfam : (fun j => Φ.symm (logDropFamily (fun i => algebraMap O (logCompletion O) (x i))
      (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j))
      N nY nE (logVertexIdeal (fun i => algebraMap O (logCompletion O) (x i))
        (fun j => algebraMap O (logCompletion O) (Y j)) (fun j => algebraMap O (logCompletion O) (e j))
        N nY nE) j)) = logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [RingEquiv.symm_apply_eq]
      exact hΦT.symm
    · rw [RingEquiv.symm_apply_eq]
      exact (hΦE j).symm
  rw [hfam] at T2 T3 T4 T5
  refine ⟨hGO, T2.trans G2, T3.trans G3, T4.trans G4, ?_⟩
  rw [T5, G5, Ideal.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · refine ⟨logVertexX x Y e N nY nE i, Or.inl (Or.inl ⟨i, rfl⟩), ?_⟩
      rw [eq_comm, RingEquiv.symm_apply_eq]
      exact (hΦX i).symm
    · refine ⟨logVertexY x Y e N nY nE j, Or.inl (Or.inr ⟨j, rfl⟩), ?_⟩
      rw [eq_comm, RingEquiv.symm_apply_eq]
      exact (hΦY j).symm
    · refine ⟨logVertexE x Y e N nY nE j, Or.inr ⟨j, hj, rfl⟩, ?_⟩
      rw [eq_comm, RingEquiv.symm_apply_eq]
      exact (hΦE j).symm
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · refine ⟨_, Or.inl (Or.inl ⟨i, rfl⟩), ?_⟩
      rw [RingEquiv.symm_apply_eq]
      exact (hΦX i).symm
    · refine ⟨_, Or.inl (Or.inr ⟨j, rfl⟩), ?_⟩
      rw [RingEquiv.symm_apply_eq]
      exact (hΦY j).symm
    · refine ⟨_, Or.inr ⟨j, hj, rfl⟩, ?_⟩
      rw [RingEquiv.symm_apply_eq]
      exact (hΦE j).symm

end LargeCharacteristic.Mixed

end
