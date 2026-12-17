import LargeCharacteristic.Mixed.LogGerm.ConeRankS0Data
import LargeCharacteristic.Mixed.LogGerm.ConeRankS0Gr

noncomputable section

universe u

open scoped Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section ConeRankS0

variable {D : Type u} [CommRing D] [IsLocalRing D] {m a f : ℕ}
  {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin 0 → ℕ}

theorem coneRankS0_data_rank {p₀ N₀ : ℕ} {e : Fin 0 → D} (hD : IsLogGerm D e p₀ N₀)
    [IsReduced D] [IsNoetherianRing D]
    (hspan : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal D)
    (hdim : ringKrullDim D = ((a + f + 0 : ℕ) : WithBot ℕ∞))
    (hred : ∃ M : ℕ, (maximalIdeal D).map (logStratumMk D e) ^ (M + 1) =
      Ideal.span (Set.range (fun j => logStratumMk D e (Y j)) ∪
        Set.range (fun k => logStratumMk D e (u k))) *
        (maximalIdeal D).map (logStratumMk D e) ^ M)
    (hN : 0 < N) (hnY : ∀ j, 0 < nY j)
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N)
    [(coneRankS0Data e nE x Y N nY hN hnY hmem).P.IsPrime] :
    (coneRankS0Data e nE x Y N nY hN hnY hmem).rank = logMu D e := by
  classical
  haveI : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  set Dd := coneRankS0Data e nE x Y N nY hN hnY hmem with hDd
  set p := ringChar (ResidueField D) with hpdef
  haveI : Fact p.Prime := ⟨hD.prime_residueChar⟩
  have hp0 : ((p : ℕ) : D) = 0 := by
    rcases hD.vertical with h | ⟨h0, _⟩
    · exact h
    · exact absurd h0 (lt_irrefl 0)
  haveI : CharP D p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp0
  haveI : CharP (ResidueField D) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (residue D), hp0, map_zero])
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := D)
  set t : Fin (a + f) → D := Fin.append Y u with ht
  have hrangeE : Set.range e = ∅ := Set.range_eq_empty e
  have hspan' : Ideal.span (Set.range x ∪ Set.range t) = maximalIdeal D := by
    rw [← hspan, hrangeE, Set.union_empty, ht, coneRank_range_append, Set.union_assoc]
  have hn : ringKrullDim D = ((a + f : ℕ) : WithBot ℕ∞) := hdim
  have hWsub : ∀ l : ℕ, 1 ≤ l →
      weightedMonomialIdeal Y (fun j => (nY j : ℝ) / N) l ≤ Ideal.span (Set.range t) := by
    intro l hl
    rw [weightedMonomialIdeal, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j, ((b j : ℕ) : ℝ) * ((nY j : ℝ) / N) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hall j]; simp
      rw [h0] at hb
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    rw [SetLike.mem_coe, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _
      (Ideal.subset_span (show Y j ∈ Set.range t from ⟨Fin.castAdd f j, by rw [ht, Fin.append_left]⟩)) _
      (Nat.pos_of_ne_zero hj))
  have hnil : ∀ i, ∃ r : ℕ, x i ^ r ∈ Ideal.span (Set.range t) := by
    intro i
    refine ⟨Dd.μ i, ?_⟩
    have hrel := Dd.relation i
    have hx : x i ^ Dd.μ i = -∑ l ∈ Finset.Icc 1 (Dd.μ i), Dd.c i l * x i ^ (Dd.μ i - l) :=
      eq_neg_of_add_eq_zero_left hrel
    rw [hx]
    refine neg_mem (sum_mem fun l hl => Ideal.mul_mem_right _ _ ?_)
    have hl1 := Finset.mem_Icc.1 hl
    exact hWsub l hl1.1 (Dd.c_mem i l hl1.1 hl1.2)
  obtain ⟨Φ, hΦC, hΦX, hΦ, hΦsurj⟩ :=
    Descent.liftProjection_exists_projection ι hι hn t x hspan' hnil

  let θ : MvPowerSeries (Fin a ⊕ Fin f) (ResidueField D) ≃+*
      MvPowerSeries (Fin (a + f)) (ResidueField D) :=
    (MvPowerSeries.renameEquiv (ResidueField D) finSumFinEquiv).toRingEquiv
  let ψ : MvPowerSeries (Fin a ⊕ Fin f) (ResidueField D) →+* D := Φ.comp (θ : _ →+* _)
  have hθX : ∀ v, θ (MvPowerSeries.X v) = MvPowerSeries.X (finSumFinEquiv v) := fun v => by
    show MvPowerSeries.rename finSumFinEquiv (MvPowerSeries.X v) = _
    rw [MvPowerSeries.rename_X]
  have hψX : ∀ j, ψ (MvPowerSeries.X (Sum.inl j)) = Y j := fun j => by
    show Φ (θ (MvPowerSeries.X (Sum.inl j))) = Y j
    rw [hθX, finSumFinEquiv_apply_left, hΦX, ht, Fin.append_left]
  have hψinj : Function.Injective ψ := hΦ.injective.comp θ.injective
  have hψfin : ψ.Finite := hΦ.finite.comp (RingHom.Finite.of_surjective _ θ.surjective)
  have hψΦ : ψ.comp (θ.symm : _ →+* _) = Φ := by
    ext w
    simp [ψ]
  have hψsurj : Function.Surjective (MvPolynomial.eval₂Hom ψ fun i => algebraMap D D (x i)) := by
    intro d
    obtain ⟨q, hq⟩ := hΦsurj d
    refine ⟨MvPolynomial.map (θ.symm : _ →+* _) q, ?_⟩
    rw [MvPolynomial.eval₂Hom_map_hom, hψΦ]
    simpa using hq
  let Z : ConeRankData.ConeRankProjection Dd D (ResidueField D) f :=
    { ψ := ψ, injective := hψinj, finite := hψfin, map_X := fun j => (hψX j).trans (by rw [Algebra.algebraMap_self]; rfl),
      surjective := hψsurj }
  have hrank := Z.rank_eq_rank
  have hbase : (letI := ψ.toModule;
      genericRank (MvPowerSeries (Fin a ⊕ Fin f) (ResidueField D)) D) = projectionRank D Φ := by
    letI : Module (MvPowerSeries (Fin a ⊕ Fin f) (ResidueField D)) D := ψ.toModule
    letI : Module (MvPowerSeries (Fin (a + f)) (ResidueField D)) D := Φ.toModule
    exact logBasicMu_genericRank_congr (θ : _ →+* _) θ.bijective (AddEquiv.refl D)
      (fun r d => rfl)

  obtain ⟨hnt, hDDS⟩ := logStratum_isClassDD hD
  haveI := hnt
  have h0 : (⊥ : Ideal D) = (Ideal.span (Set.range e)).radical := by
    rw [hrangeE, Ideal.span_empty]
    exact (nilradical_eq_zero D).symm
  let E : D ≃+* logStratum D e := (RingEquiv.quotientBot D).symm.trans (Ideal.quotEquivOfEq h0)
  have hE : ∀ d, E d = logStratumMk D e d := fun d => rfl
  have hproj := ClassDDTransport.isProjection_transport E hΦ
  have hXt : ∀ i, ClassDDTransport.transportProj E Φ (MvPowerSeries.X i) =
      logStratumMk D e (t i) := by
    intro i
    show E (Φ ((ClassDDTransport.seriesEquiv E (a + f)).symm (MvPowerSeries.X i))) = _
    rw [ClassDDTransport.seriesEquiv_symm_apply, MvPowerSeries.map_X, hΦX, hE]
  have hfun : (fun i => ClassDDTransport.transportProj E Φ (MvPowerSeries.X i)) =
      Fin.append (fun j => logStratumMk D e (Y j)) (fun k => logStratumMk D e (u k)) := by
    funext i
    rw [hXt, ht]
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  have hredS : IsReductionProjection (logStratum D e) (ClassDDTransport.transportProj E Φ) := by
    obtain ⟨M, hM⟩ := hred
    refine ⟨hproj, M, ?_⟩
    have hmS : (maximalIdeal D).map (logStratumMk D e) = maximalIdeal (logStratum D e) :=
      map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
    have hpi : projectionIdeal (logStratum D e) (ClassDDTransport.transportProj E Φ) =
        Ideal.span (Set.range (fun j => logStratumMk D e (Y j)) ∪
          Set.range (fun k => logStratumMk D e (u k))) := by
      unfold projectionIdeal
      rw [hfun, coneRank_range_append]
    rw [← hmS, hpi]
    exact hM
  have hS := ClassDD.projectionRank_eq_mu hDDS hredS
  have hT := ClassDDTransport.projectionRank_transport E hΦ
  have hMu := ClassDDTransport.mu_eq E
  have hlog : logMu D e = ClassDD.mu D := by
    unfold logMu
    exact if_pos rfl
  rw [← hrank]
  exact hbase.trans (hT.symm.trans (hS.trans (hMu.trans hlog.symm)))

theorem coneRank_rank_s0 {p₀ N₀ : ℕ} {e : Fin 0 → D} (hD : IsLogGerm D e p₀ N₀)
    (hspan : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal D)
    (hdim : ringKrullDim D = ((a + f + 0 : ℕ) : WithBot ℕ∞))
    (hred : ∃ M : ℕ, (maximalIdeal D).map (logStratumMk D e) ^ (M + 1) =
      Ideal.span (Set.range (fun j => logStratumMk D e (Y j)) ∪
        Set.range (fun k => logStratumMk D e (u k))) *
        (maximalIdeal D).map (logStratumMk D e) ^ M)
    (hN : 0 < N) (hnY : ∀ j, 0 < nY j)
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N)
    (hker : logConeKer x Y e N nY nE =
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}))
    [IsDomain (logConeBase x Y e N nY nE)] :
    (letI := (logConeMap x Y e N nY nE).toModule;
      genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE)) = logMu D e := by
  haveI := hD.isNoetherianRing
  haveI := hD.isReduced
  haveI : (coneRankS0Data e nE x Y N nY hN hnY hmem).P.IsPrime := by
    rw [coneRankS0_P hN hnY hmem hker]
    exact (Ideal.Quotient.isDomain_iff_prime _).1 inferInstance
  rw [coneRankS0_gr_rank hN hnY hmem hker,
    coneRankS0_data_rank hD hspan hdim hred hN hnY hmem]

end ConeRankS0

end LargeCharacteristic.Mixed

end
