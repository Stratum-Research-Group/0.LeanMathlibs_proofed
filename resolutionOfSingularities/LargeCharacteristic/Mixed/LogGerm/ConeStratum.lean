import LargeCharacteristic.Mixed.LogGerm.Cone
import LargeCharacteristic.Mixed.LogGerm.ConeStratumSteps
import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.LocalInvariant.Independence
import LargeCharacteristic.LocalInvariant.CharSystem
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.GaugeACC

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section ConeStratum

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

private theorem coneStratumMain_eq {F F' : MonicSystem (MvPolynomial (LogConeVar a nE)
      (logConeBase x Y e N nY nE)) (Fin m)} [IsDomain (logConeBase x Y e N nY nE)]
    (hF : IsLogConeSystem x Y e N nY nE F) (hF' : IsLogConeSystem x Y e N nY nE F') :
    F.deg = F'.deg ∧ ∀ i, F.f i = F'.f i := by
  refine ⟨hF.deg_eq.trans hF'.deg_eq.symm, fun i => ?_⟩
  have hinj : Function.Injective (algebraMap (MvPolynomial (LogConeVar a nE)
      (logConeBase x Y e N nY nE)) (FractionRing (MvPolynomial (LogConeVar a nE)
        (logConeBase x Y e N nY nE)))) := IsFractionRing.injective _ _
  exact Polynomial.map_injective _ hinj ((hF.map_eq i).trans (hF'.map_eq i).symm)

private theorem coneStratumMain_card (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    Fintype.card (Fin a) + Fintype.card (ConeStratumFree f nE) + 1 ≤ N₀ := by
  obtain ⟨n, hn, hdim, -⟩ := hS.germ.equidimensional
  have h1 : ((a + f + s : ℕ) : WithBot ℕ∞) = (n : WithBot ℕ∞) := hS.preLift.2.1.symm.trans hdim
  have h2 : a + f + s = n := by exact_mod_cast h1
  have h3 : Fintype.card {j : Fin s // nE j = 0} ≤ s := by
    simpa using Fintype.card_subtype_le (fun j : Fin s => nE j = 0)
  simp only [Fintype.card_fin, Fintype.card_sum]
  omega

private theorem coneStratumMain_admissible [IsDomain (logConeBase x Y e N nY nE)]
    (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) (hw1 : ∀ j, nY j ≤ N)
    {F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F) {κ : Type u} [Field κ]
    (α : logConeBase x Y e N nY nE ≃+* MvPowerSeries (ConeStratumFree f nE) κ) :
    (F.map (coneStratumRestrict a α)).Admissible 0
      (Centre.standard (coneStratumWeight (ConeStratumFree f nE) N nY)
        (coneStratumWeight_nonneg (ConeStratumFree f nE) N nY)) := by
  set C : Centre (Fin a ⊕ ConeStratumFree f nE) κ :=
    Centre.standard (coneStratumWeight (ConeStratumFree f nE) N nY)
      (coneStratumWeight_nonneg (ConeStratumFree f nE) N nY) with hC
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  obtain ⟨F', hF', -, hhom, -⟩ := logCone_exists_system hS
  obtain ⟨hdeg, hfeq⟩ := coneStratumMain_eq hF hF'
  refine ⟨?_, fun i l hl1 hl => ?_⟩
  · rintro (j | t)
    · show (nY j : ℝ) / N ≤ 1
      rw [div_le_one hNpos]
      exact_mod_cast hw1 j
    · show (0 : ℝ) ≤ 1
      exact zero_le_one
  simp only [Pi.zero_apply, Polynomial.taylor_zero, MonicSystem.map_f, MonicSystem.map_deg,
    Polynomial.coeff_map]
  set P := (F.f i).coeff (F.deg - l) with hP
  rw [← MvPolynomial.support_sum_monomial_coeff P, map_sum]
  refine Ideal.sum_mem _ fun b hb => ?_
  have hb' : b ∈ ((F'.f i).coeff (F'.deg - l)).support := by
    rw [← hfeq i, ← hdeg]
    exact hb
  have hw := hhom i l b (hdeg ▸ hl) hb'
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun v => pow_zero _),
    map_prod, Fintype.prod_sum_type]
  simp only [map_pow, coneStratumRestrict, MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr]
  by_cases he0 : ∃ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) ≠ 0
  · obtain ⟨j, hj⟩ := he0
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj), mul_zero, mul_zero]
    exact zero_mem _
  push Not at he0
  simp only [he0, pow_zero, Finset.prod_const_one, mul_one]
  refine Ideal.mul_mem_left _ _ ?_
  let b'' : (Fin a ⊕ ConeStratumFree f nE) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => b (Sum.inl j)) 0)
  have hfam : familyMonomial C.Y b'' = ∏ j, MvPowerSeries.X (Sum.inl j) ^ b (Sum.inl j) := by
    simp [familyMonomial, hC, Centre.standard, b'', Fintype.prod_sum_type]
  have hwt : (l : ℝ) ≤ exponentWeight C.w b'' := by
    have h0 : exponentWeight C.w b'' = ∑ j, (b (Sum.inl j) : ℝ) * ((nY j : ℝ) / N) := by
      simp [exponentWeight, hC, Centre.standard, b'', Fintype.sum_sum_type, coneStratumWeight]
    have hsum : ∑ j, b (Sum.inl j) * nY j = l * N := by
      simpa [he0] using hw
    have h1 : exponentWeight C.w b'' = ((∑ j, b (Sum.inl j) * nY j : ℕ) : ℝ) / N := by
      rw [h0]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, hsum]
    push_cast
    rw [mul_div_assoc, div_self hNpos.ne', mul_one]
  have := C.familyMonomial_mem_ideal hwt
  rwa [hfam] at this

set_option maxHeartbeats 1000000 in
theorem logCone_restrict_inv_of_supp (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    [IsDomain (logConeBase x Y e N nY nE)]
    {F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F)
    (hJ : logInv1 D (fun j => if 0 < nE j then e j else 0) g =
      ENNReal.ofReal (g.psi fun j => (w j : ℝ))) :
    logSystemInv g (F.map (logConeRestrict x Y e N nY nE)) =
      ENNReal.ofReal (g.psi fun j => (w j : ℝ)) := by
  classical
  have hSd := hS.toIsLogConeData
  have hnt := coneStratum_nontrivial hSd
  have hNposQ : (0 : ℚ) < N := by exact_mod_cast hS.N_pos
  have hw1 : ∀ j, nY j ≤ N := by
    intro j
    have h := (hS.lift.2.2.1 j).2
    rw [hS.w_eq j, div_le_one hNposQ] at h
    exact_mod_cast h
  obtain ⟨φ, hφ, htf, hY, hu, he, hsurj, α, hα⟩ := coneStratum_projection hSd hw1
  obtain ⟨F₀, hF₀⟩ := LocalInvariant.exists_isCharacteristicSystem hφ.isProjection
    (fun i => logStratumMk D (coneStratumFamily e nE) (x i))
  have hadm₀ := coneStratum_admissible hSd hw1 hφ htf hY hF₀
  have hcard := coneStratumMain_card hSd

  have hwt : ∀ v, 0 ≤ coneStratumWeight (ConeStratumFree f nE) N nY v :=
    coneStratumWeight_nonneg (ConeStratumFree f nE) N nY
  have hpsi : g.psi (coneStratumWeight (ConeStratumFree f nE) N nY) =
      g.psi fun j => (w j : ℝ) := by
    have hwj : (fun j => (w j : ℝ)) = fun j => (nY j : ℝ) / N := by
      funext j
      rw [hS.w_eq j]
      push_cast
      rfl
    rw [hwj]
    exact g.psi_sum_elim_zero (fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by rw [hNg]; omega)

  have hinvS : ClassDD.inv (logStratum D (coneStratumFamily e nE)) g =
      ENNReal.ofReal (g.psi fun j => (w j : ℝ)) := by
    have h : logInv1 D (coneStratumFamily e nE) g = _ := hJ
    unfold logInv1 at h
    rw [dif_pos hnt] at h
    exact h
  have : Fact (ringChar (ResidueField D)).Prime := ⟨hS.germ.prime_residueChar⟩
  have : CharP (ResidueField (logStratum D (coneStratumFamily e nE)))
      (ringChar (ResidueField D)) := by
    rw [← coneStratum_ringChar hSd]
    exact ringChar.charP _
  have hDD := coneStratum_isClassDD hSd hw1
  have hdimS : ringKrullDim (logStratum D (coneStratumFamily e nE)) < Ng := by
    obtain ⟨n, hn, hdim, -⟩ := hS.germ.equidimensional
    refine lt_of_le_of_lt (ringKrullDim_quotient_le _) ?_
    rw [hdim, hNg]
    exact_mod_cast (show n < N₀ by omega)
  have hinvF₀ : ClassDD.inv (logStratum D (coneStratumFamily e nE)) g = F₀.inv g :=
    ClassDD.inv_eq_inv hDD g hg hdimS hφ hsurj hF₀
  have hopt : F₀.IsOptimal g 0 (Centre.standard _ hwt) :=
    ⟨hadm₀, by
      show ENNReal.ofReal (g.psi (coneStratumWeight (ConeStratumFree f nE) N nY)) = _
      rw [hpsi, ← hinvS, hinvF₀]⟩
  have hσ : Fintype.card (Fin a ⊕ ConeStratumFree f nE) ≤ Ng := by
    rw [Fintype.card_sum, hNg]
    omega
  have hinit : (F₀.initialSystem (coneStratumWeight (ConeStratumFree f nE) N nY)).inv g =
      F₀.inv g := F₀.inv_initialSystem g hg hσ _ hwt hopt

  set Φ₀ := coneStratumSeriesEquiv a α with hΦ₀
  have hF₁ : (F.map (logConeRestrict x Y e N nY nE)).map Φ₀.toRingHom =
      F.map (coneStratumRestrict a α) := by
    rw [MonicSystem.map_map, hΦ₀, coneStratumSeriesEquiv_comp_logConeRestrict]

  have hroots := coneStratum_roots_initial_subset (F := F) (φ := φ) (α := α)
    hSd hw1 hF hφ htf hY hu he hsurj hα hF₀
  have hlow : ENNReal.ofReal (g.psi fun j => (w j : ℝ)) ≤
      (F.map (coneStratumRestrict a α)).inv g := by
    refine le_iInf₂ fun c C => le_iInf fun hC => ?_
    have hP : (F₀.initialSystem (coneStratumWeight (ConeStratumFree f nE) N nY)).Admissible c C :=
      coneStratum_admissible_of_roots
        (P := F₀.initialSystem (coneStratumWeight (ConeStratumFree f nE) N nY))
        (Q := F.map (coneStratumRestrict a α)) hroots hC
    calc ENNReal.ofReal (g.psi fun j => (w j : ℝ))
        = (F₀.initialSystem (coneStratumWeight (ConeStratumFree f nE) N nY)).inv g :=
          hinvS.symm.trans (hinvF₀.trans hinit.symm)
      _ ≤ ENNReal.ofReal (g.psi C.w) := MonicSystem.inv_le _ g hP
  apply le_antisymm
  ·
    refine iInf_le_of_le (ResidueField (logStratum D (coneStratumFamily e nE)))
      (iInf_le_of_le inferInstance (iInf_le_of_le (Fin a ⊕ ConeStratumFree f nE)
        (iInf_le_of_le inferInstance (iInf_le_of_le Φ₀ ?_))))
    rw [hF₁]
    refine ((F.map (coneStratumRestrict a α)).inv_le g
      (coneStratumMain_admissible hSd hw1 hF α)).trans (le_of_eq ?_)
    show ENNReal.ofReal (g.psi (coneStratumWeight (ConeStratumFree f nE) N nY)) = _
    rw [hpsi]
  ·
    refine le_iInf fun κ' => le_iInf fun _ => le_iInf fun τ' => le_iInf fun _ => le_iInf fun Φ => ?_
    set β := Φ₀.symm.trans Φ with hβ
    have hdimeq : ringKrullDim (MvPowerSeries (Fin a ⊕ ConeStratumFree f nE)
        (ResidueField (logStratum D (coneStratumFamily e nE)))) = ringKrullDim (MvPowerSeries τ' κ') :=
      ringKrullDim_eq_of_ringEquiv β
    rw [ringKrullDim_mvPowerSeries, ringKrullDim_mvPowerSeries] at hdimeq
    have hcardeq : Fintype.card (Fin a ⊕ ConeStratumFree f nE) = Fintype.card τ' := by
      exact_mod_cast hdimeq
    have hmap : (F.map (logConeRestrict x Y e N nY nE)).map Φ.toRingHom =
        (F.map (coneStratumRestrict a α)).map β.toRingHom := by
      have hcomp : β.toRingHom.comp Φ₀.toRingHom = Φ.toRingHom :=
        RingHom.ext fun z => by simp [hβ]
      rw [← hF₁, MonicSystem.map_map (F.map (logConeRestrict x Y e N nY nE)) Φ₀.toRingHom
        β.toRingHom, hcomp]
    rw [hmap, MonicSystem.inv_map_ringEquiv _ β (Fintype.equivOfCardEq hcardeq) g]
    exact hlow

theorem logCone_restrict_inv (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hpos : ∀ j, 0 < nE j) [IsDomain (logConeBase x Y e N nY nE)]
    {F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F) :
    logSystemInv g (F.map (logConeRestrict x Y e N nY nE)) = logInv1 D e g := by
  have he : (fun j => if 0 < nE j then e j else 0) = e := funext fun j => if_pos (hpos j)
  have hc : logInv1 D e g = ENNReal.ofReal (g.psi fun j => (w j : ℝ)) := hS.lift.2.2.2.1.symm
  rw [hc]
  exact logCone_restrict_inv_of_supp g hS hNg hg hF (by rw [he]; exact hc)

end ConeStratum

end LargeCharacteristic.Mixed

end
