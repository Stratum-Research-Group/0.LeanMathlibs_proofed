import LargeCharacteristic.Taylor
import LargeCharacteristic.Mixed.LogGerm.BaseChangeFlat
import LargeCharacteristic.Mixed.LogGerm.ConeStratumSteps
import LargeCharacteristic.Invariant.TayKernel
import LargeCharacteristic.FormalInverseFunction

noncomputable section

universe u

namespace LargeCharacteristic.Mixed

open MvPowerSeries

private theorem logTayFlat_constantCoeff_curry {ζ τ R : Type*} [CommRing R]
    (F : MvPowerSeries ζ (MvPowerSeries τ R)) :
    constantCoeff (coneStratumCurryEquiv ζ τ R F) = constantCoeff (constantCoeff F) := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply]
  exact (coneStratumCurryFun_coeff F 0).trans (by simp)

private theorem logTayFlat_curry_map {ζ τ R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F : MvPowerSeries ζ (MvPowerSeries τ R)) :
    coneStratumCurryEquiv ζ τ S (MvPowerSeries.map (MvPowerSeries.map f) F) =
      MvPowerSeries.map f (coneStratumCurryEquiv ζ τ R F) := by
  ext b
  rw [coeff_map]
  show coeff _ (coeff _ (MvPowerSeries.map (MvPowerSeries.map f) F)) = f (coeff _ (coeff _ F))
  rw [coeff_map, coeff_map]

private theorem logTayFlat_ringHom_ext {ζ ρ : Type*} [Fintype ζ] [Fintype ρ] {k K : Type u}
    [Field k] [Field K] (α β : MvPowerSeries ζ k →+* MvPowerSeries ρ K)
    (hC : ∀ c, α (C c) = β (C c)) (hX : ∀ z, α (X z) = β (X z))
    (hX0 : ∀ z, constantCoeff (α (X z)) = 0) : α = β := by
  classical
  have hpoly : α.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      β.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [hC]
    · intro z
      simp [hX]
  have hm : ∀ γ : MvPowerSeries ζ k →+* MvPowerSeries ρ K, (∀ z, constantCoeff (γ (X z)) = 0) →
      ∀ N : ℕ, ∀ g ∈ seriesMaximalIdeal ζ k ^ N, γ g ∈ seriesMaximalIdeal ρ K ^ N := by
    intro γ hγ N g hg
    have h1 : (seriesMaximalIdeal ζ k).map γ ≤ seriesMaximalIdeal ρ K := by
      refine (Ideal.map_mono
        (MonicSystem.riTay_seriesMaximalIdeal_le_span (σ := ζ) (k := k))).trans ?_
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact mem_seriesMaximalIdeal.2 (hγ z)
    have h2 : (seriesMaximalIdeal ζ k ^ N).map γ ≤ seriesMaximalIdeal ρ K ^ N := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono h1 N
    exact h2 (Ideal.mem_map_of_mem γ hg)
  ext1 f
  rw [← sub_eq_zero]
  refine FormalInverseFunction.eq_zero_of_forall_mem_pow fun N => ?_
  set q : MvPolynomial ζ k := MvPowerSeries.truncTotal N f with hqdef
  have hq : f - (q : MvPowerSeries ζ k) ∈ seriesMaximalIdeal ζ k ^ N := by
    refine (le_seriesOrder_iff_mem_pow _ N).1 (MvPowerSeries.nat_le_order fun d hd => ?_)
    rw [map_sub, MvPolynomial.coeff_coe, hqdef, MvPowerSeries.coeff_truncTotal _ hd, sub_self]
  have hαβ : α q = β q := RingHom.congr_fun hpoly q
  have hsplit : α f - β f = α (f - q) - β (f - q) := by
    rw [map_sub, map_sub, hαβ]
    ring
  rw [hsplit]
  exact Ideal.sub_mem _ (hm α hX0 N _ hq) (hm β (fun z => hX z ▸ hX0 z) N _ hq)

theorem logTayMap_flat {p : ℕ} [Fact p.Prime] {k k' : Type u} [Field k] [Field k'] [CharP k p]
    [CharP k' p] {ζ σ : Type} {ι : Type*} [Fintype ζ] [Fintype σ] {j : k →+* k'} {b : ι → k} {s : Set ι}
    [Fintype s] {θ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ)) k'}
    (hθ : IsTayMap p j b s θ) : θ.Flat := by
  classical
  obtain ⟨T, hT, hθC⟩ := hθ.exists_taylor
  let P : MvPowerSeries (ζ ⊕ (s ⊕ σ)) k →+* MvPowerSeries (s ⊕ σ) k :=
    constantCoeff.comp ((coneStratumCurryEquiv ζ (s ⊕ σ) k).symm :
      MvPowerSeries (ζ ⊕ (s ⊕ σ)) k →+* MvPowerSeries ζ (MvPowerSeries (s ⊕ σ) k))
  let I : MvPowerSeries (s ⊕ σ) k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ)) k :=
    (coneStratumCurryEquiv ζ (s ⊕ σ) k :
      MvPowerSeries ζ (MvPowerSeries (s ⊕ σ) k) →+* MvPowerSeries (ζ ⊕ (s ⊕ σ)) k).comp C
  have hP : ∀ g, P g = constantCoeff ((coneStratumCurryEquiv ζ (s ⊕ σ) k).symm g) := fun _ => rfl
  have hI : ∀ r, I r = coneStratumCurryEquiv ζ (s ⊕ σ) k (C r) := fun _ => rfl
  have hEC : ∀ c : k, coneStratumCurryEquiv ζ (s ⊕ σ) k (C (C c)) = C c := fun c => by
    rw [coneStratumCurryEquiv_C, MvPowerSeries.rename_C]
  have hEX : ∀ t : s ⊕ σ, coneStratumCurryEquiv ζ (s ⊕ σ) k (C (X t)) = X (Sum.inr t) :=
    fun t => by
      rw [coneStratumCurryEquiv_C, MvPowerSeries.rename_X]
      rfl
  have hIPC : ∀ c : k, I (P (C c)) = C c := fun c => by
    rw [hP, show (coneStratumCurryEquiv ζ (s ⊕ σ) k).symm (C c) = C (C c) from
      (RingEquiv.symm_apply_eq _).2 (hEC c).symm, constantCoeff_C, hI, hEC]
  have hIPX : ∀ t : s ⊕ σ, I (P (X (Sum.inr t))) = X (Sum.inr t) := fun t => by
    rw [hP, show (coneStratumCurryEquiv ζ (s ⊕ σ) k).symm (X (Sum.inr t)) = C (X t) from
      (RingEquiv.symm_apply_eq _).2 (hEX t).symm, constantCoeff_C, hI, hEX]
  have hcc : ∀ g, constantCoeff (I (P g)) = constantCoeff g := fun g => by
    rw [hI, logTayFlat_constantCoeff_curry, constantCoeff_C, hP, ← logTayFlat_constantCoeff_curry,
      RingEquiv.apply_symm_apply]
  have hIPT : (I.comp P).comp T = T := by
    refine MonicSystem.riTay_kernel_ringHom_ext (p := p) hθ.isPBasis.isPGenerating
      (fun x => hcc (T x)) (fun i => ?_)
    show I (P (T (b i))) = T (b i)
    by_cases hi : i ∈ s
    · rw [hT.apply_of_mem i hi, map_add, map_add, hIPC]
      exact congrArg _ (hIPX _)
    · rw [hT.apply_of_not_mem i hi, hIPC]
  let φ : k →+* MvPowerSeries (s ⊕ σ) k' := (MvPowerSeries.map j).comp (P.comp T)
  have hθ' : θ = (coneStratumCurryEquiv ζ (s ⊕ σ) k' :
      MvPowerSeries ζ (MvPowerSeries (s ⊕ σ) k') →+* MvPowerSeries (ζ ⊕ (s ⊕ σ)) k').comp
      (MvPowerSeries.map (σ := ζ) φ) := by
    refine logTayFlat_ringHom_ext _ _ (fun c => ?_) (fun z => ?_) (fun z => ?_)
    · rw [hθC]
      show _ = coneStratumCurryEquiv ζ (s ⊕ σ) k' (MvPowerSeries.map φ (C c))
      rw [MvPowerSeries.map_C]
      show _ = coneStratumCurryEquiv ζ (s ⊕ σ) k' (C (MvPowerSeries.map j (P (T c))))
      rw [show (C (MvPowerSeries.map j (P (T c))) : MvPowerSeries ζ (MvPowerSeries (s ⊕ σ) k')) =
          MvPowerSeries.map (MvPowerSeries.map j) (C (P (T c))) from (MvPowerSeries.map_C _ _).symm,
        logTayFlat_curry_map, ← hI]
      exact congrArg _ (RingHom.congr_fun hIPT c).symm
    · rw [hθ.apply_X]
      show _ = coneStratumCurryEquiv ζ (s ⊕ σ) k' (MvPowerSeries.map φ (X z))
      rw [MvPowerSeries.map_X, coneStratumCurryEquiv_X]
    · rw [hθ.apply_X, constantCoeff_X]
  rw [hθ']
  exact RingHom.Flat.comp (logMvPowerSeries_map_flat φ)
    (RingHom.Flat.of_bijective (coneStratumCurryEquiv ζ (s ⊕ σ) k').bijective)

end LargeCharacteristic.Mixed

end

