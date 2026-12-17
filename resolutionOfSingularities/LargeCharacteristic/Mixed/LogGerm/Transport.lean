import LargeCharacteristic.Mixed.LogGerm.Optimal
import LargeCharacteristic.LocalInvariant.RingEquivTransport

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

theorem logTransport_vl_congr {D : Type*} [CommRing D] {s t : ℕ} (z : Fin s → D) (ω : Fin s → ℝ)
    (z' : Fin t → D) (ω' : Fin t → ℝ) (a : ℝ)
    (h : ∀ (v : RealValuation D) (r : ℝ), (∀ y : D, 0 ≤ v y) →
      ((∀ i, ((ω i * r : ℝ) : WithTop ℝ) ≤ v (z i)) ↔
        (∀ i, ((ω' i * r : ℝ) : WithTop ℝ) ≤ v (z' i)))) :
    valuativeLevel z ω a = valuativeLevel z' ω' a := by
  ext g
  constructor
  · exact fun hg v hv h0 r hr hz => hg v hv h0 r hr ((h v r h0).2 hz)
  · exact fun hg v hv h0 r hr hz => hg v hv h0 r hr ((h v r h0).1 hz)

theorem logTransport_vl_map {R R' : Type*} [CommRing R] [CommRing R'] (F : R ≃+* R') {s : ℕ}
    (z : Fin s → R) (ω : Fin s → ℝ) (a : ℝ) {x : R} (hx : x ∈ valuativeLevel z ω a) :
    F x ∈ valuativeLevel (fun i => F (z i)) ω a := by
  intro v hv h0 r hr hz
  have hsupp : (v.comap (F : R →+* R')).supp = v.supp.comap (F : R →+* R') := by
    ext y
    simp only [AddValuation.mem_supp_iff, Ideal.mem_comap]
    exact Iff.rfl
  have hv' : (v.comap (F : R →+* R')).supp ∈ minimalPrimes R := by
    rw [hsupp]
    have := Ideal.minimalPrimes_comap_of_surjective (f := (F : R →+* R')) F.surjective hv
    have hb : Ideal.comap (F : R →+* R') (⊥ : Ideal R') = ⊥ :=
      Ideal.comap_bot_of_injective _ F.injective
    rw [hb] at this
    exact this
  exact hx (v.comap (F : R →+* R')) hv' (fun y => h0 (F y)) r hr (fun i => hz i)

theorem logTransport_psi_comp {N : ℕ} (g : Gauge N) {σ σ' : Type*} [Fintype σ] [Fintype σ']
    (π : σ' ≃ σ) (w : σ → ℝ) : g.psi (w ∘ π) = g.psi w := by
  unfold Gauge.psi
  let Φ : (σ' ↪ Fin N) ≃ (σ ↪ Fin N) := Equiv.embeddingCongr π (Equiv.refl _)
  rw [← Φ.symm.iSup_comp]
  congr 1
  funext ι
  refine Fintype.sum_equiv π _ _ fun s' => ?_
  simp [Φ, Equiv.embeddingCongr]

theorem logTransport_forall_append {D : Type*} [CommRing D] {a s : ℕ} (v : RealValuation D) (r : ℝ)
    (Y : Fin a → D) (e : Fin s → D) (w : Fin a → ℝ) (ε : Fin s → ℝ) :
    (∀ i, ((Fin.append w ε i * r : ℝ) : WithTop ℝ) ≤ v (Fin.append Y e i)) ↔
      (∀ i, ((w i * r : ℝ) : WithTop ℝ) ≤ v (Y i)) ∧ (∀ j, ((ε j * r : ℝ) : WithTop ℝ) ≤ v (e j)) := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd s i), fun j => by simpa using h (Fin.natAdd a j)⟩
  · rintro ⟨h1, h2⟩ i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa using h1 i
    · simpa using h2 j

theorem logTransport_map_maximalIdeal {R R' : Type*} [CommRing R] [IsLocalRing R] [CommRing R']
    [IsLocalRing R'] (E : R ≃+* R') : (maximalIdeal R).map (E : R →+* R') = maximalIdeal R' := by
  rw [Ideal.map_comap_of_equiv]
  ext y
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
  constructor
  · intro h hu
    exact h ((isUnit_map_iff E.symm y).2 hu)
  · intro h hu
    exact h ((isUnit_map_iff E.symm y).1 hu)

theorem logTransport_genericRank_ringEquiv {A M M' : Type*} [CommRing A] [IsDomain A] [CommRing M]
    [CommRing M'] (ψ : A →+* M) (Q : M ≃+* M') :
    (letI := ((Q : M →+* M').comp ψ).toModule; genericRank A M') =
      (letI := ψ.toModule; genericRank A M) := by
  let i1 : Module A M := ψ.toModule
  let i2 : Module A M' := ((Q : M →+* M').comp ψ).toModule
  let L : M ≃ₗ[A] M' :=
    { Q.toAddEquiv with
      map_smul' := fun a m => by
        show Q (ψ a * m) = Q (ψ a) * Q m
        exact map_mul Q _ _ }
  unfold genericRank
  exact (LinearEquiv.finrank_eq (LinearEquiv.baseChange A (FractionRing A) M M' L)).symm

section RingEquiv

variable {D D' : Type u} [CommRing D] [IsLocalRing D] [CommRing D'] [IsLocalRing D']
  (E : D ≃+* D') {s : ℕ} (e : Fin s → D) (e' : Fin s → D') (he : ∀ k, e' k = E (e k))

include he

theorem logTransport_span_range_map :
    Ideal.span (Set.range e') = (Ideal.span (Set.range e)).map (E : D →+* D') := by
  have h : e' = (E : D → D') ∘ e := funext he
  rw [h, Set.range_comp, Ideal.map_span]
  rfl

theorem logTransport_rad_map :
    (Ideal.span (Set.range e')).radical = ((Ideal.span (Set.range e)).radical).map (E : D →+* D') := by
  rw [logTransport_span_range_map E e e' he, Ideal.map_comap_of_equiv, Ideal.map_comap_of_equiv,
    Ideal.comap_radical]

def logTransportStrat : logStratum D e ≃+* logStratum D' e' :=
  Ideal.quotientEquiv _ _ E (logTransport_rad_map E e e' he)

theorem logTransportStrat_mk (y : D) :
    logTransportStrat E e e' he (logStratumMk D e y) = logStratumMk D' e' (E y) := by
  simp [logTransportStrat]

theorem logTransport_inv1_eq {N : ℕ} (g : Gauge N) : logInv1 D' e' g = logInv1 D e g := by
  unfold logInv1
  by_cases h : Nontrivial (logStratum D e)
  · have h' : Nontrivial (logStratum D' e') := (logTransportStrat E e e' he).symm.toEquiv.nontrivial
    rw [dif_pos h, dif_pos h']
    exact ClassDDTransport.inv_eq (logTransportStrat E e e' he) g
  · have h' : ¬ Nontrivial (logStratum D' e') := fun h' =>
      h ((logTransportStrat E e e' he).toEquiv.nontrivial)
    rw [dif_neg h, dif_neg h']

theorem logTransport_lift_map {N : ℕ} (g : Gauge N) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
    {u : Fin f → D} {w : Fin a → ℚ} (hL : IsLogGermLift (e := e) g x Y u w) :
    IsLogGermLift (e := e') g (fun i => E (x i)) (fun j => E (Y j)) (fun k => E (u k)) w := by
  obtain ⟨hspan, hdim, hw, hψ, hx⟩ := hL
  refine ⟨?_, ?_, hw, ?_, ?_⟩
  · have hset : Set.range (fun i => E (x i)) ∪ Set.range (fun j => E (Y j)) ∪
        Set.range (fun k => E (u k)) ∪ Set.range e' =
        (E : D → D') '' (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) := by
      simp only [Set.image_union, ← Set.range_comp]
      congr 1
      congr 1
      funext k
      simp [he]
    rw [hset, ← Ideal.map_span, hspan]
    exact logTransport_map_maximalIdeal E
  · rw [← ringKrullDim_eq_of_ringEquiv E]
    exact hdim
  · rw [logTransport_inv1_eq E e e' he]
    exact hψ
  · intro i
    have := logTransport_vl_map (logTransportStrat E e e' he) _ (fun j => ((w j : ℚ) : ℝ)) 1 (hx i)
    simpa only [logTransportStrat_mk] using this

theorem logTransport_append_map {a : ℕ} (Y : Fin a → D) :
    (fun k => E (Fin.append Y e k)) = Fin.append (fun j => E (Y j)) e' := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp
  · simp [he]

theorem logTransport_omega_map {m a : ℕ} {x : Fin m → D} {Y : Fin a → D} {w : Fin a → ℚ}
    {ε : Fin s → ℝ} (hε : ε ∈ logOmega (e := e) x Y w) :
    ε ∈ logOmega (e := e') (fun i => E (x i)) (fun j => E (Y j)) w := by
  refine ⟨hε.1, fun i => ?_⟩
  have := logTransport_vl_map E _ (Fin.append (fun j => (w j : ℝ)) ε) 1 (hε.2 i)
  rwa [logTransport_append_map E e e' he] at this

theorem logTransport_omegaStar_sub {N : ℕ} (g : Gauge N) :
    logOmegaStar D e g ⊆ logOmegaStar D' e' g := by
  rintro ε ⟨m, a, f, x, Y, u, w, hL, hε⟩
  exact ⟨m, a, f, _, _, _, w, logTransport_lift_map E e e' he g hL, logTransport_omega_map E e e' he hε⟩

theorem logTransport_filt_map {m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) (r : ℝ) :
    (logFiltration (e := e) x Y w ε r).map (E : D →+* D') =
      logFiltration (e := e') (fun i => E (x i)) (fun j => E (Y j)) w ε r := by
  unfold logFiltration
  rw [Ideal.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨z, ⟨α, β, γ, hw, rfl⟩, rfl⟩
    exact ⟨α, β, γ, hw, by simp [map_prod, map_pow, he]⟩
  · rintro ⟨α, β, γ, hw, rfl⟩
    exact ⟨_, ⟨α, β, γ, hw, rfl⟩, by simp [map_prod, map_pow, he]⟩

theorem logTransport_he_symm : ∀ k, e k = E.symm (e' k) := fun k => by
  rw [he, RingEquiv.symm_apply_apply]

theorem logTransport_omegaStar_eq {N : ℕ} (g : Gauge N) : logOmegaStar D' e' g = logOmegaStar D e g :=
  Set.Subset.antisymm (logTransport_omegaStar_sub E.symm e' e (logTransport_he_symm E e e' he) g)
    (logTransport_omegaStar_sub E e e' he g)

theorem logTransport_inv2_eq {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) :
    logInv2 D' e' g g₂ = logInv2 D e g g₂ := by
  unfold logInv2
  rw [logTransport_omegaStar_eq E e e' he g]

theorem logTransport_val_eq {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) :
    logVal D' e' g g₂ = logVal D e g g₂ := by
  unfold logVal
  rw [logTransport_inv1_eq E e e' he, logTransport_inv2_eq E e e' he]

theorem logTransport_epStar_eq {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) :
    logEpStar D' e' g g₂ = logEpStar D e g g₂ := by
  unfold logEpStar
  rw [logTransport_omegaStar_eq E e e' he g, logTransport_inv2_eq E e e' he g g₂]

theorem logTransport_dIdeal_le {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) (r : ℝ) :
    (logDIdeal D e g g₂ r).map (E : D →+* D') ≤ logDIdeal D' e' g g₂ r := by
  have he' := logTransport_he_symm E e e' he
  conv_rhs => unfold logDIdeal
  simp only [le_iInf_iff]
  intro m a f x' Y' u' w ε hL hε hψ
  have hL' := logTransport_lift_map E.symm e' e he' g hL
  have hε' := logTransport_omega_map E.symm e' e he' hε
  have hψ' : ENNReal.ofReal (g₂.psi ε) = logInv2 D e g g₂ := by
    rw [hψ, logTransport_inv2_eq E e e' he]
  have hle : logDIdeal D e g g₂ r ≤ logFiltration (e := e) (fun i => E.symm (x' i))
      (fun j => E.symm (Y' j)) w ε r := by
    unfold logDIdeal
    exact iInf_le_of_le m <| iInf_le_of_le a <| iInf_le_of_le f <| iInf_le_of_le _ <|
      iInf_le_of_le _ <| iInf_le_of_le _ <| iInf_le_of_le w <| iInf_le_of_le ε <|
      iInf_le_of_le hL' <| iInf_le_of_le hε' <| iInf_le _ hψ'
  refine (Ideal.map_mono hle).trans (le_of_eq ?_)
  rw [logTransport_filt_map E e e' he]
  simp

theorem logTransport_dIdeal_eq {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) (r : ℝ) :
    logDIdeal D' e' g g₂ r = (logDIdeal D e g g₂ r).map (E : D →+* D') := by
  refine le_antisymm ?_ (logTransport_dIdeal_le E e e' he g g₂ r)
  have h := Ideal.map_mono (f := (E : D →+* D'))
    (logTransport_dIdeal_le E.symm e' e (logTransport_he_symm E e e' he) g g₂ r)
  rwa [ClassDDTransport.map_map_symm] at h

theorem logTransport_pStar_eq {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) :
    logPStar D' e' g g₂ = (logPStar D e g g₂).map (E : D →+* D') := by
  unfold logPStar
  rw [logTransport_dIdeal_eq E e e' he, logTransport_epStar_eq E e e' he]
  have hspan : Ideal.span {y | ∃ j, 0 < logEpStar D e g g₂ j ∧ y = e' j} =
      (Ideal.span {y | ∃ j, 0 < logEpStar D e g g₂ j ∧ y = e j}).map (E : D →+* D') := by
    rw [Ideal.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨e j, ⟨j, hj, rfl⟩, (he j).symm⟩
    · rintro ⟨z, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, (he j).symm⟩
  rw [hspan, ← Ideal.map_sup, Ideal.map_comap_of_equiv, Ideal.map_comap_of_equiv,
    Ideal.comap_radical]

theorem logTransport_muRanks_sub : logMuRanks D e ⊆ logMuRanks D' e' := by
  rintro r ⟨j, κ, hκ, n, ψ, hdim, hinj, hfin, hcoef, hX, hZ, ⟨t, ht, M, hM⟩, rfl⟩
  have hQ : Ideal.span {e' j} = (Ideal.span {e j}).map (E : D →+* D') := by
    rw [Ideal.map_span, Set.image_singleton, he]
    rfl
  let Q : D ⧸ Ideal.span {e j} ≃+* D' ⧸ Ideal.span {e' j} := Ideal.quotientEquiv _ _ E hQ
  have hQmk : ∀ y : D, Q (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (E y) := fun y => by
    simp [Q]
  have hmax : (maximalIdeal D').map (Ideal.Quotient.mk (Ideal.span {e' j})) =
      ((maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span {e j}))).map (Q : _ →+* _) := by
    rw [Ideal.map_map]
    have hc : (Q : _ →+* _).comp (Ideal.Quotient.mk (Ideal.span {e j})) =
        (Ideal.Quotient.mk (Ideal.span {e' j})).comp (E : D →+* D') := RingHom.ext hQmk
    rw [hc, ← Ideal.map_map, logTransport_map_maximalIdeal]
  have hmem : ∀ (I : Ideal (D ⧸ Ideal.span {e j})) (z : D' ⧸ Ideal.span {e' j}),
      z ∈ I.map (Q : _ →+* _) ↔ Q.symm z ∈ I := fun I z => by
    rw [Ideal.map_comap_of_equiv, Ideal.mem_comap]
  let S := logTransportStrat E e e' he
  have hmaxS : (maximalIdeal D').map (logStratumMk D' e') =
      ((maximalIdeal D).map (logStratumMk D e)).map (S : _ →+* _) := by
    rw [Ideal.map_map]
    have hc : (S : _ →+* _).comp (logStratumMk D e) = (logStratumMk D' e').comp (E : D →+* D') :=
      RingHom.ext (logTransportStrat_mk E e e' he)
    rw [hc, ← Ideal.map_map, logTransport_map_maximalIdeal]
  refine ⟨j, κ, hκ, n, (Q : _ →+* _).comp ψ, ?_, Q.injective.comp hinj, ?_, ?_, ?_, ?_,
    ⟨fun i => E (t i), ?_, M, ?_⟩, ?_⟩
  · rw [← ringKrullDim_eq_of_ringEquiv E]
    exact hdim
  · exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ Q.surjective) hfin
  · intro y'
    obtain ⟨c, hc, huniq⟩ := hcoef (Q.symm y')
    have key : ∀ c', (y' - Q (ψ (MvPowerSeries.C c')) ∈
        (maximalIdeal D').map (Ideal.Quotient.mk (Ideal.span {e' j}))) ↔
        (Q.symm y' - ψ (MvPowerSeries.C c') ∈
          (maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span {e j}))) := fun c' => by
      rw [hmax, hmem, map_sub, RingEquiv.symm_apply_apply]
    exact ⟨c, (key c).2 hc, fun c' hc' => huniq c' ((key c').1 hc')⟩
  · intro i
    rw [hmax]
    exact Ideal.mem_map_of_mem _ (hX i)
  · intro k
    simp only [RingHom.comp_apply]
    rw [hZ k, RingEquiv.coe_toRingHom, hQmk]
    exact congrArg _ (he k).symm
  · intro i
    simp only [RingHom.comp_apply]
    rw [← ht i, RingEquiv.coe_toRingHom, hQmk]
  · have hspanS : Ideal.span (Set.range fun i => logStratumMk D' e' (E (t i))) =
        (Ideal.span (Set.range fun i => logStratumMk D e (t i))).map (S : _ →+* _) := by
      rw [Ideal.map_span, ← Set.range_comp]
      congr 1
    have hM' := congrArg (Ideal.map (S : logStratum D e →+* logStratum D' e')) hM
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow] at hM'
    rw [hmaxS, hspanS]
    exact hM'
  · have : IsDomain (MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ) := NoZeroDivisors.to_isDomain _
    exact (logTransport_genericRank_ringEquiv ψ Q).symm

theorem logTransport_mu_eq : logMu D' e' = logMu D e := by
  unfold logMu
  split_ifs with hs
  · exact ClassDDTransport.mu_eq E
  · congr 1
    exact Set.Subset.antisymm (logTransport_muRanks_sub E.symm e' e (logTransport_he_symm E e e' he))
      (logTransport_muRanks_sub E e e' he)

end RingEquiv

section SameIdeal

variable {D : Type u} [CommRing D] [IsLocalRing D] {s s' : ℕ} (e : Fin s → D) (e' : Fin s' → D)
  (hI : Ideal.span (Set.range e') = Ideal.span (Set.range e))

include hI

def logTransportStratEq : logStratum D e ≃+* logStratum D e' :=
  Ideal.quotEquivOfEq (by rw [hI])

theorem logTransportStratEq_mk (y : D) :
    logTransportStratEq e e' hI (logStratumMk D e y) = logStratumMk D e' y := by
  simp [logTransportStratEq]

theorem logTransport_inv1_of_span {N : ℕ} (g : Gauge N) : logInv1 D e' g = logInv1 D e g := by
  unfold logInv1
  by_cases h : Nontrivial (logStratum D e)
  · have h' : Nontrivial (logStratum D e') := (logTransportStratEq e e' hI).symm.toEquiv.nontrivial
    rw [dif_pos h, dif_pos h']
    exact ClassDDTransport.inv_eq (logTransportStratEq e e' hI) g
  · have h' : ¬ Nontrivial (logStratum D e') := fun h' =>
      h ((logTransportStratEq e e' hI).toEquiv.nontrivial)
    rw [dif_neg h, dif_neg h']

theorem logTransport_lift_of_span (hs : s' = s) {N : ℕ} (g : Gauge N) {m a f : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ} (hL : IsLogGermLift (e := e) g x Y u w) :
    IsLogGermLift (e := e') g x Y u w := by
  obtain ⟨hspan, hdim, hw, hψ, hx⟩ := hL
  refine ⟨?_, ?_, hw, ?_, ?_⟩
  · rw [Ideal.span_union, hI, ← Ideal.span_union]
    exact hspan
  · rw [hs]
    exact hdim
  · rw [logTransport_inv1_of_span e e' hI]
    exact hψ
  · intro i
    have := logTransport_vl_map (logTransportStratEq e e' hI) _ (fun j => ((w j : ℚ) : ℝ)) 1 (hx i)
    simpa only [logTransportStratEq_mk] using this

end SameIdeal

theorem logTransport_genericRank_base {A A' M : Type*} [CommRing A] [IsDomain A] [CommRing A']
    [IsDomain A'] [CommRing M] (θ : A ≃+* A') (ψ : A' →+* M) (hfin : ψ.Finite) :
    (letI := (ψ.comp (θ : A →+* A')).toModule; genericRank A M) =
      (letI := ψ.toModule; genericRank A' M) := by
  let _ : Algebra A A' := (θ : A →+* A').toAlgebra
  let _ : Algebra A' M := ψ.toAlgebra
  let _ : Algebra A M := (ψ.comp (θ : A →+* A')).toAlgebra
  have : IsScalarTower A A' M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite A M := by
    have h := hfin.comp (RingHom.Finite.of_surjective (θ : A →+* A') θ.surjective)
    exact h
  exact (ClassDDTransport.genericRank_eq_of_bijective (R := A) (R' := A') (E := M) (E' := M)
    θ.bijective (AlgEquiv.refl)).symm

section Reindex

variable {D : Type u} [CommRing D] [IsLocalRing D] {s s' : ℕ} (τ : Fin s' ≃ Fin s) (e : Fin s → D)

theorem logTransport_span_comp : Ideal.span (Set.range (e ∘ τ)) = Ideal.span (Set.range e) := by
  rw [EquivLike.range_comp]

omit [IsLocalRing D] in
theorem logTransport_card_eq {t t' : ℕ} (π : Fin t' ≃ Fin t) : t' = t := by
  simpa using Fintype.card_congr π

theorem logTransport_omega_comp {m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s' → ℝ) :
    ε ∈ logOmega (e := e ∘ τ) x Y w ↔ ε ∘ τ.symm ∈ logOmega (e := e) x Y w := by
  have hlev : valuativeLevel (Fin.append Y (e ∘ τ)) (Fin.append (fun j => (w j : ℝ)) ε) 1 =
      valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) (ε ∘ τ.symm)) 1 := by
    refine logTransport_vl_congr _ _ _ _ 1 fun v r _ => ?_
    rw [logTransport_forall_append, logTransport_forall_append]
    refine and_congr Iff.rfl ?_
    constructor
    · intro h l
      simpa using h (τ.symm l)
    · intro h k
      simpa using h (τ k)
  constructor
  · rintro ⟨h0, hx⟩
    exact ⟨fun l => h0 _, fun i => hlev ▸ hx i⟩
  · rintro ⟨h0, hx⟩
    refine ⟨fun k => by simpa using h0 (τ k), fun i => hlev ▸ hx i⟩

theorem logTransport_omegaStar_comp {N : ℕ} (g : Gauge N) (ε : Fin s' → ℝ) :
    ε ∈ logOmegaStar D (e ∘ τ) g ↔ ε ∘ τ.symm ∈ logOmegaStar D e g := by
  have hs := logTransport_card_eq τ
  have hI := logTransport_span_comp τ e
  constructor
  · rintro ⟨m, a, f, x, Y, u, w, hL, hε⟩
    exact ⟨m, a, f, x, Y, u, w, logTransport_lift_of_span (e ∘ τ) e hI.symm hs.symm g hL,
      (logTransport_omega_comp τ e x Y w ε).1 hε⟩
  · rintro ⟨m, a, f, x, Y, u, w, hL, hε⟩
    exact ⟨m, a, f, x, Y, u, w, logTransport_lift_of_span e (e ∘ τ) hI hs g hL,
      (logTransport_omega_comp τ e x Y w ε).2 hε⟩

theorem logTransport_inv2_comp {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) :
    logInv2 D (e ∘ τ) g g₂ = logInv2 D e g g₂ := by
  unfold logInv2
  apply le_antisymm
  · refine le_iInf₂ fun ε hε => ?_
    have h1 : ε ∘ τ ∈ logOmegaStar D (e ∘ τ) g := by
      rw [logTransport_omegaStar_comp]
      simpa [Function.comp_def] using hε
    refine (iInf₂_le _ h1).trans (le_of_eq ?_)
    rw [logTransport_psi_comp g₂ τ ε]
  · refine le_iInf₂ fun ε hε => ?_
    refine (iInf₂_le _ ((logTransport_omegaStar_comp τ e g ε).1 hε)).trans (le_of_eq ?_)
    rw [logTransport_psi_comp g₂ τ.symm ε]

theorem logTransport_val_comp {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) :
    logVal D (e ∘ τ) g g₂ = logVal D e g g₂ := by
  unfold logVal
  rw [logTransport_inv1_of_span e (e ∘ τ) (logTransport_span_comp τ e),
    logTransport_inv2_comp τ e]

theorem logTransport_filt_comp {m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s' → ℝ) (r : ℝ) :
    logFiltration (e := e ∘ τ) x Y w ε r = logFiltration (e := e) x Y w (ε ∘ τ.symm) r := by
  unfold logFiltration
  congr 1
  ext y
  constructor
  · rintro ⟨α, β, γ, hw, rfl⟩
    refine ⟨α, β, γ ∘ τ.symm, ?_, ?_⟩
    · refine hw.trans (le_of_eq ?_)
      rw [← Equiv.sum_comp τ.symm (fun k => (γ k : ℝ) * ε k)]
      rfl
    · congr 1
      rw [← Equiv.prod_comp τ.symm (fun k => (e ∘ τ) k ^ γ k)]
      simp
  · rintro ⟨α, β, γ, hw, rfl⟩
    refine ⟨α, β, γ ∘ τ, ?_, ?_⟩
    · refine hw.trans (le_of_eq ?_)
      rw [← Equiv.sum_comp τ (fun l => (γ l : ℝ) * (ε ∘ τ.symm) l)]
      simp
    · congr 1
      rw [← Equiv.prod_comp τ (fun l => e l ^ γ l)]
      rfl

theorem logTransport_dIdeal_comp {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) (r : ℝ) :
    logDIdeal D (e ∘ τ) g g₂ r = logDIdeal D e g g₂ r := by
  have hs := logTransport_card_eq τ
  have hI := logTransport_span_comp τ e
  apply le_antisymm
  · conv_rhs => unfold logDIdeal
    simp only [le_iInf_iff]
    intro m a f x Y u w ε hL hε hψ
    have hL' := logTransport_lift_of_span e (e ∘ τ) hI hs g hL
    have hε' : ε ∘ τ ∈ logOmega (e := e ∘ τ) x Y w := by
      rw [logTransport_omega_comp]
      simpa [Function.comp_def] using hε
    have hψ' : ENNReal.ofReal (g₂.psi (ε ∘ τ)) = logInv2 D (e ∘ τ) g g₂ := by
      rw [logTransport_psi_comp g₂ τ ε, hψ, logTransport_inv2_comp τ e]
    have hle : logDIdeal D (e ∘ τ) g g₂ r ≤ logFiltration (e := e ∘ τ) x Y w (ε ∘ τ) r := by
      unfold logDIdeal
      exact iInf_le_of_le m <| iInf_le_of_le a <| iInf_le_of_le f <| iInf_le_of_le _ <|
        iInf_le_of_le _ <| iInf_le_of_le _ <| iInf_le_of_le w <| iInf_le_of_le _ <|
        iInf_le_of_le hL' <| iInf_le_of_le hε' <| iInf_le _ hψ'
    refine hle.trans (le_of_eq ?_)
    rw [logTransport_filt_comp]
    congr 1
    funext l
    simp
  · conv_rhs => unfold logDIdeal
    simp only [le_iInf_iff]
    intro m a f x Y u w ε hL hε hψ
    have hL' := logTransport_lift_of_span (e ∘ τ) e hI.symm hs.symm g hL
    have hε' : ε ∘ τ.symm ∈ logOmega (e := e) x Y w := (logTransport_omega_comp τ e x Y w ε).1 hε
    have hψ' : ENNReal.ofReal (g₂.psi (ε ∘ τ.symm)) = logInv2 D e g g₂ := by
      rw [logTransport_psi_comp g₂ τ.symm ε, hψ, logTransport_inv2_comp τ e]
    have hle : logDIdeal D e g g₂ r ≤ logFiltration (e := e) x Y w (ε ∘ τ.symm) r := by
      unfold logDIdeal
      exact iInf_le_of_le m <| iInf_le_of_le a <| iInf_le_of_le f <| iInf_le_of_le _ <|
        iInf_le_of_le _ <| iInf_le_of_le _ <| iInf_le_of_le w <| iInf_le_of_le _ <|
        iInf_le_of_le hL' <| iInf_le_of_le hε' <| iInf_le _ hψ'
    refine hle.trans (le_of_eq ?_)
    rw [logTransport_filt_comp]

theorem logTransport_epStar_comp {p₀ N₀ : ℕ} [NeZero N₀] (g : Gauge N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hD : IsLogGerm D e p₀ N₀) :
    logEpStar D (e ∘ τ) g g = logEpStar D e g g ∘ τ := by
  obtain ⟨hmem, hval, huniq⟩ := logEpStar_spec g hg hD
  have hex : ∃ ε : Fin s' → ℚ, (fun j => (ε j : ℝ)) ∈ logOmegaStar D (e ∘ τ) g ∧
      ENNReal.ofReal (g.psi fun j => (ε j : ℝ)) = logInv2 D (e ∘ τ) g g := by
    refine ⟨logEpStar D e g g ∘ τ, ?_, ?_⟩
    · rw [logTransport_omegaStar_comp]
      simpa [Function.comp_def] using hmem
    · rw [logTransport_inv2_comp, ← hval]
      congr 1
      exact logTransport_psi_comp g τ (fun l => (logEpStar D e g g l : ℝ))
  rw [logEpStar, dif_pos hex]
  obtain ⟨hc1, hc2⟩ := hex.choose_spec
  have h1 : (fun j => (hex.choose j : ℝ)) ∘ τ.symm ∈ logOmegaStar D e g :=
    (logTransport_omegaStar_comp τ e g _).1 hc1
  have h2 : ENNReal.ofReal (g.psi ((fun j => (hex.choose j : ℝ)) ∘ τ.symm)) = logInv2 D e g g := by
    rw [logTransport_psi_comp g τ.symm, hc2, logTransport_inv2_comp]
  have h3 := huniq _ h1 h2
  funext k
  have h4 := congrFun h3 (τ k)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h4
  exact_mod_cast h4

theorem logTransport_pStar_comp {p₀ N₀ : ℕ} [NeZero N₀] (g : Gauge N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hD : IsLogGerm D e p₀ N₀) :
    logPStar D (e ∘ τ) g g = logPStar D e g g := by
  unfold logPStar
  rw [logTransport_dIdeal_comp, logTransport_epStar_comp τ e g hg hD]
  congr 3
  ext y
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨τ k, hk, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨τ.symm l, by simpa using hl, by simp⟩

theorem logTransport_muRanks_comp_sub : logMuRanks D (e ∘ τ) ⊆ logMuRanks D e := by
  rintro r ⟨j', κ, hκ, n, ψ', hdim, hinj, hfin, hcoef, hX, hZ, ⟨t, ht, M, hM⟩, rfl⟩
  have hs := logTransport_card_eq τ
  let ρ : {k' : Fin s' // k' ≠ j'} ≃ {k : Fin s // k ≠ τ j'} :=
    τ.subtypeEquiv fun _ => τ.injective.ne_iff.symm
  let θ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ τ j'}) κ ≃+*
      MvPowerSeries (Fin n ⊕ {k' : Fin s' // k' ≠ j'}) κ :=
    (MvPowerSeries.renameEquiv κ (Equiv.sumCongr (Equiv.refl _) ρ.symm)).toRingEquiv
  have hθC : ∀ c : κ, θ (MvPowerSeries.C c) = MvPowerSeries.C c := fun c => by
    simp [θ, MvPowerSeries.rename_C]
  have hθX1 : ∀ i : Fin n, θ (MvPowerSeries.X (Sum.inl i)) = MvPowerSeries.X (Sum.inl i) :=
    fun i => by simp [θ, MvPowerSeries.rename_X]
  have hθX2 : ∀ k : {k : Fin s // k ≠ τ j'},
      θ (MvPowerSeries.X (Sum.inr k)) = MvPowerSeries.X (Sum.inr (ρ.symm k)) :=
    fun k => by simp [θ, MvPowerSeries.rename_X]
  let S := logTransportStratEq (e ∘ τ) e (logTransport_span_comp τ e).symm
  have hmaxS : (maximalIdeal D).map (logStratumMk D e) =
      ((maximalIdeal D).map (logStratumMk D (e ∘ τ))).map (S : _ →+* _) := by
    rw [Ideal.map_map]
    congr 1
  have hspanS : Ideal.span (Set.range fun i => logStratumMk D e (t i)) =
      (Ideal.span (Set.range fun i => logStratumMk D (e ∘ τ) (t i))).map (S : _ →+* _) := by
    rw [Ideal.map_span, ← Set.range_comp]
    congr 1
  have e1 : ∀ c : κ, (ψ'.comp (θ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ τ j'}) κ →+*
      MvPowerSeries (Fin n ⊕ {k' : Fin s' // k' ≠ j'}) κ)) (MvPowerSeries.C c) =
      ψ' (MvPowerSeries.C c) :=
    fun c => by rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, hθC]
  refine ⟨τ j', κ, hκ, n, ψ'.comp (θ : _ →+* _), ?_, hinj.comp θ.injective, ?_, ?_, ?_, ?_,
    ⟨t, ?_, M, ?_⟩, ?_⟩
  · rw [← hs]
    exact hdim
  · exact hfin.comp (RingHom.Finite.of_surjective _ θ.surjective)
  · intro y
    obtain ⟨c, hc, hu⟩ := hcoef y
    refine ⟨c, ?_, fun c' hc' => hu c' ?_⟩
    · beta_reduce
      rw [e1]
      exact hc
    · beta_reduce at hc' ⊢
      rw [e1] at hc'
      exact hc'
  · intro i
    show ψ' (θ (MvPowerSeries.X (Sum.inl i))) ∈ _
    rw [hθX1]
    exact hX i
  · intro k
    show ψ' (θ (MvPowerSeries.X (Sum.inr k))) = _
    rw [hθX2, hZ]
    simp [ρ]
  · intro i
    show _ = ψ' (θ (MvPowerSeries.X (Sum.inl i)))
    rw [hθX1]
    exact ht i
  · have hM' := congrArg (Ideal.map (S : logStratum D (e ∘ τ) →+* logStratum D e)) hM
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow] at hM'
    rw [hmaxS, hspanS]
    exact hM'
  · have : IsDomain (MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ τ j'}) κ) :=
      NoZeroDivisors.to_isDomain _
    have : IsDomain (MvPowerSeries (Fin n ⊕ {k' : Fin s' // k' ≠ j'}) κ) :=
      NoZeroDivisors.to_isDomain _
    exact (logTransport_genericRank_base θ ψ' hfin).symm

theorem logTransport_mu_comp : logMu D (e ∘ τ) = logMu D e := by
  have hs := logTransport_card_eq τ
  unfold logMu
  by_cases h0 : s = 0
  · have h0' : s' = 0 := hs ▸ h0
    rw [if_pos h0, if_pos h0']
  · have h0' : s' ≠ 0 := fun h => h0 (hs ▸ h)
    rw [if_neg h0, if_neg h0']
    congr 1
    refine Set.Subset.antisymm (logTransport_muRanks_comp_sub τ e) ?_
    have h := logTransport_muRanks_comp_sub τ.symm (e ∘ τ)
    have he : (e ∘ τ) ∘ τ.symm = e := by
      funext l
      simp
    rwa [he] at h

end Reindex

section Units

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} (c : Fin s → Dˣ) (e : Fin s → D)

omit [IsLocalRing D] in
theorem logTransport_inv_mul_cancel :
    (fun j => (((c j)⁻¹ : Dˣ) : D) * ((c j : D) * e j)) = e := by
  funext j
  simp

omit [IsLocalRing D] in
theorem logTransport_span_units :
    Ideal.span (Set.range fun j => (c j : D) * e j) = Ideal.span (Set.range e) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have h : e j = (((c j)⁻¹ : Dˣ) : D) * ((c j : D) * e j) := by simp
    rw [h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

omit [IsLocalRing D] in
theorem logTransport_val_unit (v : RealValuation D) (h0 : ∀ y : D, 0 ≤ v y) (a : Dˣ) :
    v (a : D) = 0 := by
  have h1 : v (a : D) + v ((a⁻¹ : Dˣ) : D) = 0 := by
    rw [← v.map_mul, Units.mul_inv, v.map_one]
  exact (add_eq_zero_iff_of_nonneg (h0 _) (h0 _)).1 h1 |>.1

theorem logTransport_omega_units {m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ) :
    logOmega (e := fun j => (c j : D) * e j) x Y w = logOmega (e := e) x Y w := by
  have hlev : ∀ ε : Fin s → ℝ,
      valuativeLevel (Fin.append Y fun j => (c j : D) * e j) (Fin.append (fun j => (w j : ℝ)) ε) 1 =
      valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) 1 := fun ε => by
    refine logTransport_vl_congr _ _ _ _ 1 fun v r h0 => ?_
    rw [logTransport_forall_append, logTransport_forall_append]
    refine and_congr Iff.rfl (forall_congr' fun j => ?_)
    rw [v.map_mul, logTransport_val_unit v h0, zero_add]
  ext ε
  simp only [logOmega, Set.mem_ofPred_eq, hlev]

theorem logTransport_omegaStar_units {N : ℕ} (g : Gauge N) :
    logOmegaStar D (fun j => (c j : D) * e j) g = logOmegaStar D e g := by
  have hI := logTransport_span_units c e
  ext ε
  constructor
  · rintro ⟨m, a, f, x, Y, u, w, hL, hε⟩
    refine ⟨m, a, f, x, Y, u, w, logTransport_lift_of_span _ e hI.symm rfl g hL, ?_⟩
    rwa [logTransport_omega_units] at hε
  · rintro ⟨m, a, f, x, Y, u, w, hL, hε⟩
    refine ⟨m, a, f, x, Y, u, w, logTransport_lift_of_span e _ hI rfl g hL, ?_⟩
    rwa [logTransport_omega_units]

theorem logTransport_inv2_units {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) :
    logInv2 D (fun j => (c j : D) * e j) g g₂ = logInv2 D e g g₂ := by
  unfold logInv2
  rw [logTransport_omegaStar_units]

theorem logTransport_val_units {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) :
    logVal D (fun j => (c j : D) * e j) g g₂ = logVal D e g g₂ := by
  unfold logVal
  rw [logTransport_inv1_of_span e _ (logTransport_span_units c e), logTransport_inv2_units]

theorem logTransport_epStar_units {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) :
    logEpStar D (fun j => (c j : D) * e j) g g₂ = logEpStar D e g g₂ := by
  unfold logEpStar
  rw [logTransport_omegaStar_units, logTransport_inv2_units]

omit [IsLocalRing D] in
theorem logTransport_filt_units_le {m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) (r : ℝ) :
    logFiltration (e := fun j => (c j : D) * e j) x Y w ε r ≤ logFiltration (e := e) x Y w ε r := by
  unfold logFiltration
  rw [Ideal.span_le]
  rintro _ ⟨α, β, γ, hw, rfl⟩
  have h : (∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, ((c j : D) * e j) ^ γ j =
      (∏ j, (c j : D) ^ γ j) * ((∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j) := by
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  rw [h]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨α, β, γ, hw, rfl⟩)

omit [IsLocalRing D] in
theorem logTransport_filt_units {m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) (r : ℝ) :
    logFiltration (e := fun j => (c j : D) * e j) x Y w ε r = logFiltration (e := e) x Y w ε r := by
  refine le_antisymm (logTransport_filt_units_le c e x Y w ε r) ?_
  have h := logTransport_filt_units_le (fun j => (c j)⁻¹) (fun j => (c j : D) * e j) x Y w ε r
  rwa [logTransport_inv_mul_cancel] at h

theorem logTransport_dIdeal_units {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) (r : ℝ) :
    logDIdeal D (fun j => (c j : D) * e j) g g₂ r = logDIdeal D e g g₂ r := by
  have hI := logTransport_span_units c e
  apply le_antisymm
  · conv_rhs => unfold logDIdeal
    simp only [le_iInf_iff]
    intro m a f x Y u w ε hL hε hψ
    have hL' := logTransport_lift_of_span e _ hI rfl g hL
    have hε' : ε ∈ logOmega (e := fun j => (c j : D) * e j) x Y w := by
      rwa [logTransport_omega_units]
    have hψ' : ENNReal.ofReal (g₂.psi ε) = logInv2 D (fun j => (c j : D) * e j) g g₂ := by
      rw [hψ, logTransport_inv2_units]
    have hle : logDIdeal D (fun j => (c j : D) * e j) g g₂ r ≤
        logFiltration (e := fun j => (c j : D) * e j) x Y w ε r := by
      unfold logDIdeal
      exact iInf_le_of_le m <| iInf_le_of_le a <| iInf_le_of_le f <| iInf_le_of_le _ <|
        iInf_le_of_le _ <| iInf_le_of_le _ <| iInf_le_of_le w <| iInf_le_of_le _ <|
        iInf_le_of_le hL' <| iInf_le_of_le hε' <| iInf_le _ hψ'
    exact hle.trans (le_of_eq (logTransport_filt_units c e x Y w ε r))
  · conv_rhs => unfold logDIdeal
    simp only [le_iInf_iff]
    intro m a f x Y u w ε hL hε hψ
    have hL' := logTransport_lift_of_span _ e hI.symm rfl g hL
    have hε' : ε ∈ logOmega (e := e) x Y w := by
      rwa [logTransport_omega_units] at hε
    have hψ' : ENNReal.ofReal (g₂.psi ε) = logInv2 D e g g₂ := by
      rw [hψ, logTransport_inv2_units]
    have hle : logDIdeal D e g g₂ r ≤ logFiltration (e := e) x Y w ε r := by
      unfold logDIdeal
      exact iInf_le_of_le m <| iInf_le_of_le a <| iInf_le_of_le f <| iInf_le_of_le _ <|
        iInf_le_of_le _ <| iInf_le_of_le _ <| iInf_le_of_le w <| iInf_le_of_le _ <|
        iInf_le_of_le hL' <| iInf_le_of_le hε' <| iInf_le _ hψ'
    exact hle.trans (le_of_eq (logTransport_filt_units c e x Y w ε r).symm)

omit [IsLocalRing D] in
theorem logTransport_span_sel_units (ε : Fin s → ℚ) :
    Ideal.span {y | ∃ j, 0 < ε j ∧ y = (c j : D) * e j} = Ideal.span {y | ∃ j, 0 < ε j ∧ y = e j} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have h : e j = (((c j)⁻¹ : Dˣ) : D) * ((c j : D) * e j) := by simp
    rw [h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)

theorem logTransport_pStar_units {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) :
    logPStar D (fun j => (c j : D) * e j) g g₂ = logPStar D e g g₂ := by
  unfold logPStar
  rw [logTransport_dIdeal_units, logTransport_epStar_units, logTransport_span_sel_units]

end Units

section GermEquiv

variable {D D' : Type u} [CommRing D] [IsLocalRing D] [CommRing D'] [IsLocalRing D']
  (E : D ≃+* D') {s : ℕ} (e : Fin s → D) (e' : Fin s → D') (he : ∀ k, e' k = E (e k))

omit [IsLocalRing D] [IsLocalRing D'] in
theorem logTransport_ringChar_eq {R S : Type*} [CommRing R] [CommRing S] (F : R ≃+* S) :
    ringChar S = ringChar R := by
  rw [ringChar.eq_iff]
  refine ⟨fun n => ?_⟩
  rw [← map_natCast F n, map_eq_zero_iff F F.injective]
  exact ringChar.spec R n

include he

theorem logTransport_isLogGerm_map {p₀ N₀ : ℕ} (hD : IsLogGerm D e p₀ N₀) :
    IsLogGerm D' e' p₀ N₀ := by
  obtain ⟨hN, hC, hR, hI, hEq, hP, hLe, hV, hM, hDim⟩ := hD
  let F := ResidueField.mapEquiv E
  have hch : ringChar (ResidueField D') = ringChar (ResidueField D) := logTransport_ringChar_eq F
  have hspanj : ∀ j, Ideal.span {e' j} = (Ideal.span {e j}).map (E : D →+* D') := fun j => by
    rw [Ideal.map_span, Set.image_singleton, he]
    rfl
  refine ⟨isNoetherianRing_of_ringEquiv D E, ?_, ?_, ?_, ?_, hch ▸ hP, hch ▸ hLe, ?_, ?_, ?_⟩
  · rw [← logTransport_map_maximalIdeal E]
    exact (IsAdicComplete.congr_ringEquiv _ E).2 hC
  · exact isReduced_of_injective E.symm E.symm.injective
  · exact Infinite.of_injective F F.injective
  · obtain ⟨n, hn, hdim, hmin⟩ := hEq
    refine ⟨n, hn, (ringKrullDim_eq_of_ringEquiv E).symm.trans hdim, fun P' hP' => ?_⟩
    have hPmin : P'.comap (E : D →+* D') ∈ minimalPrimes D := by
      have := Ideal.minimalPrimes_comap_of_surjective (f := (E : D →+* D')) E.surjective hP'
      have hb : Ideal.comap (E : D →+* D') (⊥ : Ideal D') = ⊥ :=
        Ideal.comap_bot_of_injective _ E.injective
      rw [hb] at this
      exact this
    rw [← hmin _ hPmin]
    exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ E
      (Ideal.map_comap_of_surjective _ E.surjective P').symm)).symm
  · rw [hch]
    rcases hV with h | ⟨hs, h⟩
    · left
      rw [← map_natCast E, h, map_zero]
    · right
      refine ⟨hs, fun j => ?_⟩
      rw [hspanj j, ← map_natCast E]
      exact Ideal.mem_map_of_mem _ (h j)
  · intro j
    rw [he j, ← logTransport_map_maximalIdeal E]
    exact Ideal.mem_map_of_mem _ (hM j)
  · rw [← ringKrullDim_eq_of_ringEquiv E, ← hDim]
    congr 1
    exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ E
      (logTransport_span_range_map E e e' he))).symm

end GermEquiv

theorem logTransport_ringEquiv {D D' : Type u} [CommRing D] [IsLocalRing D] [CommRing D']
    [IsLocalRing D'] (φ : D ≃+* D') {s : ℕ} (e : Fin s → D) {p₀ N₀ : ℕ}
    (hD : IsLogGerm D e p₀ N₀) {Ng : ℕ} (g : Gauge Ng) :
    IsLogGerm D' (fun j => φ (e j)) p₀ N₀ ∧ logMu D' (fun j => φ (e j)) = logMu D e ∧
      logVal D' (fun j => φ (e j)) g g = logVal D e g g ∧
      logEpStar D' (fun j => φ (e j)) g g = logEpStar D e g g ∧
      logPStar D' (fun j => φ (e j)) g g = (logPStar D e g g).map φ :=
  ⟨logTransport_isLogGerm_map φ e _ (fun _ => rfl) hD, logTransport_mu_eq φ e _ (fun _ => rfl),
    logTransport_val_eq φ e _ (fun _ => rfl) g g, logTransport_epStar_eq φ e _ (fun _ => rfl) g g,
    logTransport_pStar_eq φ e _ (fun _ => rfl) g g⟩

end LargeCharacteristic.Mixed

end
