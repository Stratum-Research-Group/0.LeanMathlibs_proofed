import LargeCharacteristic.Mixed.LogGerm.Defs
import LargeCharacteristic.Mixed.RankFormula
import LargeCharacteristic.LocalInvariant.EqualRanks

noncomputable section

universe u

open scoped Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

def logSymbol {R : Type u} [CommRing R]
    (ρ : (M : Type u) → [AddCommGroup M] → [Module R M] → ℤ) :
    List R → (M : Type u) → [AddCommGroup M] → [Module R M] → ℤ
  | [], M, _, _ => ρ M
  | r :: l, M, _, _ =>
      logSymbol ρ l (M ⧸ (Ideal.span {r}) • (⊤ : Submodule R M)) -
        logSymbol ρ l (Submodule.torsionBy R M r)

def logRankVia {κ : Type u} [Field κ] {n : ℕ} {D' : Type u} [CommRing D']
    (φ : MvPowerSeries (Fin n) κ →+* D') (M : Type u) [AddCommGroup M] [Module D' M] : ℤ :=
  (letI : Module (MvPowerSeries (Fin n) κ) M := Module.compHom M φ;
    genericRank (MvPowerSeries (Fin n) κ) M : ℤ)

private theorem logRankSym_rank_congr {R R' : Type u} [CommRing R] [IsDomain R] [CommRing R']
    [IsDomain R'] (σ : R ≃+* R') {N N' : Type u} [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R' N'] (j : N ≃+ N') (hj : ∀ (r : R) (x : N), j (r • x) = σ r • j x) :
    genericRank R N = genericRank R' N' := by
  rw [finiteAlgebraRank_genericRank_eq_finrank, finiteAlgebraRank_genericRank_eq_finrank]
  unfold Module.finrank
  rw [rank_eq_of_equiv_equiv σ j σ.bijective hj]

private theorem logRankSym_finite_descend {V W D' N : Type u} [CommRing V] [CommRing W] [CommRing D']
    [AddCommGroup N] [Module D' N] (ψ : V →+* D') (ι : W →+* V) (π : V →+* W)
    (h : ∀ (v : V) (x : N), ψ v • x = ψ (ι (π v)) • x)
    (hN : (letI := Module.compHom N ψ; Module.Finite V N)) :
    (letI := Module.compHom N (ψ.comp ι); Module.Finite W N) := by
  let iV : Module V N := Module.compHom N ψ
  let iW : Module W N := Module.compHom N (ψ.comp ι)
  obtain ⟨S, hS⟩ := Module.finite_def.mp hN
  refine Module.finite_def.mpr ⟨S, ?_⟩
  rw [eq_top_iff]
  rintro x -
  have hx : x ∈ Submodule.span V (S : Set N) := hS ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul v y _ hy =>
    have hvy : v • y = π v • y := h v y
    rw [hvy]
    exact Submodule.smul_mem _ _ hy

private def logRankSymInc (R : Type u) [CommRing R] (k : ℕ) :
    MvPowerSeries (Fin k) R →+* MvPowerSeries (Fin (k + 1)) R :=
  (MvPowerSeries.finSuccEquiv R k).symm.toRingHom.comp PowerSeries.C

private def logRankSymRes (R : Type u) [CommRing R] (k : ℕ) :
    MvPowerSeries (Fin (k + 1)) R →+* MvPowerSeries (Fin k) R :=
  PowerSeries.constantCoeff.comp (MvPowerSeries.finSuccEquiv R k).toRingHom

section Step

variable (R : Type u) [CommRing R] (k : ℕ)

private theorem logRankSym_res_inc (w : MvPowerSeries (Fin k) R) :
    logRankSymRes R k (logRankSymInc R k w) = w := by
  simp [logRankSymRes, logRankSymInc]

private theorem logRankSym_inc_C :
    (logRankSymInc R k).comp MvPowerSeries.C = MvPowerSeries.C :=
  MvPowerSeries.finSuccEquiv_comp_C

private theorem logRankSym_inc_X (i : Fin k) :
    logRankSymInc R k (MvPowerSeries.X i) = MvPowerSeries.X i.succ := by
  simp only [logRankSymInc, RingHom.comp_apply]
  rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  change (MvPowerSeries.finSuccEquiv R k).symm _ = _
  rw [AlgEquiv.symm_apply_eq, MvPowerSeries.finSuccEquiv_X_succ]

private theorem logRankSym_symm_X :
    (MvPowerSeries.finSuccEquiv R k).symm PowerSeries.X = MvPowerSeries.X 0 := by
  rw [AlgEquiv.symm_apply_eq, MvPowerSeries.finSuccEquiv_X_zero]

private theorem logRankSym_sub_mem (v : MvPowerSeries (Fin (k + 1)) R) :
    ∃ g, v - logRankSymInc R k (logRankSymRes R k v) = MvPowerSeries.X 0 * g := by
  set f := MvPowerSeries.finSuccEquiv R k v with hf
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr
    (show PowerSeries.constantCoeff (f - PowerSeries.C (PowerSeries.constantCoeff f)) = 0 by simp)
  refine ⟨(MvPowerSeries.finSuccEquiv R k).symm g, ?_⟩
  have h1 : v - logRankSymInc R k (logRankSymRes R k v) =
      (MvPowerSeries.finSuccEquiv R k).symm (f - PowerSeries.C (PowerSeries.constantCoeff f)) := by
    rw [map_sub, hf, AlgEquiv.symm_apply_apply]
    rfl
  rw [h1, hg, map_mul, logRankSym_symm_X]

private theorem logRankSym_ker :
    RingHom.ker (logRankSymRes R k) = Ideal.span {MvPowerSeries.X 0} := by
  ext v
  constructor
  · intro hv
    obtain ⟨g, hg⟩ := logRankSym_sub_mem R k v
    rw [RingHom.mem_ker.mp hv, map_zero, sub_zero] at hg
    rw [hg]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · intro hv
    rw [RingHom.mem_ker]
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    simp [logRankSymRes, MvPowerSeries.finSuccEquiv_X_zero]

private theorem logRankSym_res_surjective : Function.Surjective (logRankSymRes R k) :=
  fun w => ⟨logRankSymInc R k w, logRankSym_res_inc R k w⟩

private def logRankSymQuot :
    MvPowerSeries (Fin (k + 1)) R ⧸ Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin (k + 1)) R)} ≃+*
    MvPowerSeries (Fin k) R :=
  (Ideal.quotEquivOfEq (logRankSym_ker R k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (logRankSym_res_surjective R k))

private theorem logRankSymQuot_mk (v : MvPowerSeries (Fin (k + 1)) R) :
    logRankSymQuot R k (Ideal.Quotient.mk _ v) = logRankSymRes R k v := rfl

private theorem logRankSym_X_ne_zero [Nontrivial R] :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin (k + 1)) R) ≠ 0 := by
  intro h
  apply PowerSeries.X_ne_zero (R := MvPowerSeries (Fin k) R)
  rw [← MvPowerSeries.finSuccEquiv_X_zero, h, map_zero]

private theorem logRankSym_isPrime [IsDomain R] :
    (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin (k + 1)) R)}).IsPrime := by
  have : IsDomain (MvPowerSeries (Fin k) R) := NoZeroDivisors.to_isDomain _
  rw [← logRankSym_ker]
  exact RingHom.ker_isPrime _

private theorem logRankSym_killed {D' N : Type u} [CommRing D'] [AddCommGroup N] [Module D' N]
    (ψ : MvPowerSeries (Fin (k + 1)) R →+* D')
    (hN : ∀ y : N, ψ (MvPowerSeries.X 0) • y = 0) (v : MvPowerSeries (Fin (k + 1)) R) (y : N) :
    ψ v • y = ψ (logRankSymInc R k (logRankSymRes R k v)) • y := by
  obtain ⟨g, hg⟩ := logRankSym_sub_mem R k v
  have h1 : v = logRankSymInc R k (logRankSymRes R k v) + MvPowerSeries.X 0 * g := by
    rw [← hg]; ring
  conv_lhs => rw [h1]
  rw [map_add, add_smul, map_mul, mul_comm, mul_smul, hN, smul_zero, add_zero]

end Step

private theorem logRankSym_main {κ : Type u} [Field κ] {n : ℕ} {D' : Type u} [CommRing D'] (k : ℕ) :
    ∀ (ψ : MvPowerSeries (Fin k) (MvPowerSeries (Fin n) κ) →+* D') (e : Fin k → D')
    (_he : ∀ i, ψ (MvPowerSeries.X i) = e i) (M : Type u) [AddCommGroup M] [Module D' M]
    (_hM : (letI := Module.compHom M ψ;
      Module.Finite (MvPowerSeries (Fin k) (MvPowerSeries (Fin n) κ)) M)),
    (letI := Module.compHom M ψ;
      (genericRank (MvPowerSeries (Fin k) (MvPowerSeries (Fin n) κ)) M : ℤ)) =
      logSymbol (fun N _ _ => logRankVia (ψ.comp MvPowerSeries.C) N) (List.ofFn e) M := by
  induction k with
  | zero =>
    intro ψ e _ M _ _ _
    have : IsDomain (MvPowerSeries (Fin n) κ) := NoZeroDivisors.to_isDomain _
    have : IsDomain (MvPowerSeries (Fin 0) (MvPowerSeries (Fin n) κ)) := NoZeroDivisors.to_isDomain _
    rw [List.ofFn_zero]
    simp only [logSymbol, logRankVia]
    congr 1
    let : Module (MvPowerSeries (Fin 0) (MvPowerSeries (Fin n) κ)) M := Module.compHom M ψ
    let : Module (MvPowerSeries (Fin n) κ) M := Module.compHom M (ψ.comp MvPowerSeries.C)
    refine logRankSym_rank_congr
      (MvPowerSeries.isEmptyEquiv (Fin 0) (MvPowerSeries (Fin n) κ)).toRingEquiv (AddEquiv.refl M) ?_
    intro v x
    change ψ v • x = ψ (MvPowerSeries.C (MvPowerSeries.constantCoeff v)) • x
    congr 2
    ext μ
    have hμ : μ = 0 := by ext i; exact i.elim0
    subst hμ
    simp
  | succ k ih =>
    intro ψ e he M _ _ hM
    have hdomV : IsDomain (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)) := NoZeroDivisors.to_isDomain _
    have hdomW : IsDomain (MvPowerSeries (Fin k) (MvPowerSeries (Fin n) κ)) := NoZeroDivisors.to_isDomain _
    have hdomA : IsDomain (MvPowerSeries (Fin n) κ) := NoZeroDivisors.to_isDomain _
    have := logRankSym_isPrime (MvPowerSeries (Fin n) κ) k
    have hx0 := logRankSym_X_ne_zero (MvPowerSeries (Fin n) κ) k
    let iV : Module (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)) M := Module.compHom M ψ
    have : Module.Finite (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)) M := hM
    have hRF := rankFormula_genericRank hx0 M
    have hQkill : ∀ y : (M ⧸ (Ideal.span {e 0} • (⊤ : Submodule D' M))), ψ (MvPowerSeries.X 0) • y = 0 := by
      intro y
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [he, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
    have hTkill : ∀ y : (Submodule.torsionBy D' M (e 0)), ψ (MvPowerSeries.X 0) • y = 0 := by
      intro y
      rw [he]
      exact Subtype.ext ((Submodule.mem_torsionBy_iff _ _).mp y.2)
    have hNV : (letI := Module.compHom (M ⧸ (Ideal.span {e 0} • (⊤ : Submodule D' M))) ψ; Module.Finite (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)) (M ⧸ (Ideal.span {e 0} • (⊤ : Submodule D' M)))) := by
      let : Module (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)) (M ⧸ (Ideal.span {e 0} • (⊤ : Submodule D' M))) := Module.compHom _ ψ
      let f : M →ₗ[MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)] (M ⧸ (Ideal.span {e 0} • (⊤ : Submodule D' M))) :=
        { toFun := Submodule.Quotient.mk
          map_add' := fun a b => (Submodule.mkQ _).map_add a b
          map_smul' := fun v m => (Submodule.mkQ _).map_smul (ψ v) m }
      exact Module.Finite.of_surjective f (Submodule.Quotient.mk_surjective _)
    have hTV : (letI := Module.compHom (Submodule.torsionBy D' M (e 0)) ψ; Module.Finite (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)) (Submodule.torsionBy D' M (e 0))) := by
      let : Module (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)) (Submodule.torsionBy D' M (e 0)) := Module.compHom _ ψ
      let g : (Submodule.torsionBy D' M (e 0)) →ₗ[MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)] M :=
        { toFun := fun y => y.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have : IsNoetherian (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)) M := isNoetherian_of_isNoetherianRing_of_finite _ M
      exact Module.Finite.of_injective g Subtype.val_injective
    have hNW := logRankSym_finite_descend (N := (M ⧸ (Ideal.span {e 0} • (⊤ : Submodule D' M)))) ψ (logRankSymInc (MvPowerSeries (Fin n) κ) k) (logRankSymRes (MvPowerSeries (Fin n) κ) k)
      (logRankSym_killed (MvPowerSeries (Fin n) κ) k ψ hQkill) hNV
    have hTW := logRankSym_finite_descend (N := (Submodule.torsionBy D' M (e 0))) ψ (logRankSymInc (MvPowerSeries (Fin n) κ) k) (logRankSymRes (MvPowerSeries (Fin n) κ) k)
      (logRankSym_killed (MvPowerSeries (Fin n) κ) k ψ hTkill) hTV
    have he' : ∀ i, (ψ.comp (logRankSymInc (MvPowerSeries (Fin n) κ) k)) (MvPowerSeries.X i) = e i.succ := fun i => by
      rw [RingHom.comp_apply, logRankSym_inc_X, he]
    have hC : (ψ.comp (logRankSymInc (MvPowerSeries (Fin n) κ) k)).comp MvPowerSeries.C = ψ.comp MvPowerSeries.C := by
      rw [RingHom.comp_assoc, logRankSym_inc_C]
    have ihN := ih (ψ.comp (logRankSymInc (MvPowerSeries (Fin n) κ) k)) (fun i => e i.succ) he' (M ⧸ (Ideal.span {e 0} • (⊤ : Submodule D' M))) hNW
    have ihT := ih (ψ.comp (logRankSymInc (MvPowerSeries (Fin n) κ) k)) (fun i => e i.succ) he' (Submodule.torsionBy D' M (e 0)) hTW
    rw [hC] at ihN ihT
    have hN : genericRank (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ) ⧸ Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ))})
        (M ⧸ (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ))}) • (⊤ : Submodule (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)) M)) =
        (letI := Module.compHom (M ⧸ (Ideal.span {e 0} • (⊤ : Submodule D' M))) (ψ.comp (logRankSymInc (MvPowerSeries (Fin n) κ) k)); genericRank (MvPowerSeries (Fin k) (MvPowerSeries (Fin n) κ)) (M ⧸ (Ideal.span {e 0} • (⊤ : Submodule D' M)))) := by
      let : Module (MvPowerSeries (Fin k) (MvPowerSeries (Fin n) κ)) (M ⧸ (Ideal.span {e 0} • (⊤ : Submodule D' M))) := Module.compHom _ (ψ.comp (logRankSymInc (MvPowerSeries (Fin n) κ) k))
      have hPQ : (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ))} • (⊤ : Submodule (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)) M)).toAddSubgroup =
          (Ideal.span {e 0} • (⊤ : Submodule D' M)).toAddSubgroup := by
        ext m
        simp only [Submodule.mem_toAddSubgroup, Submodule.ideal_span_singleton_smul,
          Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
        constructor
        · rintro ⟨b, rfl⟩
          exact ⟨b, by rw [← he 0]; rfl⟩
        · rintro ⟨b, rfl⟩
          exact ⟨b, by rw [← he 0]; rfl⟩
      refine logRankSym_rank_congr (logRankSymQuot (MvPowerSeries (Fin n) κ) k) (QuotientAddGroup.quotientAddEquivOfEq hPQ) ?_
      intro r x
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change (Submodule.Quotient.mk (ψ v • m) : (M ⧸ (Ideal.span {e 0} • (⊤ : Submodule D' M)))) =
        ψ (logRankSymInc (MvPowerSeries (Fin n) κ) k (logRankSymRes (MvPowerSeries (Fin n) κ) k v)) • (Submodule.Quotient.mk m : (M ⧸ (Ideal.span {e 0} • (⊤ : Submodule D' M))))
      rw [Submodule.Quotient.mk_smul]
      exact logRankSym_killed _ k ψ hQkill v _
    have hT : genericRank (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ) ⧸ Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ))})
        (Submodule.torsionBy (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)) M (MvPowerSeries.X 0)) =
        (letI := Module.compHom (Submodule.torsionBy D' M (e 0)) (ψ.comp (logRankSymInc (MvPowerSeries (Fin n) κ) k)); genericRank (MvPowerSeries (Fin k) (MvPowerSeries (Fin n) κ)) (Submodule.torsionBy D' M (e 0))) := by
      let : Module (MvPowerSeries (Fin k) (MvPowerSeries (Fin n) κ)) (Submodule.torsionBy D' M (e 0)) := Module.compHom _ (ψ.comp (logRankSymInc (MvPowerSeries (Fin n) κ) k))
      have hmem : ∀ m : M, m ∈ Submodule.torsionBy (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)) M (MvPowerSeries.X 0) ↔ m ∈ (Submodule.torsionBy D' M (e 0)) := by
        intro m
        rw [Submodule.mem_torsionBy_iff, Submodule.mem_torsionBy_iff, ← he 0]
        exact Iff.rfl
      let j : Submodule.torsionBy (MvPowerSeries (Fin (k + 1)) (MvPowerSeries (Fin n) κ)) M (MvPowerSeries.X 0) ≃+ (Submodule.torsionBy D' M (e 0)) :=
        { toFun := fun y => ⟨y.1, (hmem _).mp y.2⟩
          invFun := fun y => ⟨y.1, (hmem _).mpr y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl }
      refine logRankSym_rank_congr (logRankSymQuot (MvPowerSeries (Fin n) κ) k) j ?_
      intro r y
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective r
      apply Subtype.ext
      change ψ v • (y : M) = ψ (logRankSymInc (MvPowerSeries (Fin n) κ) k (logRankSymRes (MvPowerSeries (Fin n) κ) k v)) • (y : M)
      exact congrArg Subtype.val (logRankSym_killed _ k ψ hTkill v (j y))
    rw [List.ofFn_succ]
    simp only [logSymbol]
    rw [← ihN, ← ihT, ← hN, ← hT]
    omega

theorem logRank_eq_symbol {κ : Type u} [Field κ] {n k : ℕ} {D' : Type u} [CommRing D']
    (ψ : MvPowerSeries (Fin k) (MvPowerSeries (Fin n) κ) →+* D') (e : Fin k → D')
    (he : ∀ i, ψ (MvPowerSeries.X i) = e i) (M : Type u) [AddCommGroup M] [Module D' M]
    (hM : (letI := Module.compHom M ψ;
      Module.Finite (MvPowerSeries (Fin k) (MvPowerSeries (Fin n) κ)) M)) :
    (letI := Module.compHom M ψ;
      (genericRank (MvPowerSeries (Fin k) (MvPowerSeries (Fin n) κ)) M : ℤ)) =
      logSymbol (fun N _ _ => logRankVia (ψ.comp MvPowerSeries.C) N) (List.ofFn e) M :=
  logRankSym_main k ψ e he M hM

private theorem logRankRed_smul_top_eq {A D' M : Type u} [CommRing A] [CommRing D'] [AddCommGroup M]
    [Module D' M] (f : A →+* D') (J : Ideal A) (m : M) :
    (letI := Module.compHom M f; m ∈ (J • ⊤ : Submodule A M)) ↔
      m ∈ (J.map f • ⊤ : Submodule D' M) := by
  let : Module A M := Module.compHom M f
  have key : ∀ d ∈ J.map f, ∀ y : M, d • y ∈ (J • ⊤ : Submodule A M) := by
    intro d hd
    have hd' : d ∈ Ideal.span (f '' (J : Set A)) := hd
    clear hd
    induction hd' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      intro y
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    | zero => intro y; rw [zero_smul]; exact Submodule.zero_mem _
    | add z w _ _ hz hw => intro y; rw [add_smul]; exact Submodule.add_mem _ (hz y) (hw y)
    | smul d' z _ hz => intro y; rw [smul_eq_mul, mul_comm, mul_smul]; exact hz _
  constructor
  · intro hm
    refine Submodule.smul_induction_on hm (fun a ha x _ => ?_) (fun x y hx hy => Submodule.add_mem _ hx hy)
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem f ha) Submodule.mem_top
  · intro hm
    exact Submodule.smul_induction_on hm (fun d hd x _ => key d hd x)
      (fun x y hx hy => Submodule.add_mem _ hx hy)

private theorem logRankRed_length {D' : Type u} [CommRing D'] [IsLocalRing D'] {n : ℕ}
    (φ : MvPowerSeries (Fin n) (ResidueField D') →+* D') (hφ : IsProjection D' φ)
    (M : Type u) [AddCommGroup M] [Module D' M] [Module.Finite D' M] :
    ∃ c e : ℕ, ∀ k : ℕ,
      Module.length D' (M ⧸ (projectionIdeal D' φ ^ (k) • ⊤ : Submodule D' M)) ≤
        (((letI := Module.compHom M φ; genericRank (MvPowerSeries (Fin n) (ResidueField D')) M) * lengthBoundsCount (Fin n) (k) + c * (lengthBoundsCount (Fin n) (k) - lengthBoundsCount (Fin n) (k - e)) : ℕ) : ℕ∞) ∧
      (((letI := Module.compHom M φ; genericRank (MvPowerSeries (Fin n) (ResidueField D')) M) * lengthBoundsCount (Fin n) (k) : ℕ) : ℕ∞) ≤
        Module.length D' (M ⧸ (projectionIdeal D' φ ^ (k) • ⊤ : Submodule D' M)) + ((c * (lengthBoundsCount (Fin n) (k) - lengthBoundsCount (Fin n) (k - e)) : ℕ) : ℕ∞) := by
  let iA : Module (MvPowerSeries (Fin n) (ResidueField D')) M := Module.compHom M φ
  let algK : Algebra (ResidueField D') D' := (φ.comp MvPowerSeries.C).toAlgebra
  let iK : Module (ResidueField D') M := Module.compHom M (φ.comp MvPowerSeries.C)
  have : IsScalarTower (ResidueField D') D' M := ⟨fun c d m => mul_smul (φ (MvPowerSeries.C c)) d m⟩
  have : IsScalarTower (ResidueField D') (MvPowerSeries (Fin n) (ResidueField D')) M := ⟨fun c a m => by
    change φ (c • a) • m = φ (MvPowerSeries.C c) • (φ a • m)
    rw [Algebra.smul_def, map_mul, mul_smul, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]⟩
  have : Module.Finite (MvPowerSeries (Fin n) (ResidueField D')) M := by
    let : Algebra (MvPowerSeries (Fin n) (ResidueField D')) D' := φ.toAlgebra
    have : Module.Finite (MvPowerSeries (Fin n) (ResidueField D')) D' := hφ.finite
    have : IsScalarTower (MvPowerSeries (Fin n) (ResidueField D')) D' M := ⟨fun a d m => mul_smul (φ a) d m⟩
    exact Module.Finite.trans D' M
  have hres : ∀ c : (ResidueField D'), residue D' (algebraMap (ResidueField D') D' c) = c := fun c => hφ.residue_apply_C c
  have hL : ∀ k, Module.length D' (M ⧸ (projectionIdeal D' φ ^ (k) • ⊤ : Submodule D' M)) =
      Module.length (ResidueField D') (M ⧸ (lengthBoundsOrderIdeal (Fin n) (ResidueField D') k • ⊤ : Submodule (MvPowerSeries (Fin n) (ResidueField D')) M)) := by
    intro k
    rw [LocalInvariant.equalRanks_length_eq_length_residueField hres]
    have hJ : projectionIdeal D' φ ^ k = (lengthBoundsOrderIdeal (Fin n) (ResidueField D') k).map φ := by
      rw [← lengthBounds_pow_span_X_eq_orderIdeal, Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      rfl
    have h : (lengthBoundsOrderIdeal (Fin n) (ResidueField D') k • ⊤ : Submodule (MvPowerSeries (Fin n) (ResidueField D')) M).toAddSubgroup =
        (projectionIdeal D' φ ^ k • ⊤ : Submodule D' M).toAddSubgroup := by
      ext m
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_toAddSubgroup, hJ]
      exact logRankRed_smul_top_eq φ _ m
    let eq : (M ⧸ (projectionIdeal D' φ ^ k • ⊤ : Submodule D' M)) ≃ₗ[(ResidueField D')]
        (M ⧸ (lengthBoundsOrderIdeal (Fin n) (ResidueField D') k • ⊤ : Submodule (MvPowerSeries (Fin n) (ResidueField D')) M)) :=
      { QuotientAddGroup.quotientAddEquivOfEq h.symm with
        map_smul' := fun c x => by
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          rfl }
    exact eq.length_eq
  obtain ⟨c, e, h⟩ := lengthBounds_length_estimate (σ := Fin n) (κ := (ResidueField D')) M
  exact ⟨c, e, fun k => by rw [hL]; exact h k⟩

private theorem logRankRed_sandwich {D' : Type u} [CommRing D'] [IsLocalRing D'] {n : ℕ}
    (φ φ' : MvPowerSeries (Fin n) (ResidueField D') →+* D') (hφ' : IsProjection D' φ') (C : ℕ)
    (hm : ∀ j, C ≤ j → maximalIdeal D' ^ j ≤ projectionIdeal D' φ ^ (j - C))
    (M : Type u) [AddCommGroup M] [Module D' M] (k : ℕ) :
    Module.length D' (M ⧸ (projectionIdeal D' φ ^ (k) • ⊤ : Submodule D' M)) ≤ Module.length D' (M ⧸ (projectionIdeal D' φ' ^ (k + C) • ⊤ : Submodule D' M)) := by
  have hle' : projectionIdeal D' φ' ≤ maximalIdeal D' := by
    rw [projectionIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have := hφ'.isLocalHom
    refine map_nonunit φ' _ ((IsLocalRing.mem_maximalIdeal _).mpr fun h => ?_)
    have := MvPowerSeries.isUnit_iff_constantCoeff.mp h
    simp at this
  have hsub : projectionIdeal D' φ' ^ (k + C) ≤ projectionIdeal D' φ ^ k := by
    refine (Ideal.pow_right_mono hle' (k + C)).trans ?_
    have := hm (k + C) (Nat.le_add_left C k)
    rwa [Nat.add_sub_cancel] at this
  have hsub' : (projectionIdeal D' φ' ^ (k + C) • ⊤ : Submodule D' M) ≤
      projectionIdeal D' φ ^ k • ⊤ := Submodule.smul_mono_left hsub
  refine Module.length_le_of_surjective (Submodule.mapQ _ _ LinearMap.id (fun x hx => hsub' hx)) ?_
  intro x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  exact ⟨Submodule.Quotient.mk y, rfl⟩

private theorem logRankRed_le {D' : Type u} [CommRing D'] [IsLocalRing D'] {n : ℕ}
    (φ φ' : MvPowerSeries (Fin n) (ResidueField D') →+* D') (hφ : IsProjection D' φ)
    (hφ' : IsProjection D' φ') (C : ℕ)
    (hm : ∀ j, C ≤ j → maximalIdeal D' ^ j ≤ projectionIdeal D' φ ^ (j - C))
    (M : Type u) [AddCommGroup M] [Module D' M] [Module.Finite D' M] :
    (letI := Module.compHom M φ; genericRank (MvPowerSeries (Fin n) (ResidueField D')) M) ≤ (letI := Module.compHom M φ'; genericRank (MvPowerSeries (Fin n) (ResidueField D')) M) := by
  obtain ⟨c, e, h⟩ := logRankRed_length φ hφ M
  obtain ⟨c', e', h'⟩ := logRankRed_length φ' hφ' M
  apply lengthBounds_le_of_count (σ := Fin n) _ _ c c' C e e'
  intro k
  have a1 := (h k).2
  have a2 := logRankRed_sandwich φ φ' hφ' C hm M k
  have a3 := (h' (k + C)).1
  have key : (((letI := Module.compHom M φ; genericRank (MvPowerSeries (Fin n) (ResidueField D')) M) * lengthBoundsCount (Fin n) (k) : ℕ) : ℕ∞) ≤
      (((letI := Module.compHom M φ'; genericRank (MvPowerSeries (Fin n) (ResidueField D')) M) * lengthBoundsCount (Fin n) (k + C) + c' * (lengthBoundsCount (Fin n) (k + C) - lengthBoundsCount (Fin n) (k + C - e')) +
        c * (lengthBoundsCount (Fin n) (k) - lengthBoundsCount (Fin n) (k - e)) : ℕ) : ℕ∞) := by
    rw [Nat.cast_add]
    exact a1.trans (add_le_add (a2.trans a3) le_rfl)
  exact_mod_cast key

theorem logRank_eq_of_reductions {D' : Type u} [CommRing D'] [IsLocalRing D']
    [IsNoetherianRing D'] [IsAdicComplete (maximalIdeal D') D'] {n : ℕ}
    (φ φ' : MvPowerSeries (Fin n) (ResidueField D') →+* D') (hφ : IsProjection D' φ)
    (hφ' : IsProjection D' φ') (C : ℕ)
    (hC : ∀ j, C ≤ j → maximalIdeal D' ^ j ≤ projectionIdeal D' φ ^ (j - C) ⊓
      projectionIdeal D' φ' ^ (j - C))
    (M : Type u) [AddCommGroup M] [Module D' M] [Module.Finite D' M] :
    logRankVia φ M = logRankVia φ' M := by
  unfold logRankVia
  have h1 := logRankRed_le φ φ' hφ hφ' C (fun j hj => (hC j hj).trans inf_le_left) M
  have h2 := logRankRed_le φ' φ hφ' hφ C (fun j hj => (hC j hj).trans inf_le_right) M
  exact_mod_cast le_antisymm h1 h2

private theorem logSymbolBC_congr {R : Type u} [CommRing R]
    (ρ : (M : Type u) → [AddCommGroup M] → [Module R M] → ℤ)
    (hρiso : ∀ (N N' : Type u) [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'],
      (N ≃ₗ[R] N') → ρ N = ρ N') :
    ∀ (l : List R) (N N' : Type u) [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'],
      (N ≃ₗ[R] N') → logSymbol ρ l N = logSymbol ρ l N'
  | [], N, N', _, _, _, _, f => by
      simp only [logSymbol]
      exact hρiso N N' f
  | r :: l, N, N', _, _, _, _, f => by
      simp only [logSymbol]
      congr 1
      · apply logSymbolBC_congr ρ hρiso l
        refine Submodule.Quotient.equiv _ _ f ?_
        rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
      · apply logSymbolBC_congr ρ hρiso l
        refine f.ofSubmodules _ _ ?_
        ext x
        rw [Submodule.mem_map_equiv, Submodule.mem_torsionBy_iff, Submodule.mem_torsionBy_iff,
          ← map_smul, LinearEquiv.map_eq_zero_iff]

private theorem logSymbolBC_main {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    [Module.Flat R R'] (ρ : (M : Type u) → [AddCommGroup M] → [Module R M] → ℤ)
    (ρ' : (M : Type u) → [AddCommGroup M] → [Module R' M] → ℤ)
    (hρiso' : ∀ (N N' : Type u) [AddCommGroup N] [Module R' N] [AddCommGroup N'] [Module R' N'],
      (N ≃ₗ[R'] N') → ρ' N = ρ' N')
    (hρ : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      ρ' (TensorProduct R R' N) = ρ N)
    (l : List R) (M : Type u) [AddCommGroup M] [Module R M] :
    logSymbol ρ' (l.map (algebraMap R R')) (TensorProduct R R' M) = logSymbol ρ l M := by
  induction l generalizing M with
  | nil =>
    simp only [List.map_nil, logSymbol]
    exact hρ M
  | cons r l ih =>
    rw [List.map_cons]
    simp only [logSymbol]
    congr 1
    · refine Eq.trans ?_ (ih (M ⧸ (Ideal.span {r}) • (⊤ : Submodule R M)))
      apply logSymbolBC_congr ρ' hρiso'
      refine (Submodule.quotEquivOfEq _ _ ?_).trans
        (TensorProduct.tensorQuotMapSMulEquivTensorQuot (S := R') (M := M) (Ideal.span {r}))
      rw [Ideal.map_span, Set.image_singleton]
    · refine Eq.trans ?_ (ih (Submodule.torsionBy R M r))
      apply logSymbolBC_congr ρ' hρiso'
      have key : ∀ x : TensorProduct R R' M,
          TensorProduct.AlgebraTensorModule.lTensor R' R' (DistribSMul.toLinearMap R M r) x =
            algebraMap R R' r • x := by
        intro x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul a m =>
          rw [TensorProduct.AlgebraTensorModule.lTensor_tmul, DistribSMul.toLinearMap_apply,
            TensorProduct.tmul_smul, algebraMap_smul]
        | add x y hx hy => rw [map_add, hx, hy, smul_add]
      refine (LinearEquiv.ofEq _ _ ?_).trans
        (LinearMap.tensorKerEquiv R' R' (DistribSMul.toLinearMap R M r)).symm
      ext x
      rw [Submodule.mem_torsionBy_iff, LinearMap.mem_ker, key]

theorem logSymbol_baseChange {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    [Module.Flat R R'] (ρ : (M : Type u) → [AddCommGroup M] → [Module R M] → ℤ)
    (ρ' : (M : Type u) → [AddCommGroup M] → [Module R' M] → ℤ)
    (hρiso : ∀ (N N' : Type u) [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'],
      (N ≃ₗ[R] N') → ρ N = ρ N')
    (hρiso' : ∀ (N N' : Type u) [AddCommGroup N] [Module R' N] [AddCommGroup N'] [Module R' N'],
      (N ≃ₗ[R'] N') → ρ' N = ρ' N')
    (hρ : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      ρ' (TensorProduct R R' N) = ρ N)
    (l : List R) (M : Type u) [AddCommGroup M] [Module R M] :
    logSymbol ρ' (l.map (algebraMap R R')) (TensorProduct R R' M) = logSymbol ρ l M :=
  logSymbolBC_main ρ ρ' hρiso' hρ l M

end LargeCharacteristic.Mixed

end
