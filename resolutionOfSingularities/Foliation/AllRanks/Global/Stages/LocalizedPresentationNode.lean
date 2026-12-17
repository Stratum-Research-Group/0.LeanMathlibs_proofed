import Foliation.AllRanks.Global.Stages.DerivationsExtendAlongEtaleMaps

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

set_option backward.isDefEq.respectTransparency false

section gnode

variable {A₂ : Type v} [CommRing A₂] {ρ : ℕ} (δ₂ : Fin ρ → IntDerivation A₂) (cT₂ : Fin ρ → Fin ρ → Fin ρ → A₂)
  {S : Type v} [CommRing S] [Algebra A₂ S] {T : Type u} [CommRing T] (κ : S →+* T)

def localizedPresentationEval {m : ℕ} (v : Fin m → S) (s : MvPolynomial (Fin m) A₂) (hu : IsUnit (aeval v s)) :
    Localization.Away s →+* S :=
  IsLocalization.Away.lift s (g := (aeval v : MvPolynomial (Fin m) A₂ →ₐ[A₂] S).toRingHom) hu

theorem localizedPresentationEval_algebraMap {m : ℕ} (v : Fin m → S) (s : MvPolynomial (Fin m) A₂) (hu : IsUnit (aeval v s))
    (p : MvPolynomial (Fin m) A₂) : localizedPresentationEval v s hu (algebraMap _ _ p) = aeval v p :=
  IsLocalization.Away.lift_eq _ _ _

def localizedPresentationDatum (m : ℕ) {s : MvPolynomial (Fin m) A₂} (R : Ideal (Localization.Away s)) :
    DerivationDatum (Localization.Away s) :=
  ⟨ρ + m, fun i => extendDerivationFormallyEtale (canonicalPresentationAction δ₂ i), fun i j k => algebraMap _ _ (presentationStructureConst cT₂ i j k), R⟩

def localizedPresentationPointedDatum (m : ℕ) (v : Fin m → S) (s : MvPolynomial (Fin m) A₂) (hu : IsUnit (aeval v s)) :
    PointedDatum.{u, v} T :=
  ⟨Localization.Away s, localizedPresentationDatum δ₂ cT₂ m (RingHom.ker (localizedPresentationEval v s hu)), m, κ.comp (localizedPresentationEval v s hu)⟩

theorem localizedPresentationPointedDatum_congr {m : ℕ} {v v' : Fin m → S} {s s' : MvPolynomial (Fin m) A₂} (hv : v = v')
    (hs : s = s') (hu : IsUnit (aeval v s)) (hu' : IsUnit (aeval v' s')) :
    localizedPresentationPointedDatum δ₂ cT₂ κ m v s hu = localizedPresentationPointedDatum δ₂ cT₂ κ m v' s' hu' := by
  subst hv hs; rfl

variable {δ₂ cT₂} in
theorem localizedPresentationPointedDatum_ok (hN : IsNoetherianRing A₂) (hrat : ∀ k : ℕ, k ≠ 0 → IsUnit (k : A₂))
    (hbrk : ∀ a a' x, δ₂ a (δ₂ a' x) - δ₂ a' (δ₂ a x) = ∑ c, cT₂ a a' c * δ₂ c x)
    {m : ℕ} (v : Fin m → S) (s : MvPolynomial (Fin m) A₂) (hu : IsUnit (aeval v s)) :
    (localizedPresentationPointedDatum δ₂ cT₂ κ m v s hu).IsDatumWithIdealInKer := by
  have h0 : (⟨ρ + m, canonicalPresentationAction δ₂, presentationStructureConst cT₂, ⊥⟩ : DerivationDatum (MvPolynomial (Fin m) A₂)).IsLieDatum := by
    refine ⟨inferInstance, ?_, Presentation.anchor_of_commutator _ (Presentation.presentationAction_commutator hbrk (isPresentationAction_canonicalPresentationAction δ₂))⟩
    intro k hk
    have := (hrat k hk).map (C : A₂ →+* MvPolynomial (Fin m) A₂)
    simpa using this
  have h1 := isLieDatum_baseChange_localization (L := Localization.Away s) (Submonoid.powers s) _ h0
    (fun i => extendDerivationFormallyEtale (canonicalPresentationAction δ₂ i)) (fun i f => extendDerivationFormallyEtale_algebraMap _ _) (RingHom.ker (localizedPresentationEval v s hu))
  refine ⟨h1, ?_⟩
  intro x hx
  have hx' : localizedPresentationEval v s hu x = 0 := hx
  show κ (localizedPresentationEval v s hu x) = 0
  rw [hx', map_zero]

theorem aeval_comp_ringHom_of_algebraMap_compat {B₂ : Type*} [CommRing B₂] [Algebra A₂ B₂] {m : ℕ} (c : Fin m → B₂)
    (ι : B₂ →+* S) (hιA : ∀ a, ι (algebraMap A₂ B₂ a) = algebraMap A₂ S a)
    (p : MvPolynomial (Fin m) A₂) : aeval (fun j => ι (c j)) p = ι (aeval c p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hιA]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

theorem isBaseChangeMove_presentationPointedDatum_localizedPresentationPointedDatum {B₂ : Type v} [CommRing B₂] [Algebra A₂ B₂] {m : ℕ} (c : Fin m → B₂)
    (ι : B₂ →+* S) (hι : Function.Injective ι) (hιA : ∀ a, ι (algebraMap A₂ B₂ a) = algebraMap A₂ S a)
    (τ : B₂ →+* T) (hτ : κ.comp ι = τ) (s : MvPolynomial (Fin m) A₂)
    (hu : IsUnit (aeval (fun j => ι (c j)) s)) :
    IsBaseChangeMove (presentationPointedDatum cT₂ (canonicalPresentationAction δ₂) c τ) (localizedPresentationPointedDatum δ₂ cT₂ κ m (fun j => ι (c j)) s hu) := by
  have hπ : (κ.comp (localizedPresentationEval (fun j => ι (c j)) s hu)).comp (algebraMap _ (Localization.Away s)) =
      τ.comp (aeval (R := A₂) c).toRingHom := by
    refine RingHom.ext (fun p => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, localizedPresentationEval_algebraMap, aeval_comp_ringHom_of_algebraMap_compat c ι hιA, ← hτ]
    rfl
  refine ⟨(algebraMap (MvPolynomial (Fin m) A₂) (Localization.Away s) : _ →+* Localization.Away s), rfl,
    (1 : Matrix (Fin (ρ + m)) (Fin (ρ + m)) (Localization.Away s)), by simp, ?_, ?_, ?_, rfl⟩
  · intro i f
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Fin.cast_eq_self]
    exact extendDerivationFormallyEtale_algebraMap (T := Localization.Away s) (canonicalPresentationAction δ₂ i) f
  · show RingHom.ker (localizedPresentationEval (fun j => ι (c j)) s hu) =
      (presentationKer (A := A₂) c).map (algebraMap _ (Localization.Away s))
    rw [ker_eq_map_ker_comp_localization (Submonoid.powers s)]
    congr 1
    ext p
    show (localizedPresentationEval (fun j => ι (c j)) s hu) (algebraMap _ _ p) = 0 ↔ aeval c p = 0
    rw [localizedPresentationEval_algebraMap, aeval_comp_ringHom_of_algebraMap_compat c ι hιA]
    exact ⟨fun h => hι (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
  · exact hπ

theorem canonicalPresentationAction_rename_perm {m : ℕ} (e : Fin m ≃ Fin m) (i : Fin (ρ + m)) (f : MvPolynomial (Fin m) A₂) :
    canonicalPresentationAction δ₂ i (rename e.symm f) = rename e.symm (canonicalPresentationAction δ₂ (derivationBasisPerm ρ e i) f) := by
  have hD := isPresentationAction_canonicalPresentationAction (n := m) δ₂
  induction i using Fin.addCases with
  | left a =>
    rw [derivationBasisPerm_castAdd]
    have := derivation_mvPolynomial_ext_along (rename e.symm).toRingHom (canonicalPresentationAction δ₂ (Fin.castAdd m a)) (canonicalPresentationAction δ₂ (Fin.castAdd m a)) ?_ ?_ f
    · simpa using this
    · intro x; simp [hD.1]
    · intro j; simp [hD.2.1]
  | right j =>
    rw [derivationBasisPerm_natAdd]
    have := derivation_mvPolynomial_ext_along (rename e.symm).toRingHom (canonicalPresentationAction δ₂ (Fin.natAdd ρ j)) (canonicalPresentationAction δ₂ (Fin.natAdd ρ (e j))) ?_ ?_ f
    · simpa using this
    · intro x; simp [hD.2.2.1]
    · intro k
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, hD.2.2.2]
      by_cases hk : e j = k
      · subst hk; simp
      · have hk' : j ≠ e.symm k := fun h => hk (by rw [h]; simp)
        simp [hk, hk']

theorem isBaseChangeMove_localizedPresentationPointedDatum_perm_away {m : ℕ} (e : Fin m ≃ Fin m) (v : Fin m → S) (s : MvPolynomial (Fin m) A₂)
    (hu : IsUnit (aeval v s)) (s' : MvPolynomial (Fin m) A₂) (hu' : IsUnit (aeval (v ∘ e) s'))
    (hs : IsUnit (algebraMap _ (Localization.Away s') (rename e.symm s))) :
    IsBaseChangeMove (localizedPresentationPointedDatum δ₂ cT₂ κ m v s hu) (localizedPresentationPointedDatum δ₂ cT₂ κ m (v ∘ e) s' hu') := by
  let σ : Localization.Away s →+* Localization.Away s' :=
    IsLocalization.Away.lift s (g := (algebraMap _ (Localization.Away s')).comp (rename e.symm).toRingHom) hs
  have hσ : ∀ p, σ (algebraMap _ _ p) = algebraMap _ (Localization.Away s') (rename e.symm p) := fun p =>
    IsLocalization.Away.lift_eq _ _ _
  have hψ : (localizedPresentationEval (v ∘ e) s' hu').comp σ = localizedPresentationEval v s hu := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, hσ, localizedPresentationEval_algebraMap, rename_C, aeval_C]
    · intro j
      simp only [RingHom.comp_apply, hσ, localizedPresentationEval_algebraMap, rename_X, aeval_X, Function.comp_apply,
        Equiv.apply_symm_apply]
  have hdet : IsUnit ((1 : Matrix (Fin (ρ + m)) (Fin (ρ + m)) (Localization.Away s')).submatrix
      (derivationBasisPerm ρ e) id).det := by
    rw [Matrix.det_permute, Matrix.det_one, mul_one]
    exact IsUnit.map (Int.castRingHom _) (Units.isUnit _)
  have hπ : (κ.comp (localizedPresentationEval (v ∘ e) s' hu')).comp σ = κ.comp (localizedPresentationEval v s hu) := by
    rw [RingHom.comp_assoc, hψ]
  refine ⟨σ, rfl, (1 : Matrix (Fin (ρ + m)) (Fin (ρ + m)) (Localization.Away s')).submatrix (derivationBasisPerm ρ e) id,
    hdet, ?_, ?_, hπ, rfl⟩
  · intro i f
    simp only [Matrix.submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Fin.cast_eq_self]
    show extendDerivationFormallyEtale (T := Localization.Away s') (canonicalPresentationAction δ₂ i) (σ f) =
      σ (extendDerivationFormallyEtale (T := Localization.Away s) (canonicalPresentationAction δ₂ (derivationBasisPerm ρ e i)) f)
    refine derivation_comp_eq_of_eq_on_base_localization (Submonoid.powers s) σ _ _ (fun p => ?_) f
    rw [hσ, extendDerivationFormallyEtale_algebraMap, extendDerivationFormallyEtale_algebraMap, hσ, canonicalPresentationAction_rename_perm]
  · show RingHom.ker (localizedPresentationEval (v ∘ e) s' hu') = (RingHom.ker (localizedPresentationEval v s hu)).map σ
    apply le_antisymm
    · rw [ker_eq_map_ker_comp_localization (Submonoid.powers s') (localizedPresentationEval (v ∘ e) s' hu'), Ideal.map_le_iff_le_comap]
      intro p hp
      have hp' : aeval (v ∘ e) p = 0 := by
        have := RingHom.mem_ker.mp hp
        rwa [RingHom.comp_apply, localizedPresentationEval_algebraMap] at this
      have h1 : rename e.symm (rename e p) = p := by
        rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]
      rw [Ideal.mem_comap, ← h1, ← hσ]
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker, localizedPresentationEval_algebraMap, aeval_rename]
      exact hp'
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, hψ]
      exact hx

end gnode

end Foliation.AllRanks.Global.Stages

end
